//! nm's own front end and record driver (`NM_FE=1`).  UNVERIFIED prototype.
//!
//! One pass over the export: expression lines go straight into nm's node store
//! (export index + constant offset = node id; no hash-consing, the exporter's
//! sharing is relied on), with the per-node metadata computed once.  Theorem,
//! definition and opaque records whose name con-ron gives no special treatment
//! are checked entirely here (front-door checks in O(1) from the metadata, then
//! nm).  Every other record (inductive blocks, quot, axioms, records at a pinned
//! name) is converted on demand to con-ron's representation and checked by the
//! old code against an environment that holds only what such records needed.
//!
//! Anything this path does not reproduce exactly (any failure, any
//! order-sensitive situation) makes `run` answer `None`, and the caller runs the
//! old pipeline from scratch: the fast path only ever ACCEPTS.
use super::hook::instr_now;
use super::tc::TYF;
use super::*;
use crate::arena::checker;
use crate::arena::checker_base::{
    M_DUP_DECL, M_DUP_UNIV, M_LOOSE_TYPE, M_SORRY_IN, M_UNDECL_TYPE, M_UNKNOWN_CONST_IN, M_W_TYPE_OF, M_W_VALUE_OF,
};
use crate::arena::core::{enter_record, leave_record, nat_op_deps, M_STR};
use crate::arena::decl_check::{
    M_LOOSE_VALUE, M_THM_NOT_PROP, M_TYPE_MISMATCH_DEFN, M_TYPE_MISMATCH_OPAQUE, M_TYPE_MISMATCH_THM, M_UNDECL_VALUE,
};
use crate::arena::env::{from_le, i_constant_info_name, i_declaration_names, ifenv_layer, IDeclaration};
use crate::arena::justify::check_record;
use crate::arena::nat_op_pin_set::INatOpPinSet;
use crate::arena::store::{LsNodeView, NNodeView};
use crate::arena::stream_index::{insert_consts, stream_index_add, stream_index_empty, stream_index_freeze, IStreamIndex};
use crate::driver::check_main::{embedded_pins, exit_code, Note};
use crate::driver::cli::Args;
use crate::frontend::checker_io::CheckerIo;
use crate::frontend::export_c::{self, StateD};
use crate::frontend::id_table::id_table_insert;
use crate::frontend::nat_decimal;
use crate::frontend::nat_op_ground::is_nat_op_record;
use crate::frontend::scan_records::{DeclRec, ErrTag, ExprRec, HintsRec, LevelRec, LineRec, ScanErr};
use crate::frontend::{scan_records, scan_scanner, text};
use crate::kernel::env::CheckMode;
use crate::kernel::expr as kexpr;
use std::collections::HashSet;
use std::io::Read;

pub static mut FE_ON: bool = false;
pub static mut FE_WANT: Vec<u32> = Vec::new();
pub static mut FE_MISS: u64 = 0;

/// Called by `env::ifenv_find_base` when the old code's environment does not hold `word`:
/// if nm holds that constant, note it so that the driver converts it and runs the check again.
#[inline(never)]
pub fn miss(word: u32) {
    let m = nm();
    if let Some(&c) = m.cmap.get(&word) {
        let ci = &m.cinfo[c as usize];
        if ci.kind != K_NONE && !ci.old && !ci.conv {
            unsafe {
                FE_WANT.push(c);
                FE_MISS += 1;
            }
        }
    }
}

pub fn enabled() -> bool {
    std::env::var("NM_FE").map(|v| v == "1").unwrap_or(false)
}
/// `NM_FE_NAMES=1`: print each record's name before it is checked.
fn names_on() -> bool {
    static W: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *W.get_or_init(|| std::env::var_os("NM_FE_NAMES").is_some())
}
/// `NM_FE_DECL=file` (with `NM_KINDSTAT=1`): one line per natively checked record.
fn decl_out() -> Option<&'static std::sync::Mutex<std::io::BufWriter<std::fs::File>>> {
    static O: std::sync::OnceLock<Option<std::sync::Mutex<std::io::BufWriter<std::fs::File>>>> = std::sync::OnceLock::new();
    O.get_or_init(|| std::env::var("NM_FE_DECL").ok().map(|p| std::sync::Mutex::new(std::io::BufWriter::new(std::fs::File::create(p).unwrap()))))
        .as_ref()
}

/// Why the fast path stopped.
pub enum Fail {
    /// what con-ron's parse says of this line
    Parse(CheckError, u64),
    /// a record's check failed: error, label kind, name word, fold position
    Check(CheckError, &'static str, u32, u64),
    /// outside what this path reproduces: the old pipeline decides
    Bail(String),
}
type F<T> = Result<T, Fail>;

fn bail<T>(s: &str) -> F<T> {
    Err(Fail::Bail(s.to_string()))
}
fn perr(e: export_c::LineErr, line: u64) -> Fail {
    let (e, l) = export_c::line_err_to_check(e, line);
    Fail::Parse(e, l)
}
fn merr(msg: Vec<u32>, line: u64) -> Fail {
    Fail::Parse(crate::kernel::core_types::invalid(msg), line)
}
fn cps(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

const PS_NONE: u16 = u16::MAX;

#[derive(Default)]
pub struct Stat {
    pub lines: u64,
    pub fast: u64,
    pub slow: u64,
    pub names: u64,
    pub levels: u64,
    pub decls_nm: u64,
    pub decls_old: u64,
    pub old_retries: u64,
    pub conv_consts: u64,
    pub conv_nodes: u64,
    pub ok_walk: u64,
    pub pun_slow: u64,
    pub freezes: u64,
    pub i_fd: u64,
    pub i_nm: u64,
    pub i_old: u64,
    pub i_decl: u64,
    pub bytes: u64,
    pub hc_hit: [u64; 16],
}

pub struct Fe {
    m: *mut Nm,
    mode: CheckMode,
    empty: PersTier,
    drv: AState,
    wk: AState,
    tier: PersTier,
    ix: Option<IStreamIndex>,
    frozen: bool,
    lits_dirty: bool,
    view: IFEnv,
    ipins: Vec<INatOpPinSet>,
    sd: StateD,
    // tables keyed by the export's indices
    lvl: Vec<u32>,
    ncid: Vec<u32>,
    ll1: Vec<u32>,
    n_ie: u32,
    base: u32,
    /// export expression index -> node id (round 8)
    xi: Vec<u32>,
    dup: Option<Box<DupStat>>,
    line_no: u64,
    // classification
    special: HashSet<u32>,
    /// names the pinned terms mention: given to the old code as soon as they are declared
    eager: HashSet<u32>,
    // nm -> con-ron
    conv: HashMap<u32, u32>,
    lconv: HashMap<u32, u32>,
    pend: Vec<u32>,
    // level-parameter sets
    psets: Vec<Vec<u32>>,
    pset_map: HashMap<Vec<u32>, u16>,
    pun_cache: Vec<(u16, u16, u16)>,
    lv_ps: Vec<u16>,
    ll_ps: Vec<u16>,
    // literal support (monotone)
    lit_ok: [bool; 3],
    bad: HashSet<u32>,
    // the prepared order's front
    pkeys: Vec<u32>,
    pnames: Vec<Vec<u32>>,
    p15: HashSet<u32>,
    pick: Vec<bool>,
    n_picked: u64,
    n_decl: u64,
    d_ind: u32,
    d_other: u32,
    d_miss: u32,
    parse_only: bool,
    pub st: Stat,
}

/// Measurement only (`NM_FE_DUPSTAT`): classes of export lines that are equal INCLUDING binder
/// names and binder info (children compared by their exact class).
pub struct DupStat {
    map: HashMap<(u8, u32, u32, u32, u32, u8), u32>,
    xe: Vec<u32>,
    by_tag: [[u64; 3]; 16],
}

macro_rules! lit {
    ($s:ident, $q:ident, $l:expr) => {{
        let l: &[u8] = $l;
        if !lit_eq($s, $q, l) {
            return 0;
        }
        $q += l.len();
    }};
}

/// The fast recogniser reads at most this many bytes of one line; it is only entered
/// with that many bytes left in the buffer, so its reads need no bounds checks.
const SLACK: usize = 320;

/// `s[q..q + l.len()] == l`, eight bytes at a time.  Requires `q + l.len() + 8 <= s.len()`.
#[inline(always)]
fn lit_eq(s: &[u8], q: usize, l: &[u8]) -> bool {
    debug_assert!(q + l.len() + 8 <= s.len());
    let n = l.len();
    let mut i = 0usize;
    let mut diff = 0u64;
    unsafe {
        let ps = s.as_ptr().add(q);
        let pl = l.as_ptr();
        while i + 8 <= n {
            let a = std::ptr::read_unaligned(ps.add(i) as *const u64);
            let b = std::ptr::read_unaligned(pl.add(i) as *const u64);
            diff |= a ^ b;
            i += 8;
        }
        if i < n {
            if n >= 8 {
                let a = std::ptr::read_unaligned(ps.add(n - 8) as *const u64);
                let b = std::ptr::read_unaligned(pl.add(n - 8) as *const u64);
                diff |= a ^ b;
            } else {
                while i < n {
                    diff |= (*ps.add(i) ^ *pl.add(i)) as u64;
                    i += 1;
                }
            }
        }
    }
    diff == 0
}

/// A decimal number of at most 9 digits without a leading zero; `u32::MAX` otherwise.
/// Requires 10 readable bytes at `s[*q..]`.
#[inline(always)]
fn num(s: &[u8], q: &mut usize) -> u32 {
    debug_assert!(*q + 10 <= s.len());
    let p = unsafe { s.as_ptr().add(*q) };
    let at = |i: usize| -> u8 { unsafe { *p.add(i) } };
    let d = at(0).wrapping_sub(b'0');
    if d > 9 {
        return u32::MAX;
    }
    let mut v = d as u32;
    let mut i = 1usize;
    loop {
        let d2 = at(i).wrapping_sub(b'0');
        if d2 > 9 {
            break;
        }
        if i >= 9 {
            return u32::MAX;
        }
        v = v * 10 + d2 as u32;
        i += 1;
    }
    if d == 0 && i != 1 {
        return u32::MAX;
    }
    *q += i;
    v
}

macro_rules! num {
    ($s:ident, $q:ident) => {{
        let v = num($s, &mut $q);
        if v == u32::MAX {
            return 0;
        }
        v
    }};
}

/// `"binderInfo":"…"` value, already past the opening quote of the value.
#[inline(always)]
fn binder_info(s: &[u8], q: usize) -> usize {
    let r = &s[q..];
    if r.starts_with(b"default\"") {
        q + 8
    } else if r.starts_with(b"implicit\"") {
        q + 9
    } else if r.starts_with(b"instImplicit\"") {
        q + 13
    } else if r.starts_with(b"strictImplicit\"") {
        q + 15
    } else {
        0
    }
}

impl Fe {
    #[inline(always)]
    fn m(&self) -> &'static mut Nm {
        unsafe { &mut *self.m }
    }

    // ------------------------------------------------------------ freeze / thaw
    fn mk_view(&self) -> IFEnv {
        let e = &self.tier.env;
        ifenv_layer(e.next, e.firsts.len() as u64, from_le(e.nat_from, e.next), from_le(e.str_from, e.next))
    }
    fn freeze(&mut self) -> F<()> {
        if self.frozen {
            return Ok(());
        }
        self.st.freezes += 1;
        let mut ix = self.ix.take().unwrap();
        if self.lits_dirty {
            ix = match stream_index_freeze(&self.drv, ix) {
                Ok(x) => x,
                Err(_) => return bail("stream_index_freeze"),
            };
            self.lits_dirty = false;
        }
        self.tier = checker::freeze_tier(&mut self.drv.store, ix);
        self.view = self.mk_view();
        self.frozen = true;
        self.reenter()
    }
    fn reenter(&mut self) -> F<()> {
        let m = self.m();
        match m.enter(&self.tier, &mut self.wk, &self.view) {
            Ok(()) => Ok(()),
            Err(_) => bail("nm pins"),
        }
    }
    fn thaw(&mut self) {
        if !self.frozen {
            return;
        }
        let t = std::mem::replace(&mut self.tier, PersTier::empty());
        self.ix = Some(checker::thaw_tier(&mut self.drv.store, t));
        self.frozen = false;
    }

    // ------------------------------------------------------------ level-parameter sets
    fn pset_intern(&mut self, v: Vec<u32>) -> F<u16> {
        if let Some(&i) = self.pset_map.get(&v) {
            return Ok(i);
        }
        let i = self.psets.len();
        if i >= (PS_NONE as usize) - 1 {
            return bail("too many level-parameter sets");
        }
        self.psets.push(v.clone());
        self.pset_map.insert(v, i as u16);
        Ok(i as u16)
    }
    #[inline(always)]
    fn pun(&mut self, a: u16, b: u16) -> u16 {
        if a == b || b == 0 {
            a
        } else if a == 0 {
            b
        } else {
            self.pun_slow(a, b)
        }
    }
    #[inline(never)]
    fn pun_slow(&mut self, a: u16, b: u16) -> u16 {
        let (a, b) = if a < b { (a, b) } else { (b, a) };
        let k = ((a as usize).wrapping_mul(0x9E37) ^ (b as usize)) & 4095;
        let e = self.pun_cache[k];
        if e.0 == a && e.1 == b {
            return e.2;
        }
        self.st.pun_slow += 1;
        let (x, y) = (&self.psets[a as usize], &self.psets[b as usize]);
        let mut v = Vec::with_capacity(x.len() + y.len());
        let (mut i, mut j) = (0, 0);
        while i < x.len() || j < y.len() {
            if j >= y.len() || (i < x.len() && x[i] < y[j]) {
                v.push(x[i]);
                i += 1;
            } else if i >= x.len() || y[j] < x[i] {
                v.push(y[j]);
                j += 1;
            } else {
                v.push(x[i]);
                i += 1;
                j += 1;
            }
        }
        // the id space is checked where sets are born (levels); a union overflow poisons the result
        let r = match self.pset_intern(v) {
            Ok(r) => r,
            Err(_) => PS_NONE - 1,
        };
        self.pun_cache[k] = (a, b, r);
        r
    }
    fn lv_pset(&mut self, l: u32) -> F<u16> {
        let li = l as usize;
        if li < self.lv_ps.len() && self.lv_ps[li] != PS_NONE {
            return Ok(self.lv_ps[li]);
        }
        let x = self.m().lv[li];
        let r = match x.tag {
            L_ZERO => 0,
            L_SUCC => self.lv_pset(x.a)?,
            L_PARAM => self.pset_intern(vec![x.a])?,
            _ => {
                let a = self.lv_pset(x.a)?;
                let b = self.lv_pset(x.b)?;
                self.pun(a, b)
            }
        };
        if li >= self.lv_ps.len() {
            self.lv_ps.resize(li + 1, PS_NONE);
        }
        self.lv_ps[li] = r;
        Ok(r)
    }
    fn ll_pset(&mut self, ls: u32) -> F<u16> {
        let li = ls as usize;
        if li < self.ll_ps.len() && self.ll_ps[li] != PS_NONE {
            return Ok(self.ll_ps[li]);
        }
        let xs = self.m().ll_vec(ls);
        let mut r = 0u16;
        for l in xs {
            let p = self.lv_pset(l)?;
            r = self.pun(r, p);
        }
        if li >= self.ll_ps.len() {
            self.ll_ps.resize(li + 1, PS_NONE);
        }
        self.ll_ps[li] = r;
        Ok(r)
    }
    /// Every level parameter the node mentions is among `lps`.
    fn pset_within(&self, n: u32, lps: &[u32]) -> bool {
        let p = self.m().nps[n as usize];
        if p == 0 {
            return true;
        }
        if p == PS_NONE - 1 {
            return false;
        }
        self.psets[p as usize].iter().all(|x| lps.contains(x))
    }

    // ------------------------------------------------------------ declared / deps
    #[inline(always)]
    fn declared(&self, c: u32) -> bool {
        let ci = &self.m().cinfo[c as usize];
        ci.kind != K_NONE || ci.old
    }
    fn lits(&mut self, k: usize) -> bool {
        if self.lit_ok[k] {
            return true;
        }
        let m = self.m();
        if !m.pins_ok {
            return false;
        }
        let p = &m.p;
        let nat = [p.nat, p.nat_zero, p.nat_succ];
        let bytes = [p.byte_array, p.byte_array_mk, p.array, p.array_mk, p.uint8, p.uint8_of_nat, p.list, p.list_nil, p.list_cons];
        let strs = [p.string, p.string_of_byte_array];
        let mut r = nat.iter().all(|&c| self.declared(c));
        if k >= 1 {
            r = r && bytes.iter().all(|&c| self.declared(c));
        }
        if k >= 2 {
            r = r && strs.iter().all(|&c| self.declared(c));
        }
        if r {
            self.lit_ok[k] = true;
        }
        r
    }
    /// Every constant below `n` is declared (and every literal's support constants are):
    /// the bit is set once, the environment only grows.
    fn deps_ok(&mut self, n: u32) -> bool {
        let m = self.m();
        let nd = m.nd[n as usize];
        if nd.flags & NF_OK != 0 {
            return true;
        }
        if !self.bad.is_empty() && self.bad.contains(&n) {
            return false;
        }
        self.st.ok_walk += 1;
        let r = match nd.tag {
            N_BVAR | N_SORT => true,
            N_CONST => self.declared(nd.a),
            N_APP | N_LAM | N_PI => self.deps_ok(nd.a) && self.deps_ok(nd.b),
            N_LET => self.deps_ok(nd.a) && self.deps_ok(nd.b) && self.deps_ok(nd.c),
            N_PROJ => self.declared(nd.a) && self.deps_ok(nd.b),
            N_NAT | N_BIG => self.lits(0),
            N_BYTES => self.lits(1),
            N_STR => self.lits(2),
            _ => false,
        };
        if r {
            m.nd[n as usize].flags |= NF_OK;
        } else {
            self.bad.insert(n);
        }
        r
    }
    /// The node has a loose bound variable.  The stored range saturates at 65535
    /// ("65535 or more"); only then is the exact range computed, by a walk.
    fn loose(&self, n: u32) -> bool {
        let r = self.m().nd[n as usize].rng;
        if r != 65535 {
            return r != 0;
        }
        self.exact_rng(n, &mut HashMap::new()) != 0
    }
    fn exact_rng(&self, n: u32, memo: &mut HashMap<u32, u64>) -> u64 {
        let nd = self.m().nd[n as usize];
        if nd.rng != 65535 {
            return nd.rng as u64;
        }
        if let Some(&r) = memo.get(&n) {
            return r;
        }
        let r = match nd.tag {
            N_BVAR => nd.a as u64 + 1,
            N_APP => self.exact_rng(nd.a, memo).max(self.exact_rng(nd.b, memo)),
            N_LAM | N_PI => self.exact_rng(nd.a, memo).max(self.exact_rng(nd.b, memo).saturating_sub(1)),
            N_LET => self.exact_rng(nd.a, memo).max(self.exact_rng(nd.b, memo)).max(self.exact_rng(nd.c, memo).saturating_sub(1)),
            N_PROJ => self.exact_rng(nd.b, memo),
            _ => 0,
        };
        memo.insert(n, r);
        r
    }
    fn mentions(&self, n: u32, seen: &mut HashSet<u32>, f: &dyn Fn(&Node) -> bool) -> bool {
        if !seen.insert(n) {
            return false;
        }
        let nd = self.m().nd[n as usize];
        if f(&nd) {
            return true;
        }
        match nd.tag {
            N_APP | N_LAM | N_PI => self.mentions(nd.a, seen, f) || self.mentions(nd.b, seen, f),
            N_LET => self.mentions(nd.a, seen, f) || self.mentions(nd.b, seen, f) || self.mentions(nd.c, seen, f),
            N_PROJ => self.mentions(nd.b, seen, f),
            _ => false,
        }
    }
    /// con-ron's `unresolved_consts_fail`.
    fn unresolved(&mut self, wh: &[u32], name: u32, n: u32) -> CheckError {
        if !self.lits(2) && self.mentions(n, &mut HashSet::new(), &|x| x.tag == N_STR) {
            return CheckError::NotImplemented(code_points(&M_STR));
        }
        let w = text::cat(code_points(wh), &self.render(name));
        let sa = self.m().p.sorry_ax;
        if self.mentions(n, &mut HashSet::new(), &|x| x.tag == N_CONST && x.a == sa) {
            CheckError::NotImplemented(text::cat(code_points(&M_SORRY_IN), &w))
        } else {
            CheckError::Invalid(text::cat(code_points(&M_UNKNOWN_CONST_IN), &w))
        }
    }
    fn render(&self, word: u32) -> Vec<u32> {
        let n = NIdx::of_word(word);
        let r = if self.frozen {
            crate::arena::env::read_name(&self.tier, &self.wk.store, &n)
        } else {
            crate::arena::env::read_name(&self.empty, &self.drv.store, &n)
        };
        match r {
            Ok(x) => kname::render(&x),
            Err(_) => cps("?"),
        }
    }

    // ------------------------------------------------------------ node builders
    #[inline(always)]
    fn push(&mut self, tag: u8, a: u32, b: u32, c: u32, flags: u8, rng: u32, mut mask: u64, ps: u16) {
        let m = self.m();
        if rng <= 63 {
            mask &= (1u64 << rng) - 1;
        }
        let id = m.nd.len() as u32;
        m.nd.push(Node { a, b, c, tag, flags, rng: rng.min(65535) as u16 });
        // a and b are child nodes for every tag this builder is called with (app, binder, let)
        m.nmask.push_from(mask, a as usize, b as usize);
        m.nps.push(ps);
        if m.hc {
            m.node_ins(id);
        }
        self.xi.push(id);
        self.n_ie += 1;
    }
    #[inline(always)]
    fn dx(&self, i: u32) -> u32 {
        match &self.dup {
            Some(d) => d.xe[i as usize],
            None => 0,
        }
    }
    #[inline(never)]
    fn dnote(&mut self, tag: u8, a: u32, b: u32, c: u32, name: u32, bi: u8) {
        if let Some(d) = &mut self.dup {
            let next = d.map.len() as u32;
            let e = *d.map.entry((tag, a, b, c, name, bi)).or_insert(next);
            d.by_tag[tag as usize & 15][0] += 1;
            if e != next {
                d.by_tag[tag as usize & 15][1] += 1;
            }
            d.xe.push(e);
        }
    }
    /// Option Z: the node with this structural key exists already; the export index maps to it.
    #[inline(always)]
    fn hit(&mut self, tag: u8, a: u32, b: u32, c: u32) -> bool {
        let m = self.m();
        if !m.hc {
            return false;
        }
        let id = m.node_find(tag, a, b, c);
        if id == 0 {
            return false;
        }
        self.xi.push(id);
        self.n_ie += 1;
        self.st.hc_hit[tag as usize & 15] += 1;
        true
    }
    #[inline(always)]
    fn add_app(&mut self, f: u32, a: u32) {
        if self.hit(N_APP, f, a, 0) {
            return;
        }
        let m = self.m();
        let (nf, na) = (m.nd[f as usize], m.nd[a as usize]);
        let mask = m.nmask.g(f as usize) | m.nmask.g(a as usize);
        let ps = self.pun(m.nps[f as usize], m.nps[a as usize]);
        let fl = ((nf.flags | na.flags) & NF_LP) | (nf.flags & na.flags & NF_OK);
        let hd = if nf.tag == N_APP { nf.c } else { f };
        self.push(N_APP, f, a, hd, fl, (nf.rng as u32).max(na.rng as u32), mask, ps);
    }
    #[inline(always)]
    fn add_bind(&mut self, tag: u8, t: u32, b: u32) {
        if self.hit(tag, t, b, 0) {
            return;
        }
        let m = self.m();
        let (nt, nb) = (m.nd[t as usize], m.nd[b as usize]);
        let mask = m.nmask.g(t as usize) | Nm::shift_down(m.nmask.g(b as usize));
        let ps = self.pun(m.nps[t as usize], m.nps[b as usize]);
        let fl = ((nt.flags | nb.flags) & NF_LP) | (nt.flags & nb.flags & NF_OK);
        self.push(tag, t, b, 0, fl, (nt.rng as u32).max(rng_dec(nb.rng)), mask, ps);
    }
    fn add_let(&mut self, t: u32, v: u32, b: u32) {
        if self.hit(N_LET, t, v, b) {
            return;
        }
        let m = self.m();
        let (nt, nv, nb) = (m.nd[t as usize], m.nd[v as usize], m.nd[b as usize]);
        let mask = m.nmask.g(t as usize) | m.nmask.g(v as usize) | Nm::shift_down(m.nmask.g(b as usize));
        let p1 = self.pun(m.nps[t as usize], m.nps[v as usize]);
        let ps = self.pun(p1, m.nps[b as usize]);
        let fl = ((nt.flags | nv.flags | nb.flags) & NF_LP) | (nt.flags & nv.flags & nb.flags & NF_OK);
        let rng = (nt.rng as u32).max(nv.rng as u32).max(rng_dec(nb.rng));
        self.push(N_LET, t, v, b, fl, rng, mask, ps);
    }
    fn add_bvar(&mut self, i: u32) {
        if self.hit(N_BVAR, i, 0, 0) {
            return;
        }
        let mask = if i < 63 { 1u64 << i } else { OVF };
        let m = self.m();
        let id = m.nd.len() as u32;
        m.nd.push(Node { a: i, b: 0, c: 0, tag: N_BVAR, flags: NF_OK, rng: (i + 1).min(65535) as u16 });
        m.nmask.push(mask);
        m.nps.push(0);
        if m.hc {
            m.node_ins(id);
        }
        self.xi.push(id);
        self.n_ie += 1;
    }
    fn add_sort(&mut self, l: u32) -> F<()> {
        if self.hit(N_SORT, l, 0, 0) {
            return Ok(());
        }
        let ps = self.lv_pset(l)?;
        let f = if self.m().lv[l as usize].flags & LF_PARAM != 0 { NF_LP } else { 0 };
        self.push(N_SORT, l, 0, 0, f | NF_OK, 0, 0, ps);
        Ok(())
    }
    #[inline(always)]
    fn cid_of_name(&mut self, ni: u32) -> u32 {
        let c = self.ncid[ni as usize];
        if c != 0 {
            return c - 1;
        }
        let w = self.sd.names.dense[ni as usize].word;
        let c = self.m().cid_of(w);
        self.ncid[ni as usize] = c + 1;
        c
    }
    fn add_const(&mut self, ni: u32, ls: u32) -> F<()> {
        let c = self.cid_of_name(ni);
        if self.hit(N_CONST, c, ls, 0) {
            if self.declared(c) {
                let id = *self.xi.last().unwrap();
                self.m().nd[id as usize].flags |= NF_OK;
            }
            return Ok(());
        }
        let ps = self.ll_pset(ls)?;
        let mut f = if self.m().ll_idx[ls as usize].2 { NF_LP } else { 0 };
        if self.declared(c) {
            f |= NF_OK;
        }
        self.push(N_CONST, c, ls, 0, f, 0, 0, ps);
        Ok(())
    }
    fn add_proj(&mut self, ni: u32, idx: u32, x: u32) {
        let c = self.cid_of_name(ni);
        if self.hit(N_PROJ, c, x, idx) {
            return;
        }
        let m = self.m();
        let nx = m.nd[x as usize];
        let mut f = nx.flags & NF_LP;
        if nx.flags & NF_OK != 0 && self.declared(c) {
            f |= NF_OK;
        }
        let (mask, ps) = (m.nmask.g(x as usize), m.nps[x as usize]);
        self.push(N_PROJ, c, x, idx, f, nx.rng as u32, mask, ps);
    }
    fn add_lit(&mut self, l: &kexpr::Literal) {
        let m = self.m();
        m.fe_ingest = true;
        let n = m.mk_lit_node(l);
        m.fe_ingest = false;
        let k = match m.nd[n as usize].tag {
            N_STR => 2,
            N_BYTES => 1,
            _ => 0,
        };
        if self.lits(k) {
            m.nd[n as usize].flags |= NF_OK;
        }
        self.xi.push(n);
        self.n_ie += 1;
    }
    /// The level list of a constant's universe arguments (export level indices).
    #[inline(always)]
    fn levels_of(&mut self, us: &[u32]) -> u32 {
        match us.len() {
            0 => 0,
            1 => {
                let u = us[0] as usize;
                let r = self.ll1[u];
                if r != 0 {
                    return r - 1;
                }
                let l = self.lvl[u];
                let r = self.m().ll_levels(&[l]);
                self.ll1[u] = r + 1;
                r
            }
            _ => {
                let mut xs = [0u32; 16];
                if us.len() <= 16 {
                    for (i, &u) in us.iter().enumerate() {
                        xs[i] = self.lvl[u as usize];
                    }
                    self.m().ll_levels(&xs[..us.len()])
                } else {
                    let v: Vec<u32> = us.iter().map(|&u| self.lvl[u as usize]).collect();
                    self.m().ll_levels(&v)
                }
            }
        }
    }

    // ------------------------------------------------------------ the fast line recogniser
    /// One canonical lean4export expression line at `b[p..]`: the position after it, or 0
    /// if the line is anything else (then con-ron's scanner reads it).
    #[inline(always)]
    fn fast(&mut self, b: &[u8], p: usize) -> usize {
        let s = &b[p..];
        if s.len() < SLACK {
            return 0;
        }
        let mut q = 0usize;
        let n_ie = self.n_ie;
        match s[2] {
            b'a' => {
                lit!(s, q, b"{\"app\":{\"arg\":");
                let a = num!(s, q);
                lit!(s, q, b",\"fn\":");
                let f = num!(s, q);
                lit!(s, q, b"},\"ie\":");
                let i = num!(s, q);
                lit!(s, q, b"}\n");
                if i != n_ie || a >= n_ie || f >= n_ie {
                    return 0;
                }
                if self.dup.is_some() {
                    let (x, y) = (self.dx(f), self.dx(a));
                    self.dnote(N_APP, x, y, 0, 0, 0);
                }
                self.add_app(self.xi[f as usize], self.xi[a as usize]);
            }
            b'f' => {
                lit!(s, q, b"{\"forallE\":{\"binderInfo\":\"");
                let q0 = q;
                q = binder_info(s, q);
                if q == 0 {
                    return 0;
                }
                lit!(s, q, b",\"body\":");
                let bd = num!(s, q);
                lit!(s, q, b",\"name\":");
                let _n = num!(s, q);
                lit!(s, q, b",\"type\":");
                let t = num!(s, q);
                lit!(s, q, b"},\"ie\":");
                let i = num!(s, q);
                lit!(s, q, b"}\n");
                if i != n_ie || bd >= n_ie || t >= n_ie {
                    return 0;
                }
                if self.dup.is_some() {
                    let (x, y) = (self.dx(t), self.dx(bd));
                    self.dnote(N_PI, x, y, 0, _n, s[q0 + 2]);
                }
                self.add_bind(N_PI, self.xi[t as usize], self.xi[bd as usize]);
            }
            b'c' => {
                lit!(s, q, b"{\"const\":{\"name\":");
                let n = num!(s, q);
                lit!(s, q, b",\"us\":[");
                let mut us = [0u32; 16];
                let mut k = 0usize;
                if s[q] != b']' {
                    loop {
                        let u = num!(s, q);
                        if k >= 16 || (u as usize) >= self.lvl.len() {
                            return 0;
                        }
                        us[k] = u;
                        k += 1;
                        if s[q] == b',' {
                            q += 1;
                        } else {
                            break;
                        }
                    }
                }
                lit!(s, q, b"]},\"ie\":");
                let i = num!(s, q);
                lit!(s, q, b"}\n");
                if i != n_ie || (n as usize) >= self.ncid.len() {
                    return 0;
                }
                let ls = self.levels_of(&us[..k]);
                if self.add_const(n, ls).is_err() {
                    // nothing was pushed
                    return 0;
                }
                if self.dup.is_some() {
                    let c = self.cid_of_name(n);
                    self.dnote(N_CONST, c, ls, 0, 0, 0);
                }
            }
            b'b' => {
                lit!(s, q, b"{\"bvar\":");
                let k = num!(s, q);
                lit!(s, q, b",\"ie\":");
                let i = num!(s, q);
                lit!(s, q, b"}\n");
                if i != n_ie {
                    return 0;
                }
                self.dnote(N_BVAR, k, 0, 0, 0, 0);
                self.add_bvar(k);
            }
            b'i' if s[3] == b'n' => {
                lit!(s, q, b"{\"in\":");
                let i = num!(s, q);
                if i as usize != self.ncid.len() {
                    return 0;
                }
                let nr = if s[q + 2] == b's' {
                    lit!(s, q, b",\"str\":{\"pre\":");
                    let pre = num!(s, q);
                    lit!(s, q, b",\"str\":\"");
                    let st = q;
                    // plain ASCII without escapes, at most 200 bytes
                    while q - st < 200 {
                        let c = s[q];
                        if c < 0x20 || c >= 0x7f || c == b'"' || c == b'\\' {
                            break;
                        }
                        q += 1;
                    }
                    let en = q;
                    lit!(s, q, b"\"}}\n");
                    scan_records::NameRec::Str(pre as u64, s[st..en].iter().map(|&c| c as u32).collect())
                } else {
                    lit!(s, q, b",\"num\":{\"i\":");
                    let k = num!(s, q);
                    lit!(s, q, b",\"pre\":");
                    let pre = num!(s, q);
                    lit!(s, q, b"}}\n");
                    scan_records::NameRec::Num(pre as u64, k as u64)
                };
                if self.name_line(i as u64, &nr).is_err() {
                    // the scanner's path reports it
                    return 0;
                }
            }
            b'i' => {
                lit!(s, q, b"{\"ie\":");
                let i = num!(s, q);
                if i != n_ie || q + 8 >= s.len() {
                    return 0;
                }
                match s[q + 2] {
                    b'l' if s[q + 3] == b'a' => {
                        lit!(s, q, b",\"lam\":{\"binderInfo\":\"");
                        let q0 = q;
                        q = binder_info(s, q);
                        if q == 0 {
                            return 0;
                        }
                        lit!(s, q, b",\"body\":");
                        let bd = num!(s, q);
                        lit!(s, q, b",\"name\":");
                        let _n = num!(s, q);
                        lit!(s, q, b",\"type\":");
                        let t = num!(s, q);
                        lit!(s, q, b"}}\n");
                        if bd >= n_ie || t >= n_ie {
                            return 0;
                        }
                        if self.dup.is_some() {
                            let (x, y) = (self.dx(t), self.dx(bd));
                            self.dnote(N_LAM, x, y, 0, _n, s[q0 + 2]);
                        }
                        self.add_bind(N_LAM, self.xi[t as usize], self.xi[bd as usize]);
                    }
                    b'l' => {
                        lit!(s, q, b",\"letE\":{\"body\":");
                        let bd = num!(s, q);
                        lit!(s, q, b",\"name\":");
                        let _n = num!(s, q);
                        lit!(s, q, b",\"nondep\":");
                        let nd = s[q];
                        if s[q..].starts_with(b"false") {
                            q += 5;
                        } else if s[q..].starts_with(b"true") {
                            q += 4;
                        } else {
                            return 0;
                        }
                        lit!(s, q, b",\"type\":");
                        let t = num!(s, q);
                        lit!(s, q, b",\"value\":");
                        let v = num!(s, q);
                        lit!(s, q, b"}}\n");
                        if bd >= n_ie || t >= n_ie || v >= n_ie {
                            return 0;
                        }
                        if self.dup.is_some() {
                            let (x, y, z) = (self.dx(t), self.dx(v), self.dx(bd));
                            self.dnote(N_LET, x, y, z, _n, nd);
                        }
                        self.add_let(self.xi[t as usize], self.xi[v as usize], self.xi[bd as usize]);
                    }
                    b's' if s[q + 3] == b't' => return 0,
                    b's' => {
                        lit!(s, q, b",\"sort\":");
                        let l = num!(s, q);
                        lit!(s, q, b"}\n");
                        if (l as usize) >= self.lvl.len() {
                            return 0;
                        }
                        let l = self.lvl[l as usize];
                        if self.add_sort(l).is_err() {
                            return 0;
                        }
                        self.dnote(N_SORT, l, 0, 0, 0, 0);
                    }
                    b'p' => {
                        lit!(s, q, b",\"proj\":{\"idx\":");
                        let k = num!(s, q);
                        lit!(s, q, b",\"struct\":");
                        let x = num!(s, q);
                        lit!(s, q, b",\"typeName\":");
                        let n = num!(s, q);
                        lit!(s, q, b"}}\n");
                        if x >= n_ie || (n as usize) >= self.ncid.len() {
                            return 0;
                        }
                        if self.dup.is_some() {
                            let (c, y) = (self.cid_of_name(n), self.dx(x));
                            self.dnote(N_PROJ, c, y, k, 0, 0);
                        }
                        self.add_proj(n, k, self.xi[x as usize]);
                    }
                    _ => return 0,
                }
            }
            _ => return 0,
        }
        p + q
    }

    // ------------------------------------------------------------ every other line
    fn ie(&self, i: u64) -> F<u32> {
        if i < self.n_ie as u64 {
            Ok(self.xi[i as usize])
        } else {
            Err(merr(text::cat(cps("undefined expr index "), &text::u64_str(i)), self.line_no + 1))
        }
    }
    fn name_ix(&self, i: u64) -> F<u32> {
        if i < self.ncid.len() as u64 {
            Ok(i as u32)
        } else {
            Err(merr(text::cat(cps("undefined name index "), &text::u64_str(i)), self.line_no + 1))
        }
    }
    fn level_ix(&self, i: u64) -> F<u32> {
        if i < self.lvl.len() as u64 {
            Ok(self.lvl[i as usize])
        } else {
            Err(merr(text::cat(cps("undefined level index "), &text::u64_str(i)), self.line_no + 1))
        }
    }
    fn slow_expr(&mut self, i: u64, e: &ExprRec) -> F<()> {
        self.slow_expr_go(i, e)?;
        if self.dup.is_some() {
            let id = *self.xi.last().unwrap();
            let nd = self.m().nd[id as usize];
            let x = |s: &Self, i: &u64| s.dx(*i as u32);
            let bic = |b: &scan_records::BinderInfoRec| match b {
                scan_records::BinderInfoRec::Default => b'f',
                scan_records::BinderInfoRec::Implicit => b'p',
                scan_records::BinderInfoRec::StrictImplicit => b'r',
                scan_records::BinderInfoRec::InstImplicit => b's',
            };
            match e {
                ExprRec::App(f, a) => self.dnote(N_APP, x(self, f), x(self, a), 0, 0, 0),
                ExprRec::Lam(n, bi, t, b) => self.dnote(N_LAM, x(self, t), x(self, b), 0, *n as u32, bic(bi)),
                ExprRec::ForallE(n, bi, t, b) => self.dnote(N_PI, x(self, t), x(self, b), 0, *n as u32, bic(bi)),
                ExprRec::LetE(n, t, v, b, nd) => self.dnote(N_LET, x(self, t), x(self, v), x(self, b), *n as u32, if *nd { b't' } else { b'f' }),
                ExprRec::Proj(_, ix, y) => self.dnote(N_PROJ, nd.a, x(self, y), *ix as u32, 0, 0),
                _ => self.dnote(nd.tag, nd.a, nd.b, nd.c, 0, 0),
            }
        }
        Ok(())
    }
    fn slow_expr_go(&mut self, i: u64, e: &ExprRec) -> F<()> {
        if i < self.n_ie as u64 {
            return Err(merr(export_c::rebound_error(&cps("expression"), i), self.line_no + 1));
        }
        if i != self.n_ie as u64 {
            return bail("expression indices are not sequential");
        }
        if self.n_ie >= u32::MAX - self.base - 16 {
            return bail("too many expressions");
        }
        match e {
            ExprRec::Bvar(k) => {
                if *k >= (1 << 30) {
                    return bail("huge bvar index");
                }
                self.add_bvar(*k as u32);
            }
            ExprRec::Sort(u) => {
                let l = self.level_ix(*u)?;
                self.add_sort(l)?;
            }
            ExprRec::Const(n, us) => {
                let ni = self.name_ix(*n)?;
                let mut xs = Vec::with_capacity(us.len());
                for u in us.iter() {
                    xs.push(self.level_ix(*u)?);
                }
                let ls = self.m().ll_levels(&xs);
                self.add_const(ni, ls)?;
            }
            ExprRec::App(f, a) => {
                let f = self.ie(*f)?;
                let a = self.ie(*a)?;
                self.add_app(f, a);
            }
            ExprRec::Lam(_, _, t, b) => {
                let t = self.ie(*t)?;
                let b = self.ie(*b)?;
                self.add_bind(N_LAM, t, b);
            }
            ExprRec::ForallE(_, _, t, b) => {
                let t = self.ie(*t)?;
                let b = self.ie(*b)?;
                self.add_bind(N_PI, t, b);
            }
            ExprRec::LetE(_, t, v, b, _) => {
                let t = self.ie(*t)?;
                let v = self.ie(*v)?;
                let b = self.ie(*b)?;
                self.add_let(t, v, b);
            }
            ExprRec::Proj(tn, ix, x) => {
                let ni = self.name_ix(*tn)?;
                let x = self.ie(*x)?;
                if *ix >= (1 << 32) {
                    return bail("huge projection index");
                }
                self.add_proj(ni, *ix as u32, x);
            }
            ExprRec::NatVal(d) => match nat_decimal::from_decimal(d) {
                None => return Err(merr(scan_records::err_tag_describe(&ErrTag::BadNatVal), self.line_no + 1)),
                Some(n) => self.add_lit(&kexpr::literal_nat(n)),
            },
            ExprRec::StrVal(s) => self.add_lit(&kexpr::literal_str(code_points(s))),
            ExprRec::ByteArrayVal(bs) => self.add_lit(&kexpr::literal_bytes(kexpr::bytes_copy(bs))),
        }
        Ok(())
    }
    #[inline(never)]
    fn name_line(&mut self, i: u64, nr: &scan_records::NameRec) -> F<()> {
        if i > self.ncid.len() as u64 {
            return bail("name indices are not sequential");
        }
        self.thaw();
        if let Err(e) = export_c::parse_name_entry_d(&self.empty, &mut self.drv.store, &mut self.sd, i, nr) {
            return Err(perr(e, self.line_no + 1));
        }
        self.st.names += 1;
        self.ncid.push(0);
        Ok(())
    }
    #[inline(never)]
    fn slow(&mut self, b: &[u8], p: usize) -> F<usize> {
        self.st.slow += 1;
        let (r, j) = match scan_scanner::scan_line_fwd(b, p) {
            Err(e) => {
                let e2 = ScanErr { offset: export_c::rel_offset(e.offset, p), what: e.what };
                return Err(Fail::Parse(export_c::scan_err_to_check(&e2), self.line_no + 1));
            }
            Ok(x) => x,
        };
        if j == 0 || j <= p {
            return bail("incomplete line");
        }
        if !export_c::line_rec_placed(self.line_no == 0, &r) {
            return Err(merr(export_c::line_rec_misplaced(&r), self.line_no + 1));
        }
        let line = self.line_no + 1;
        match &r {
            LineRec::Header => {}
            LineRec::Name(i, nr) => self.name_line(*i, nr)?,
            LineRec::Level(i, lr) => {
                self.st.levels += 1;
                if *i > self.lvl.len() as u64 {
                    return bail("level indices are not sequential");
                }
                self.thaw();
                if let Err(e) = export_c::parse_level_entry_d(&self.empty, &mut self.drv.store, &mut self.sd, *i, lr) {
                    return Err(perr(e, line));
                }
                let m = self.m();
                let id = match lr {
                    LevelRec::Succ(u) => m.lv_mk(L_SUCC, self.lvl[*u as usize], 0),
                    LevelRec::Max(a, b) => m.lv_mk(L_MAX, self.lvl[*a as usize], self.lvl[*b as usize]),
                    LevelRec::Imax(a, b) => m.lv_mk(L_IMAX, self.lvl[*a as usize], self.lvl[*b as usize]),
                    LevelRec::Param(n) => m.lv_mk(L_PARAM, self.sd.names.dense[*n as usize].word, 0),
                };
                self.lv_pset(id)?;
                self.lvl.push(id);
                self.ll1.push(0);
            }
            LineRec::Expr(i, e) => self.slow_expr(*i, e)?,
            LineRec::Decl(d) => {
                if self.parse_only {
                    self.n_decl += 1;
                    return Ok(j);
                }
                let t0 = instr_now();
                let r = self.decl(d);
                self.st.i_decl += instr_now() - t0;
                self.n_decl += 1;
                r?;
            }
        }
        Ok(j)
    }
    fn lines(&mut self, b: &[u8]) -> F<()> {
        let n = b.len();
        let mut p = 0usize;
        while p < n {
            let q = self.fast(b, p);
            if q != 0 {
                p = q;
            } else {
                p = self.slow(b, p)?;
            }
            self.line_no += 1;
        }
        Ok(())
    }

    // ------------------------------------------------------------ records
    fn pos(&self) -> u64 {
        self.pkeys.len() as u64 + self.n_decl - self.n_picked
    }
    fn decl(&mut self, d: &DeclRec) -> F<()> {
        const SAFE: [u32; 4] = [115, 97, 102, 101];
        let (cv, val, kind) = match d {
            DeclRec::Thm(cv, v) => (cv, *v, K_THM),
            DeclRec::Defn(cv, v, _, s) if text::cps_beq(s, &SAFE) => (cv, *v, K_DEFN),
            DeclRec::Opaq(cv, v, false) => (cv, *v, K_AX),
            _ => return self.old_decl(d),
        };
        let nn = self.ncid.len() as u64;
        let ne = self.n_ie as u64;
        if cv.name >= nn || cv.ty >= ne || val >= ne || cv.level_params.iter().any(|&l| l >= nn) {
            return self.old_decl(d);
        }
        let w = self.sd.names.dense[cv.name as usize].word;
        if self.special.contains(&w) {
            return self.old_decl(d);
        }
        let lps: Vec<u32> = cv.level_params.iter().map(|&l| self.sd.names.dense[l as usize].word).collect();
        let hint = match d {
            DeclRec::Defn(_, _, h, _) => match h {
                HintsRec::Abbrev => (u64::MAX, false),
                HintsRec::Opaque => (0, false),
                HintsRec::Regular(x) => {
                    if *x == u64::MAX {
                        return bail("height overflow");
                    }
                    (*x + 1, true)
                }
            },
            _ => (0, false),
        };
        self.st.decls_nm += 1;
        let c = self.cid_of_name(cv.name as u32);
        let (ty, vl) = (self.xi[cv.ty as usize], self.xi[val as usize]);
        let label = match kind {
            K_THM => "theorem",
            K_DEFN => "def",
            _ => "opaque",
        };
        let pos = self.pos();
        if names_on() {
            let me: String = self.render(w).iter().filter_map(|&x| char::from_u32(x)).collect();
            eprintln!("NMFE begin {} {}", label, me);
            if std::env::var("NM_WATCH").map(|x| x == me).unwrap_or(false) {
                super::nm().sw_trace = std::env::var("NM_WTRACE").ok().and_then(|v| v.parse::<u32>().ok()).unwrap_or(2);
            }
        }
        match self.plain(c, w, &lps, ty, vl, kind, hint) {
            Ok(()) => Ok(()),
            Err(e) => Err(Fail::Check(e, label, w, pos)),
        }
    }
    /// A theorem, definition or opaque record at a name with no special treatment.
    fn plain(&mut self, c: u32, w: u32, lps: &[u32], ty: u32, vl: u32, kind: u8, hint: (u64, bool)) -> R<()> {
        let t0 = instr_now();
        let e0 = if decl_out().is_some() { super::hook::ev_snap() } else { [0; 7] };
        let inv = |m: &[u32]| CheckError::Invalid(code_points(m));
        // 1. the name is fresh
        if self.declared(c) {
            return Err(inv(&M_DUP_DECL));
        }
        // 2. (certified-operation names, compiler-trust names, sorryAx, literal names: all
        //    special, never here)  3. the level parameters are distinct
        for i in 0..lps.len() {
            if lps[i + 1..].contains(&lps[i]) {
                return Err(inv(&M_DUP_UNIV));
            }
        }
        let m = self.m();
        // 4. no loose bound variable in the type (free variables do not exist in an export)
        if m.nd[ty as usize].rng != 0 && self.loose(ty) {
            return Err(inv(&M_LOOSE_TYPE));
        }
        // 5. the type's level parameters are declared
        if !self.pset_within(ty, lps) {
            return Err(inv(&M_UNDECL_TYPE));
        }
        // 6. the type's constants are declared
        self.bad.clear();
        if !self.deps_ok(ty) {
            return Err(self.unresolved(&M_W_TYPE_OF, w, ty));
        }
        if self.freeze().is_err() {
            return Err(internal("nm-fe: freeze"));
        }
        let t1 = instr_now();
        self.st.i_fd += t1 - t0;
        // 7. the type is a type
        m.boundary();
        m.eager = false;
        let fr = m.fr_root(0);
        let t = m.infer(ty, fr, true)?;
        let u = m.ensure_sort(t)?;
        // 8. a theorem's statement is a proposition
        if kind == K_THM && !m.lv_eq(u, 0) {
            return Err(inv(&M_THM_NOT_PROP));
        }
        let t2 = instr_now();
        self.st.i_nm += t2 - t1;
        // 9. the value: no loose bound variable, level parameters declared, constants declared
        if m.nd[vl as usize].rng != 0 && self.loose(vl) {
            return Err(inv(&M_LOOSE_VALUE));
        }
        if !self.pset_within(vl, lps) {
            return Err(inv(&M_UNDECL_VALUE));
        }
        self.bad.clear();
        if !self.deps_ok(vl) {
            return Err(self.unresolved(&M_W_VALUE_OF, w, vl));
        }
        let t3 = instr_now();
        self.st.i_fd += t3 - t2;
        // 10. the value has the declared type
        let fr = m.fr_root(0);
        let dt = m.eval(ty, fr)?;
        if !m.check_top(vl, fr, dt)? {
            return Err(inv(match kind {
                K_THM => &M_TYPE_MISMATCH_THM,
                K_DEFN => &M_TYPE_MISMATCH_DEFN,
                _ => &M_TYPE_MISMATCH_OPAQUE,
            }));
        }
        if m.poison {
            return Err(internal("nm: a packed field overflowed"));
        }
        let t4 = instr_now();
        self.st.i_nm += t4 - t3;
        // install
        let lpl = m.names_list(&lps.iter().map(|&x| NIdx::of_word(x)).collect());
        let mut ar = 0u32;
        let mut x = ty;
        while m.nd[x as usize].tag == N_PI {
            ar += 1;
            x = m.nd[x as usize].b;
        }
        let res_sort = if m.nd[x as usize].tag == N_SORT { m.nd[x as usize].a } else { NONE32 };
        let ci = &mut m.cinfo[c as usize];
        ci.ty = ty;
        ci.val = if kind == K_DEFN { vl } else { 0 };
        ci.lps = lpl;
        ci.nlps = lps.len() as u32;
        ci.rank = hint.0;
        ci.regular = hint.1;
        ci.pi_arity = ar;
        ci.res_sort = res_sort;
        ci.kind = kind;
        if self.eager.contains(&w) {
            if self.convert_const(c, u32::MAX).is_err() {
                return Err(internal("nm-fe: eager conversion"));
            }
        }
        let t5 = instr_now();
        self.st.i_fd += t5 - t4;
        if let Some(out) = decl_out() {
            // per-declaration line (diagnostics): kind, instructions of this record, event deltas, name
            use std::io::Write;
            let e1 = super::hook::ev_snap();
            let name: String = self.render(w).iter().filter_map(|&c| char::from_u32(c)).collect();
            let mut g = out.lock().unwrap();
            let _ = write!(g, "0 {} {}", if kind == K_THM { 2 } else { 1 }, t5 - t0);
            for k in 0..7 {
                let _ = write!(g, " {}", e1[k] - e0[k]);
            }
            let _ = writeln!(g, " {}", name);
        }
        Ok(())
    }

    // ------------------------------------------------------------ nm -> con-ron, on demand
    fn to_cr_level(&mut self, l: u32) -> F<LIdx> {
        if let Some(&w) = self.lconv.get(&l) {
            return Ok(LIdx::of_word(w));
        }
        let x = self.m().lv[l as usize];
        let v = match x.tag {
            L_ZERO => LNodeView::Zero,
            L_SUCC => LNodeView::Succ(self.to_cr_level(x.a)?),
            L_MAX => {
                let a = self.to_cr_level(x.a)?;
                LNodeView::Max(a, self.to_cr_level(x.b)?)
            }
            L_IMAX => {
                let a = self.to_cr_level(x.a)?;
                LNodeView::Imax(a, self.to_cr_level(x.b)?)
            }
            _ => LNodeView::Param(NIdx::of_word(x.a)),
        };
        match self.drv.store.intern_level(&self.empty, v) {
            Ok(h) => {
                self.lconv.insert(l, h.word);
                Ok(h)
            }
            Err(_) => bail("intern level"),
        }
    }
    /// The con-ron handle of a node (driver store thawed).  Constants met on the way are
    /// noted in `pend`.
    fn to_cr(&mut self, n: u32) -> F<EIdx> {
        if let Some(&w) = self.conv.get(&n) {
            return Ok(EIdx::of_word(w));
        }
        let m = self.m();
        let nd = m.nd[n as usize];
        let v = match nd.tag {
            N_BVAR => ENodeView::BVar(nd.a as u64),
            N_SORT => ENodeView::Sort(self.to_cr_level(nd.a)?),
            N_CONST => {
                self.pend.push(nd.a);
                let ls = m.ll_vec(nd.b);
                let mut hs = Vec::with_capacity(ls.len());
                for l in ls {
                    hs.push(self.to_cr_level(l)?);
                }
                let lsh = match self.drv.store.intern_levels(&self.empty, hs) {
                    Ok(h) => h,
                    Err(_) => return bail("intern levels"),
                };
                ENodeView::Const(NIdx::of_word(m.cinfo[nd.a as usize].name), lsh)
            }
            N_APP => {
                let f = self.to_cr(nd.a)?;
                ENodeView::App(f, self.to_cr(nd.b)?)
            }
            N_LAM => {
                let t = self.to_cr(nd.a)?;
                ENodeView::Lam(t, self.to_cr(nd.b)?)
            }
            N_PI => {
                let t = self.to_cr(nd.a)?;
                ENodeView::ForallE(t, self.to_cr(nd.b)?)
            }
            N_LET => {
                let t = self.to_cr(nd.a)?;
                let v = self.to_cr(nd.b)?;
                ENodeView::LetE(t, v, self.to_cr(nd.c)?)
            }
            N_PROJ => {
                self.pend.push(nd.a);
                let x = self.to_cr(nd.b)?;
                ENodeView::Proj(NIdx::of_word(m.cinfo[nd.a as usize].name), nd.c as u64, x)
            }
            N_NAT => ENodeView::Lit(kexpr::literal_nat(nat::from_u64(nd.a as u64))),
            N_BIG => ENodeView::Lit(kexpr::literal_nat(nat::clone(&m.nats[nd.a as usize]))),
            N_STR => ENodeView::Lit(kexpr::literal_str(m.blobs[nd.a as usize].clone())),
            N_BYTES => ENodeView::Lit(kexpr::literal_bytes(m.blobs[nd.a as usize].iter().map(|&x| x as u8).collect())),
            _ => return bail("bad node"),
        };
        let h = match self.drv.store.intern(&self.empty, v) {
            Ok(h) => h,
            Err(_) => return bail("intern"),
        };
        self.st.conv_nodes += 1;
        self.conv.insert(n, h.word);
        m.memo_handle(&h, n);
        Ok(h)
    }
    /// Give the old code's environment a constant nm checked (its own terms only).
    fn convert_const(&mut self, c: u32, depth: u32) -> F<()> {
        let m = self.m();
        let ci = &m.cinfo[c as usize];
        if ci.conv || ci.old || ci.kind == K_NONE {
            return Ok(());
        }
        self.thaw();
        let (name, kind, ty, val, lps, rank, regular) =
            (NIdx::of_word(ci.name), ci.kind, ci.ty, ci.val, ci.lps, ci.rank, ci.regular);
        let level_params: Vec<NIdx> = m.ll_vec(lps).into_iter().map(NIdx::of_word).collect();
        let np = self.pend.len();
        let ty = self.to_cr(ty)?;
        let cv = IConstantVal { name, level_params, ty };
        let info = match kind {
            K_THM => IConstantInfo::ThmInfo(cv),
            K_AX => IConstantInfo::AxiomInfo(cv),
            K_DEFN => {
                let v = self.to_cr(val)?;
                let h = if regular {
                    ReducibilityHint::Regular(rank - 1)
                } else if rank == 0 {
                    ReducibilityHint::Opaque
                } else {
                    ReducibilityHint::Abbrev
                };
                IConstantInfo::DefnInfo(cv, v, h)
            }
            _ => return bail("convert: kind"),
        };
        let more: Vec<u32> = if depth > 0 { self.pend[np..].to_vec() } else { Vec::new() };
        self.pend.truncate(np);
        let ix = self.ix.take().unwrap();
        self.ix = Some(insert_consts(ix, vec![info], 0));
        m.cinfo[c as usize].conv = true;
        self.lits_dirty = true;
        self.st.conv_consts += 1;
        for d in more {
            self.convert_const(d, depth - 1)?;
        }
        Ok(())
    }
    fn consts_of(&self, n: u32, seen: &mut HashSet<u32>, out: &mut Vec<u32>) {
        if !seen.insert(n) {
            return;
        }
        let nd = self.m().nd[n as usize];
        match nd.tag {
            N_CONST => out.push(nd.a),
            N_APP | N_LAM | N_PI => {
                self.consts_of(nd.a, seen, out);
                self.consts_of(nd.b, seen, out);
            }
            N_LET => {
                self.consts_of(nd.a, seen, out);
                self.consts_of(nd.b, seen, out);
                self.consts_of(nd.c, seen, out);
            }
            N_PROJ => {
                out.push(nd.a);
                self.consts_of(nd.b, seen, out);
            }
            _ => {}
        }
    }

    /// A record the old code checks: inductive block, quot, axiom, or a record at a name
    /// con-ron treats specially (or one whose parse fails: the old parse says how).
    fn old_decl(&mut self, d: &DeclRec) -> F<()> {
        let t0 = instr_now();
        let r = self.old_decl_go(d);
        self.st.i_old += instr_now() - t0;
        r
    }
    fn old_decl_go(&mut self, d: &DeclRec) -> F<()> {
        self.st.decls_old += 1;
        let line = self.line_no + 1;
        self.thaw();
        // the record's expressions, in con-ron's representation, at their export indices
        let mut ies: Vec<u64> = Vec::new();
        match d {
            DeclRec::Ax(cv, _) | DeclRec::Quot(cv, _) => ies.push(cv.ty),
            DeclRec::Defn(cv, v, _, _) | DeclRec::Thm(cv, v) | DeclRec::Opaq(cv, v, _) => {
                ies.push(cv.ty);
                ies.push(*v);
            }
            DeclRec::Ind(tys, cts, rcs) => {
                for t in tys.iter() {
                    ies.push(t.cv.ty);
                }
                for c in cts.iter() {
                    ies.push(c.cv.ty);
                }
                for r in rcs.iter() {
                    ies.push(r.cv.ty);
                    for ru in r.rules.iter() {
                        ies.push(ru.rhs);
                    }
                }
            }
        }
        self.pend.clear();
        let mut roots: Vec<u32> = Vec::new();
        for &i in ies.iter() {
            if i < self.n_ie as u64 {
                let n = self.xi[i as usize];
                roots.push(n);
                let h = self.to_cr(n)?;
                id_table_insert(&mut self.sd.exprs, i, h);
            }
        }
        self.sd.decls.clear();
        if let Err(e) = export_c::process_line_core_d(&self.empty, &self.drv.store, &mut self.sd, d) {
            return Err(perr(e, line));
        }
        let decl = match self.sd.decls.pop() {
            Some(x) => x,
            None => return bail("no record"),
        };
        let names: Vec<u32> = i_declaration_names(&decl).iter().map(|n| n.word).collect();
        let (label, lname) = match &decl {
            IDeclaration::AxiomDecl(cv) => ("axiom", cv.name.word),
            IDeclaration::DefnDecl(cv, _, _) => ("def", cv.name.word),
            IDeclaration::ThmDecl(cv, _) => ("theorem", cv.name.word),
            IDeclaration::OpaqueDecl(cv, _) => ("opaque", cv.name.word),
            IDeclaration::IndDecl(b, _) => ("inductive", b.first().map(|c| i_constant_info_name(c).word).unwrap_or(0)),
            IDeclaration::QuotDecl(_, cv) => ("quot", cv.name.word),
        };
        // the prepared order: the stream's own copy of a prelude record is checked FIRST by
        // con-ron, before everything else.  Checking it here, in place, is the same only if
        // it depends on nothing but itself and takes no other prelude record's name.
        let mut slot = None;
        for j in 0..self.pkeys.len() {
            if !self.pick[j] && names.contains(&self.pkeys[j]) {
                slot = Some(j);
                break;
            }
        }
        let pos;
        match slot {
            Some(j) => {
                self.pick[j] = true;
                pos = j as u64;
                let mut cs = Vec::new();
                let mut seen = HashSet::new();
                for &r in roots.iter() {
                    self.consts_of(r, &mut seen, &mut cs);
                }
                let m = self.m();
                if cs.iter().any(|&c| !names.contains(&m.cinfo[c as usize].name)) {
                    return bail("a prelude record that depends on the stream");
                }
                if names.iter().any(|w| self.p15.contains(w) && !self.pnames[j].contains(w)) {
                    return bail("a prelude record with another prelude record's name");
                }
            }
            None => {
                pos = self.pos();
                if names.iter().any(|w| self.p15.contains(w)) {
                    return bail("a prelude name outside its record");
                }
            }
        }
        // the ground hoist: a pinned Nat operation whose ground is not yet declared
        match is_nat_op_record(&mut self.drv, &decl) {
            Err(_) => return bail("is_nat_op_record"),
            Ok(None) => {}
            Ok(Some(c)) => match nat_op_deps(&mut self.drv, &c) {
                Err(_) => return bail("nat_op_deps"),
                Ok(gs) => {
                    for g in gs.iter() {
                        if g.word != c.word {
                            let gc = self.m().cid_of(g.word);
                            if !self.declared(gc) {
                                return bail("a pinned Nat operation before its ground");
                            }
                        }
                    }
                }
            },
        }
        // a name nm already holds must be seen by the old code (duplicate declaration)
        for w in names.iter() {
            if let Some(&c) = self.m().cmap.get(w) {
                self.convert_const(c, 0)?;
            }
        }
        // the constants the record mentions
        let direct = std::mem::take(&mut self.pend);
        let is_ind = matches!(decl, IDeclaration::IndDecl(_, _));
        let d0 = if is_ind { self.d_ind } else { self.d_other };
        for c in direct {
            self.convert_const(c, d0)?;
        }
        self.pend.clear();
        // the check, again while it asks for a constant nm holds
        let r = loop {
            self.freeze()?;
            unsafe {
                FE_WANT.clear();
            }
            let fe = self.mk_view();
            enter_record(&mut self.wk);
            let r = check_record(&self.tier, &mut self.wk, &self.mode, &self.ipins, None, fe, &decl).map(|_| ());
            leave_record(&mut self.wk);
            self.reenter()?;
            let want: Vec<u32> = unsafe { std::mem::take(&mut FE_WANT) };
            let m = self.m();
            let want: Vec<u32> = want.into_iter().filter(|&c| !m.cinfo[c as usize].conv).collect();
            if want.is_empty() {
                break r;
            }
            self.st.old_retries += 1;
            if std::env::var_os("NM_FE_TRACE").is_some() {
                let ns: Vec<String> = want.iter().map(|&c| self.render(m.cinfo[c as usize].name).iter().filter_map(|&x| char::from_u32(x)).collect()).collect();
                let me: String = self.render(lname).iter().filter_map(|&x| char::from_u32(x)).collect();
                eprintln!("NMFE retry {} {}: {}", label, me, ns.join(" "));
            }
            let d1 = if is_ind { self.d_miss } else { self.d_other };
            for c in want {
                self.convert_const(c, d1)?;
            }
        };
        if let Err(e) = r {
            return Err(Fail::Check(e, label, lname, pos));
        }
        if slot.is_some() {
            self.n_picked += 1;
        }
        // install: the record's constants, as con-ron's index holds them
        self.thaw();
        let ix = self.ix.take().unwrap();
        let n0 = ix.consts.len();
        let ix = match stream_index_add(&self.empty, &mut self.drv, ix, &decl) {
            Ok(x) => x,
            Err(_) => {
                self.ix = Some(stream_index_empty());
                return bail("stream_index_add");
            }
        };
        let m = self.m();
        for ci in ix.consts[n0..].iter() {
            let c = m.cid_of(i_constant_info_name(ci).word);
            let x = &mut m.cinfo[c as usize];
            if x.kind == K_NONE {
                x.old = true;
            }
        }
        self.ix = Some(ix);
        self.lits_dirty = true;
        Ok(())
    }

    fn report(&self) {
        let m = self.m();
        let s = &self.st;
        let e = |k: &str, v: u64| eprintln!("NMFE {:<22} {}", k, v);
        e("bytes", s.bytes);
        e("lines", s.lines);
        e("lines_slow", s.slow);
        e("names", s.names);
        e("levels", s.levels);
        e("exprs", self.n_ie as u64);
        e("decls", self.n_decl);
        e("decls_nm", s.decls_nm);
        e("decls_old", s.decls_old);
        e("old_retries", s.old_retries);
        e("old_misses", unsafe { FE_MISS });
        e("conv_consts", s.conv_consts);
        e("conv_nodes", s.conv_nodes);
        e("freezes", s.freezes);
        e("ok_walk_nodes", s.ok_walk);
        e("pset_union_slow", s.pun_slow);
        e("psets", self.psets.len() as u64);
        e("rt_nodes", m.rt_next as u64);
        e("hc", m.hc as u64);
        e("nodes_made", (m.nd.len() - self.base as usize) as u64);
        e("hc_slots", m.nhc.len() as u64);
        e("hc_entries", m.nhc_n as u64);
        e("B_xi", (self.xi.capacity() * 4) as u64);
        e("B_hc", (m.nhc.len() * 4) as u64);
        const TN: [&str; 16] = ["t0", "t1", "t2", "t3", "t4", "t5", "t6", "t7", "t8", "t9", "t10", "t11", "t12", "t13", "t14", "t15"];
        for t in 0..16 {
            let dl = self.dup.as_ref().map(|d| d.by_tag[t]).unwrap_or([0; 3]);
            if s.hc_hit[t] != 0 || dl[0] != 0 {
                eprintln!("NMFE dup tag {} ({}): lines {} structural-dup {} exact-dup {}", t, TN[t], dl[0], s.hc_hit[t], dl[1]);
            }
        }
        if let Some(d) = &self.dup {
            e("exact_classes", d.map.len() as u64);
        }
        e("B_nodes", (m.nd.capacity() * 16) as u64);
        e("B_nmask", (m.nmask.bytes()) as u64);
        e("B_nps", (m.nps.capacity() * 2) as u64);
        e("B_name_tabs", (self.ncid.capacity() * 4 + self.sd.names.dense.capacity() * 4) as u64);
        e("B_cinfo", (m.cinfo.capacity() * std::mem::size_of::<CInfo>()) as u64);
        e("n_cinfo", m.cinfo.len() as u64);
        e("B_ll", (m.ll.capacity() * 4 + m.ll_idx.capacity() * 12) as u64);
        e("n_levels", m.lv.len() as u64);
        e("n_level_lists", m.ll_idx.len() as u64);
        e("B_conv_memo", (self.conv.capacity() * 12) as u64);
        let (pers, ar) = if self.frozen { (&self.tier, &self.wk.store) } else { (&self.empty, &self.drv.store) };
        e("cr_expr_nodes", ar.node_count(pers) as u64);
        e("cr_name_nodes", ar.ns().node_count(pers) as u64);
        e("cr_level_nodes", ar.ls().node_count(pers) as u64);
        let mb = |s: &str, v: usize| eprintln!("NMMEM {:<22} {:>8.1} MB", s, v as f64 / 1048576.0);
        let persist = m.nd.capacity() * 16 + m.nmask.bytes() + m.nps.capacity() * 2;
        mb("nodes+masks+nps", persist);
        mb("cinfo", m.cinfo.capacity() * std::mem::size_of::<CInfo>());
        mb("levels+lists", m.lv.capacity() * 12 + m.ll.capacity() * 4 + m.ll_idx.capacity() * 12 + m.linst_memo.bytes() + m.lsinst_memo.bytes() + m.inst_tab.bytes());
        mb("fe index tabs", self.ncid.capacity() * 4 + self.sd.names.dense.capacity() * 4 + self.lvl.capacity() * 4 + self.ll1.capacity() * 4 + self.conv.capacity() * 12);
        mb("region vals+vm", m.vals.capacity() * 24 + m.vm.capacity() * 16);
        mb("region sp", m.sp.capacity() * 4);
        mb("region vt", m.vt.bytes());
        mb("region fw", m.fw.capacity() * 4);
        mb("region ft", m.ft.bytes());
        mb("region ev", m.ev.bytes());
        mb("region tyt", m.tyt.bytes());
        mb("region pos+neg+spf", m.pos.bytes() + m.neg.bytes() + m.spf.bytes() + m.guard_ok.bytes());
        mb("region org+red", m.org.capacity() * 8 + m.red.capacity() * 4);
        mb("region frc+lc+cval", m.frc.capacity() * 24 + m.lc.capacity() * 16 + m.cval.capacity() * 4);
        mb("region far", m.fc.capacity() * 4 + m.far_tab.bytes());
        if std::env::var_os("NM_RNGHIST").is_some() {
            let mut h = [0u64; 6];
            let mut nz16 = 0u64;
            let mut nz8 = 0u64;
            for (i, x) in m.nd.iter().enumerate() {
                let k = match x.rng { 0 => 0, 1..=8 => 1, 9..=16 => 2, 17..=32 => 3, 33..=63 => 4, _ => 5 };
                h[k] += 1;
                let mk = m.nmask.g(i);
                if mk >> 16 != 0 { nz16 += 1; }
                if mk >> 8 != 0 { nz8 += 1; }
            }
            eprintln!("NMMEM rng hist 0/1-8/9-16/17-32/33-63/64+: {:?} mask>16bit: {} mask>8bit: {}", h, nz16, nz8);
            eprintln!("NMMEM wide masks {}", m.nmask.wide.len());
            eprintln!("NMMEM linst_memo n={} lsinst_memo n={} inst_tab n={} insts={}", m.linst_memo.n, m.lsinst_memo.n, m.inst_tab.n, m.insts.len());
        }
        if let Ok(st) = std::fs::read_to_string("/proc/self/status") {
            for l in st.lines().filter(|l| l.starts_with("VmRSS") || l.starts_with("VmHWM") || l.starts_with("RssAnon") || l.starts_with("RssFile")) {
                eprintln!("NMMEM {}", l);
            }
        }
        e("I_decl_total", s.i_decl);
        e("I_frontdoor", s.i_fd);
        e("I_nm", s.i_nm);
        e("I_old", s.i_old);
        e("I_thread", instr_now());
    }
}

/// The whole run, or `None`: the old pipeline must decide.
pub fn run<I: CheckerIo>(io: &mut I, a: &Args, file: &Vec<u32>) -> Option<u8> {
    let stats = std::env::var_os("NM_FE_STATS").is_some();
    // default: this path rejects by itself (message and fold position); `NM_FE_FB=1`: any failure
    // is handed to the stock pipeline instead.  A bail always is.
    let nofb = std::env::var_os("NM_FE_FB").is_none();
    let verified = a.verified;
    let mut fe = match setup(io, a) {
        Some(f) => f,
        None => return None,
    };
    let path: String = file.iter().filter_map(|&c| char::from_u32(c)).collect();
    let r = feed(&mut fe, &path);
    unsafe {
        FE_ON = false;
    }
    if stats {
        fe.report();
    }
    if let Some(o) = decl_out() {
        use std::io::Write;
        let _ = o.lock().unwrap().flush();
    }
    match r {
        Ok(()) => {
            io.note(&Note::Accepted(fe.n_decl, verified));
            // the heap is never freed (as the old path keeps it)
            std::mem::forget(fe);
            Some(0)
        }
        Err(f) => {
            if stats {
                match &f {
                    Fail::Bail(s) => eprintln!("NMFE bail: {}", s),
                    Fail::Parse(_, l) => eprintln!("NMFE parse failure at line {}", l),
                    Fail::Check(_, k, _, p) => eprintln!("NMFE check failure at {} position {}", k, p),
                }
            }
            let code = if nofb {
                match f {
                    Fail::Bail(_) => None,
                    Fail::Parse(e, line) => {
                        let c = exit_code(&e);
                        io.note(&Note::Parse(e, line, crate::kernel::expr::str_copy(file), verified));
                        Some(c)
                    }
                    Fail::Check(e, label, w, pos) => {
                        let c = exit_code(&e);
                        let cv = || IConstantVal { name: NIdx::of_word(w), level_params: Vec::new(), ty: EIdx::of_word(0) };
                        let mut ds: Vec<IDeclaration> = Vec::new();
                        for _ in 0..pos {
                            ds.push(IDeclaration::AxiomDecl(cv()));
                        }
                        ds.push(match label {
                            "theorem" => IDeclaration::ThmDecl(cv(), EIdx::of_word(0)),
                            "def" => IDeclaration::DefnDecl(cv(), EIdx::of_word(0), ReducibilityHint::Opaque),
                            "opaque" => IDeclaration::OpaqueDecl(cv(), EIdx::of_word(0)),
                            "inductive" => IDeclaration::IndDecl(vec![IConstantInfo::AxiomInfo(cv())], 0),
                            "quot" => IDeclaration::QuotDecl(crate::kernel::env::QuotKind::Type, cv()),
                            _ => IDeclaration::AxiomDecl(cv()),
                        });
                        let (pers, ar) = if fe.frozen { (&fe.tier, &fe.wk.store) } else { (&fe.empty, &fe.drv.store) };
                        io.verdict_failure(pers, ar, &ds, &e, pos, verified);
                        Some(c)
                    }
                }
            } else {
                None
            };
            if code.is_none() {
                stock_mode();
            }
            std::mem::forget(fe);
            code
        }
    }
}

/// A fresh module state, switched off: the pipeline that runs next is stock con-ron.
pub fn stock_mode() {
    unsafe {
        FE_ON = false;
        super::NM = std::ptr::null_mut();
        super::hook::DECL_KIND = 0;
    }
    nm().on = false;
}

fn envu(k: &str, d: u32) -> u32 {
    std::env::var(k).ok().and_then(|v| v.parse::<u32>().ok()).unwrap_or(d)
}

fn setup<I: CheckerIo>(io: &mut I, a: &Args) -> Option<Box<Fe>> {
    let m = nm();
    if !m.on {
        return None;
    }
    let mode = if a.verified { CheckMode::Verified } else { CheckMode::Trusted };
    let mut drv = AState::empty();
    let empty = PersTier::empty();
    if crate::arena::pins::intern_reserved_pins(&empty, &mut drv).is_err() {
        return None;
    }
    let prelude = match crate::frontend::prelude::builtin_prelude_e(&empty, &mut drv) {
        Ok(p) => p,
        Err(_) => return None,
    };
    let pins = match embedded_pins(&*io) {
        Some(p) => p,
        None => return None,
    };
    let ipins = match checker::intern_all_pins(&empty, &mut drv, &pins, &a.max_nat_size) {
        Ok(p) => p,
        Err(_) => return None,
    };
    let sd = match export_c::state_d_init(&empty, &mut drv.store) {
        Ok(s) => s,
        Err(_) => return None,
    };
    let mut special: HashSet<u32> = HashSet::new();
    for n in drv.pins.names.iter().chain(drv.pins.reserved.iter()) {
        special.insert(n.word);
    }
    let mut pkeys = Vec::new();
    let mut pnames = Vec::new();
    let mut p15 = HashSet::new();
    for d in prelude.decls.iter() {
        let ns: Vec<u32> = i_declaration_names(d).iter().map(|n| n.word).collect();
        if ns.is_empty() {
            return None;
        }
        pkeys.push(ns[0]);
        for &w in ns.iter() {
            p15.insert(w);
            special.insert(w);
        }
        pnames.push(ns);
    }
    let mut eager: HashSet<u32> = HashSet::new();
    for r in drv.store.pers.consts.rows.iter() {
        eager.insert(r.0.n.word);
    }
    for r in drv.store.pers.projs.rows.iter() {
        eager.insert(r.0.n.word);
    }
    let wk = checker::worker_state(&drv.pins);
    let rt: usize = std::env::var("NM_FE_RT").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(1 << 21);
    m.fe_mode = true;
    m.rt_next = m.nd.len() as u32;
    m.rt_end = rt as u32;
    m.nd.resize(rt, Node { a: 0, b: 0, c: 0, tag: 0, flags: 0, rng: 0 });
    m.nmask.resize(rt, 0);
    m.nps.resize(rt, 0);
    let np = pkeys.len();
    let mut fe = Box::new(Fe {
        m: m as *mut Nm,
        mode,
        empty,
        drv,
        wk,
        tier: PersTier::empty(),
        ix: Some(stream_index_empty()),
        frozen: false,
        lits_dirty: true,
        view: ifenv_layer(0, 0, false, false),
        ipins,
        sd,
        lvl: vec![0],
        ncid: vec![0],
        ll1: vec![0],
        n_ie: 0,
        base: rt as u32,
        xi: Vec::new(),
        dup: if std::env::var_os("NM_FE_DUPSTAT").is_some() { Some(Box::new(DupStat { map: HashMap::new(), xe: Vec::new(), by_tag: [[0; 3]; 16] })) } else { None },
        line_no: 0,
        special,
        eager,
        conv: HashMap::new(),
        lconv: HashMap::new(),
        pend: Vec::new(),
        psets: vec![Vec::new()],
        pset_map: HashMap::new(),
        pun_cache: vec![(0, 0, 0); 4096],
        lv_ps: vec![0],
        ll_ps: vec![0],
        lit_ok: [false; 3],
        bad: HashSet::new(),
        pkeys,
        pnames,
        p15,
        pick: vec![false; np],
        n_picked: 0,
        n_decl: 0,
        d_ind: envu("NM_FE_DIND", 0),
        d_other: envu("NM_FE_DOTHER", u32::MAX),
        d_miss: envu("NM_FE_DMISS", 2),
        parse_only: std::env::var_os("NM_FE_PARSEONLY").is_some(),
        st: Stat::default(),
    });
    fe.pset_map.insert(Vec::new(), 0);
    unsafe {
        FE_ON = true;
        FE_WANT.clear();
    }
    // the pins' constant ids (and the first frozen view)
    if fe.freeze().is_err() {
        unsafe {
            FE_ON = false;
            super::NM = std::ptr::null_mut();
        }
        return None;
    }
    Some(fe)
}

fn feed(fe: &mut Fe, path: &str) -> F<()> {
    let mut f = match std::fs::File::open(path) {
        Ok(f) => f,
        Err(_) => return bail("cannot open the file"),
    };
    const CH: usize = 8 << 20;
    let mut buf: Vec<u8> = Vec::with_capacity(CH * 2);
    let mut have = 0usize;
    loop {
        if buf.len() < have + CH {
            buf.resize(have + CH, 0);
        }
        let n = match f.read(&mut buf[have..have + CH]) {
            Ok(n) => n,
            Err(_) => return bail("read error"),
        };
        if n == 0 {
            break;
        }
        fe.st.bytes += n as u64;
        have += n;
        // the complete lines
        let mut end = have;
        while end > 0 && buf[end - 1] != b'\n' {
            end -= 1;
        }
        if end == 0 {
            continue;
        }
        fe.lines(&buf[..end])?;
        buf.copy_within(end..have, 0);
        have -= end;
    }
    if have != 0 {
        return bail("a last line without a newline");
    }
    if fe.line_no == 0 {
        return bail("empty input");
    }
    fe.st.lines = fe.line_no;
    Ok(())
}
