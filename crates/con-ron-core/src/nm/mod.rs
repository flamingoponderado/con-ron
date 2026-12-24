//! nm: UNVERIFIED prototype of an environment-machine kernel core.
//! Data layer: tables, levels, nodes (immutable term store), constants,
//! frames (trimmed hash-consed environments), values, eval.
#![allow(dead_code, unused_variables, unused_mut, static_mut_refs)]

use std::collections::HashMap;

use crate::arena::env::{ifenv_find, ifenv_find_table, IConstantInfo, IConstantVal, IFEnv, IRecRuleFire};
use crate::arena::handle::*;
use crate::arena::monad::AState;
use crate::arena::store::{ENodeView, LNodeView, PersTier};
use crate::kernel::core_types::{code_points, CheckError};
use crate::kernel::env::ReducibilityHint;
use crate::kernel::expr::Literal;
use crate::kernel::level as klevel;
use crate::kernel::name as kname;
use crate::ron::nat::{self, Nat};

/// Event counters are compiled in only when the build sets `NM_BUILD_STATS` (the measured
/// binary carries none).
pub const STATS: bool = option_env!("NM_BUILD_STATS").is_some();
/// Round 8 build variants (task 3).  `NM_BUILD_FRORD`: frame entries by INCREASING de Bruijn
/// index, built with lowest-set-bit walks (no count-leading-zeros, no rank query per copied
/// entry).  `NM_BUILD_POPK`: the rank query is a clear-lowest-bit loop instead of a population
/// count.
pub static mut PCS: [u64; 40] = [0; 40];
/// `NM_BUILD_NOCLZ`: count-leading-zeros in plain arithmetic (binary search), as a compiler
/// without the instruction would have it.
pub const NOCLZ: bool = option_env!("NM_BUILD_NOCLZ").is_some();
#[inline(always)]
pub fn hibit(x: u64) -> u32 {
    // index of the highest set bit; x != 0
    if NOCLZ {
        let mut x = x;
        let mut r = 0u32;
        if x >> 32 != 0 {
            x >>= 32;
            r += 32;
        }
        if x >> 16 != 0 {
            x >>= 16;
            r += 16;
        }
        if x >> 8 != 0 {
            x >>= 8;
            r += 8;
        }
        if x >> 4 != 0 {
            x >>= 4;
            r += 4;
        }
        if x >> 2 != 0 {
            x >>= 2;
            r += 2;
        }
        if x >> 1 != 0 {
            r += 1;
        }
        r
    } else {
        63 - x.leading_zeros()
    }
}
pub const FRORD: bool = option_env!("NM_BUILD_FRORD").is_some();
pub const POPK: bool = option_env!("NM_BUILD_POPK").is_some();
#[inline(always)]
pub fn popc(x: u64) -> u32 {
    if POPK {
        let mut x = x;
        let mut n = 0u32;
        while x != 0 {
            x &= x - 1;
            n += 1;
        }
        n
    } else {
        x.count_ones()
    }
}
/// Debug build (`NM_BUILD_CTX`): a stack of (what, value, value) contexts, printed when `NM_MAXVALS` trips.
pub const CTX: bool = option_env!("NM_BUILD_CTX").is_some();
pub static mut CTXS: Vec<(&'static str, u32, u32)> = Vec::new();
macro_rules! ctx {
    ($w:expr, $a:expr, $b:expr) => {
        if $crate::nm::CTX {
            #[allow(static_mut_refs)]
            unsafe {
                $crate::nm::CTXS.push(($w, $a, $b))
            };
        }
    };
}
macro_rules! ctx_pop {
    () => {
        if $crate::nm::CTX {
            #[allow(static_mut_refs)]
            unsafe {
                $crate::nm::CTXS.pop()
            };
        }
    };
}
pub(crate) use ctx;
pub(crate) use ctx_pop;
#[macro_export]
/// Stats builds: logical recursion depth of a function family and the native stack extent.
pub struct DG(pub *mut Nm, pub usize);
impl Drop for DG {
    #[inline(always)]
    fn drop(&mut self) {
        if STATS {
            unsafe {
                (*self.0).dp[self.1] -= 1;
                (*self.0).dp[7] -= 1;
            }
        }
    }
}
macro_rules! dep {
    ($s:expr, $k:expr) => {
        let _dg = if $crate::nm::STATS {
            let p = $s as *mut $crate::nm::Nm;
            let mark = 0u8;
            let a = &mark as *const u8 as usize;
            unsafe {
                let m = &mut *p;
                m.dp[$k] += 1;
                m.dp[7] += 1;
                if m.dp[$k] > m.dpm[$k] {
                    m.dpm[$k] = m.dp[$k];
                }
                if m.dp[7] > m.dpm[7] {
                    m.dpm[7] = m.dp[7];
                }
                if m.sp_top == 0 || m.dp[7] == 1 {
                    m.sp_top = a;
                }
                if m.sp_top > a && m.sp_top - a > m.sp_max {
                    m.sp_max = m.sp_top - a;
                }
            }
            Some($crate::nm::DG(p, $k))
        } else {
            None
        };
    };
}
pub(crate) use dep;
macro_rules! cnt {
    ($s:expr, $f:ident) => {
        if $crate::nm::STATS {
            $s.c.$f = $s.c.$f.wrapping_add(1);
        }
    };
    ($s:expr, $f:ident [ $i:expr ]) => {
        if $crate::nm::STATS {
            let i = $i;
            $s.c.$f[i] = $s.c.$f[i].wrapping_add(1);
        }
    };
}

pub fn internal(s: &str) -> CheckError {
    CheckError::Internal(s.chars().map(|c| c as u32).collect())
}

pub mod red;
pub mod tc;
pub mod cp;
pub mod hook;
pub mod syn;
pub mod fe;

pub type R<T> = Result<T, CheckError>;

// ---------------------------------------------------------------- hashing
#[inline(always)]
pub fn h3(a: u64, b: u64, c: u64) -> u64 {
    let mut h = a.wrapping_mul(0x9E3779B97F4A7C15);
    h = (h ^ (h >> 32)).wrapping_add(b).wrapping_mul(0xC2B2AE3D27D4EB4F);
    h = (h ^ (h >> 29)).wrapping_add(c).wrapping_mul(0x165667B19E3779F9);
    h ^ (h >> 32)
}

/// Open-addressing table u64 -> u32 (0 = absent; keys are never 0).
pub struct Tab64 {
    pub s: Vec<(u64, u32)>,
    pub bits: u32,
    pub n: usize,
    pub init_bits: u32,
}
impl Tab64 {
    pub fn new(bits: u32) -> Tab64 {
        Tab64 { s: vec![(0, 0); 1usize << bits], bits, n: 0, init_bits: bits }
    }
    #[inline(always)]
    fn idx(&self, k: u64) -> usize {
        (k.wrapping_mul(0x9E3779B97F4A7C15) >> (64 - self.bits)) as usize
    }
    #[inline(always)]
    pub fn get(&self, k: u64) -> u32 {
        let m = self.s.len() - 1;
        let mut i = self.idx(k);
        loop {
            let (kk, v) = unsafe { *self.s.get_unchecked(i) };
            if kk == k {
                return v;
            }
            if kk == 0 {
                return 0;
            }
            i = (i + 1) & m;
        }
    }
    #[inline(always)]
    pub fn put(&mut self, k: u64, v: u32) {
        if self.n.wrapping_add(1).wrapping_mul(2) > self.s.len() {
            self.grow();
        }
        let m = self.s.len() - 1;
        let mut i = self.idx(k);
        loop {
            let e = unsafe { self.s.get_unchecked_mut(i) };
            if e.0 == k {
                e.1 = v;
                return;
            }
            if e.0 == 0 {
                *e = (k, v);
                self.n = self.n.wrapping_add(1);
                return;
            }
            i = (i + 1) & m;
        }
    }
    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let old = std::mem::replace(&mut self.s, vec![(0, 0); 2usize << self.bits]);
        self.bits += 1;
        let m = self.s.len() - 1;
        for (k, v) in old {
            if k != 0 {
                let mut i = self.idx(k);
                while self.s[i].0 != 0 {
                    i = (i + 1) & m;
                }
                self.s[i] = (k, v);
            }
        }
    }
    pub fn clear(&mut self) {
        if self.n == 0 {
            return;
        }
        if self.bits > 24 {
            self.bits = self.init_bits;
            self.s = vec![(0, 0); 1usize << self.bits];
        } else {
            for x in self.s.iter_mut() {
                *x = (0, 0);
            }
        }
        self.n = 0;
    }
    pub fn bytes(&self) -> usize {
        self.s.len() * 16
    }
    /// `clear`, giving the memory back when the table grew past `2^max_bits` slots.
    pub fn clear_shrink(&mut self, max_bits: u32) {
        if self.bits > max_bits {
            self.bits = self.init_bits;
            self.s = vec![(0, 0); 1usize << self.bits];
            self.n = 0;
        } else {
            self.clear();
        }
    }
}

/// Loose-bound-variable masks of the nodes (round 6): one 32-bit word per node.  A mask below
/// 2^31 is stored as itself; any other is stored as 2^31 + its index in `wide`.
pub struct MaskTab {
    pub m: Vec<u32>,
    pub wide: Vec<u64>,
}
impl MaskTab {
    pub fn new() -> MaskTab {
        MaskTab { m: vec![0], wide: Vec::new() }
    }
    #[inline(always)]
    pub fn g(&self, i: usize) -> u64 {
        debug_assert!(i < self.m.len());
        // every node id handed to the engine is below the node count; an index stored in `m`
        // was made by `enc`
        let x = unsafe { *self.m.get_unchecked(i) };
        if x < 0x8000_0000 {
            x as u64
        } else {
            unsafe { *self.wide.get_unchecked((x & 0x7FFF_FFFF) as usize) }
        }
    }
    #[inline(always)]
    fn enc(&mut self, mask: u64) -> u32 {
        if mask < 0x8000_0000 {
            mask as u32
        } else {
            let k = self.wide.len();
            if k >= 0x7FFF_FFFF {
                eprintln!("con-ron: rejected: nm capacity exceeded (wide masks)");
                std::process::exit(1)
            }
            self.wide.push(mask);
            0x8000_0000 | k as u32
        }
    }
    #[inline(always)]
    pub fn push(&mut self, mask: u64) {
        let e = self.enc(mask);
        self.m.push(e);
    }
    /// `push` for a node whose children are `a` and `b`: a wide mask equal to a child's shares its entry.
    #[inline(always)]
    pub fn push_from(&mut self, mask: u64, a: usize, b: usize) {
        if mask < 0x8000_0000 {
            self.m.push(mask as u32);
            return;
        }
        for &c in &[a, b] {
            // (a caller may pass a field that is no node; any entry with an equal mask will do)
            let x = self.m.get(c).copied().unwrap_or(0);
            if x >= 0x8000_0000 && self.wide[(x & 0x7FFF_FFFF) as usize] == mask {
                self.m.push(x);
                return;
            }
        }
        self.push(mask);
    }
    pub fn set(&mut self, i: usize, mask: u64) {
        let e = self.enc(mask);
        self.m[i] = e;
    }
    pub fn resize(&mut self, n: usize, _z: u64) {
        self.m.resize(n, 0);
    }
    pub fn len(&self) -> usize {
        self.m.len()
    }
    pub fn bytes(&self) -> usize {
        self.m.capacity() * 4 + self.wide.capacity() * 8
    }
}

/// Intern table: slot = (hash32 << 32) | id ; id != 0.  Growth re-places by the stored hash.
pub struct ITab {
    pub s: Vec<u64>,
    pub bits: u32,
    pub n: usize,
    pub init_bits: u32,
}
impl ITab {
    pub fn new(bits: u32) -> ITab {
        ITab { s: vec![0; 1usize << bits], bits, n: 0, init_bits: bits }
    }
    #[inline(always)]
    pub fn reserve1(&mut self) {
        if self.n.wrapping_add(1).wrapping_mul(2) > self.s.len() {
            self.grow();
        }
    }
    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let old = std::mem::replace(&mut self.s, vec![0; 2usize << self.bits]);
        self.bits += 1;
        let m = self.s.len() - 1;
        for x in old {
            if x != 0 {
                let mut i = ((x >> 32) as u32 >> (32 - self.bits)) as usize;
                while self.s[i] != 0 {
                    i = (i + 1) & m;
                }
                self.s[i] = x;
            }
        }
    }
    pub fn clear(&mut self) {
        if self.n == 0 {
            return;
        }
        if self.bits > 25 {
            self.bits = self.init_bits;
            self.s = vec![0; 1usize << self.bits];
        } else {
            for x in self.s.iter_mut() {
                *x = 0;
            }
        }
        self.n = 0;
    }
    pub fn bytes(&self) -> usize {
        self.s.len() * 8
    }
}

// ---------------------------------------------------------------- levels
pub const L_ZERO: u8 = 0;
pub const L_SUCC: u8 = 1;
pub const L_MAX: u8 = 2;
pub const L_IMAX: u8 = 3;
pub const L_PARAM: u8 = 4;
pub const LF_PARAM: u8 = 1;
pub const LF_ZERO: u8 = 2;

#[derive(Clone, Copy)]
pub struct Lv {
    pub tag: u8,
    pub flags: u8,
    pub a: u32,
    pub b: u32,
}

// ---------------------------------------------------------------- nodes
pub const N_BVAR: u8 = 1;
pub const N_SORT: u8 = 2;
pub const N_CONST: u8 = 3;
pub const N_APP: u8 = 4;
pub const N_LAM: u8 = 5;
pub const N_PI: u8 = 6;
pub const N_LET: u8 = 7;
pub const N_NAT: u8 = 8;
pub const N_BIG: u8 = 9;
pub const N_STR: u8 = 10;
pub const N_BYTES: u8 = 11;
pub const N_PROJ: u8 = 12;
pub const NF_LP: u8 = 1;
/// front end: every constant (and literal support constant) below this node is declared
pub const NF_OK: u8 = 2;

/// 16 bytes.  BVar: a=index.  Sort: a=level.  Const: a=cid, b=level list.  App: a=f, b=arg.
/// Lam/Pi: a=domain, b=body.  Let: a=type, b=value, c=body.  Proj: a=struct cid, b=subject, c=field.
/// Nat: a=value (<2^32).  Big: a=bignum index.  Str/Bytes: a=blob index.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct Node {
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub tag: u8,
    pub flags: u8,
    pub rng: u16,
}

pub const OVF: u64 = 1u64 << 63;
pub const LOW63: u64 = !OVF;

// ---------------------------------------------------------------- values
pub const V_DUMMY: u8 = 0;
pub const V_SORT: u8 = 1; // a=level
pub const V_NAT: u8 = 2; // a=value
pub const V_BIG: u8 = 3; // a=bignum
pub const V_STR: u8 = 4; // a=blob
pub const V_BYTES: u8 = 5; // a=blob
pub const V_CONST: u8 = 6; // a=cid, b=level list
pub const V_VAR: u8 = 7; // a=level, b=type value
pub const V_LAM: u8 = 8; // a=node, b=frame
pub const V_PI: u8 = 9; // a=node, b=frame
/// Origin write sites (NM_ORGW): the site of the `eval` call that meets a strict application
/// node; nested strict applications inherit the site of the evaluation they are part of
/// (PROOF-ARCH 20.1 `orgsOf`).  The first five are the sites proved at cp-nm e166165.
pub const O_BETA: u16 = 1; // the body of a lambda closure at beta (apply_all)
pub const O_FORCE: u16 = 2; // head and arguments of a forced thunk over an application
pub const O_ZETA: u16 = 4; // value and body of a forced `let`
pub const O_DELTA: u16 = 8; // a constant's value under the root frame
pub const O_COD: u16 = 16; // the codomain of a Pi in the full walk of inference
pub const O_IOTA: u16 = 32; // a recursor rule's right-hand side
pub const O_DOM: u16 = 64; // binder domains (Pi / lambda closures, the telescope walk)
pub const O_IARG: u16 = 128; // argument nodes evaluated by the node walk of inference (infer_app)
pub const O_OTHER: u16 = 256; // the rest: inferPi / inferLet / check_lam, conversion's rules, the cheap grade, a record's top
pub const O_PROVED: u16 = 31;
pub const O_ALL: u16 = 511;
/// The pending origin of a spine walk (PROOF-ARCH 19.1 `Pend`): `s` = the lambda type value it
/// belongs to (0 = none), `w0` = the root lambda type, `lsp[off..off+len]` = sigma, newest first.
#[derive(Clone, Copy, Default)]
pub struct Og {
    pub s: u32,
    pub w0: u32,
    pub off: u32,
    pub len: u32,
}
pub const PV_GUARD_EVAL: usize = 0; // projection guard evaluated (memo miss), structure may be a Prop
pub const PV_GUARD_USE: usize = 1; // projections typed out of a structure that may be a Prop (hits included)
pub const PV_GUARD_ALL: usize = 2; // projections typed
pub const PV_LT_BOTH: usize = 3; // comparison of two lambda types (not expressible in the proved rules)
pub const PV_LT_CONV: usize = 4; // lambda type against a type from inside conversion (no subject)
pub const PV_CHK_LAM: usize = 5; // lambda-against-Pi checks
pub const PV_CHK_DEEP: usize = 6; // ... whose variable is above the lambda's canonical level
pub const PV_LT_APP: usize = 7; // a lambda type applied (body typed with the argument bound)
pub const PV_LT_INFER: usize = 8; // the type of a lambda type was asked for
pub const PV_PROOF_LT: usize = 9; // is_proof answered false because a type is a lambda type
pub const PV_RESCUE_LT: usize = 10; // a rescue met a major whose type is a lambda type
pub const PV_BLET: usize = 11; // beta-redexes typed like a let
pub const PV_ISPROOF_FULL: usize = 12; // is_proof by full rows
pub const PV_GUARD_EVAL0: usize = 13; // projection guard evaluated (memo miss), any structure
pub const PV_CONVU: usize = 14; // untyped comparisons that met a lambda (convUM)
pub const PV_EXT: usize = 15; // typed lambda rule (extRule)
pub const PV_SPINE: usize = 16; // spine walks (appRule past the head check)
pub const PV_SPINE_STEP: usize = 17; // ... telescope steps
pub const PV_X_UNIT: usize = 18; // successes of rules outside the proved machine
pub const PV_X_RECETA: usize = 19;
pub const PV_X_PSETA: usize = 20;
pub const PV_X_PROBE: usize = 21;
pub const PV_X_ABBREV: usize = 22;
pub const PV_X_SAME: usize = 23;
pub const PV_X_UF: usize = 24;
pub const PV_X_TY: usize = 25;
pub const PV_X_IOVAL: usize = 26;
pub const PV_X_IONODE: usize = 27;
pub const PV_X_EAGER: usize = 28;
pub const PV_X_ST: usize = 29;
pub const PV_IO_ERR: usize = 31; // round 8: the cheap grade as proved met a lambda (31) / a thunk head that is no redex (32)
pub const PV_PROOF_TRUE: usize = 30; // is_proof: the cheap filter said "proof"
pub const V_LAMTY: u8 = 10; // a=lam node, b=frame : the type of that lambda
pub const V_APP: u8 = 11; // N-ary neutral: a=offset of the arguments in `sp`, b=last argument ; head, nargs
pub const V_PROJ: u8 = 12; // a=struct cid, b=subject ; head=field index
pub const V_THUNK: u8 = 13; // a=node (App/Let), b=frame : unevaluated

pub const VF_CLASS: u8 = 3; // 0 unknown, 1 proof, 2 not a proof
pub const VF_FULL: u8 = 4; // full-grade inference done
pub const VF_PRF: u8 = 16; // is_proof by full rows computed
pub const VF_PRFT: u8 = 32; // ... and it is a proof
pub const VF_NEVER: u8 = 8; // class 2 in the strict sense: never a proof at any level assignment

/// 24 bytes.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct Val {
    pub a: u32,
    pub b: u32,
    pub head: u32,
    pub vd: u32, // 1 + max variable level inside, 0 = closed
    pub unf: u32, // V_CONST: evaluated definition body (0 = not yet)
    pub tag: u8,
    pub flags: u8,
    pub nargs: u16,
}
/// 16 bytes.  wcc: cheap whnf-core result (for Pi-like values: cached domain).
#[derive(Clone, Copy, Default)]
#[repr(C)]
pub struct VMemo {
    pub wcc: u32,
    pub w: u32,
    pub ty: u32,
    pub uf: u32,
}

// frame header words
pub const FH: usize = 6; // inst, vd, mask lo, mask hi, ntail, n

// ---------------------------------------------------------------- constants
pub const K_NONE: u8 = 0;
pub const K_AX: u8 = 1;
pub const K_DEFN: u8 = 2;
pub const K_THM: u8 = 3;
pub const K_IND: u8 = 4;
pub const K_CTOR: u8 = 5;
pub const K_REC: u8 = 6;

#[derive(Clone, Copy)]
pub struct Rule {
    pub ctor: u32,
    pub nfields: u32,
    pub body: u32, // rhs under rP+nfields lambdas (0: malformed)
    pub fire: u8,  // 0 plain, 1 nested, 2 levels
    pub lvls: u32, // level list (nested / levels)
    pub pin_off: u32,
    pub pin_len: u32,
}

pub struct Tbl {
    pub ctor: u32,
    pub np: u32,
    pub nf: u32,
    pub lps: u32,
    pub bodies: Vec<u32>,
}

pub struct CInfo {
    pub name: u32,
    pub kind: u8,
    pub ty: u32,
    pub val: u32,
    pub lps: u32,
    pub nlps: u32,
    pub rank: u64,    // opaque 0, regular h -> h+1, abbrev MAX
    pub regular: bool,
    pub eta: bool,
    pub never_zero: bool,
    pub nparams: u32,
    pub nidx: u32,
    pub ctors: Vec<u32>,
    pub cnp: u32,
    pub cnf: u32,
    pub induct: u32,
    pub mi: u32,
    pub rp: u32,
    pub isk: bool,
    pub rules: Vec<Rule>,
    pub tbl: Option<Box<Tbl>>,
    pub pi_arity: u32,
    pub res_sort: u32, // level of the sort the stored type's Pi telescope ends in; NONE32 if none
    pub pd_state: u8,  // prop datum: 0 not computed, 1 none, 2 some(pd_level)
    pub pd_level: u32,
    /// front end: declared by a record the old code checked (loaded lazily from its environment)
    pub old: bool,
    /// front end: given to the old code's environment
    pub conv: bool,
}
pub const NONE32: u32 = u32::MAX;

#[derive(Default, Clone)]
pub struct Pins {
    pub nat: u32,
    pub nat_zero: u32,
    pub nat_succ: u32,
    pub ops: [u32; 14],
    pub bool_true: u32,
    pub bool_false: u32,
    pub string: u32,
    pub string_of_byte_array: u32,
    pub string_of_list: u32,
    pub byte_array: u32,
    pub byte_array_mk: u32,
    pub array: u32,
    pub array_mk: u32,
    pub uint8: u32,
    pub uint8_of_nat: u32,
    pub list: u32,
    pub list_nil: u32,
    pub list_cons: u32,
    pub char_: u32,
    pub char_of_nat: u32,
    pub byte_array_size: u32,
    pub byte_array_get: u32,
    pub eager_reduce: u32,
    pub sorry_ax: u32,
}

#[derive(Default)]
pub struct Cnt {
    pub decls: u64,
    pub flushes: u64,
    pub nodes: u64,
    pub eval_calls: u64,
    pub eval_hit: u64,
    pub eval_miss: u64,
    pub ty_hit: u64,
    pub ty_miss: u64,
    pub tyv_hit: u64,
    pub tyv_miss: u64,
    pub fr_calls: u64,
    pub fr_same: u64,
    pub fr_new: u64,
    pub fr_found: u64,
    pub vals_new: u64,
    pub vals_found: u64,
    pub beta: u64,
    pub beta_skip: u64,
    pub zeta: u64,
    pub delta: u64,
    pub iota: u64,
    pub iota_k: u64,
    pub iota_eta: u64,
    pub iota_cert: u64,
    pub proj: u64,
    pub natop: u64,
    pub probe_out: u64,
    pub whnf_calls: u64,
    pub whnf_hit: u64,
    pub wcc_calls: u64,
    pub wcc_hit: u64,
    pub conv_calls: u64,
    pub conv_id: u64,
    pub conv_uf: u64,
    pub conv_neg: u64,
    pub conv_quick: u64,
    pub conv_ctor: u64,
    pub conv_pi_fast: u64,
    pub conv_pi_slow: u64,
    pub conv_pi_true: u64,
    pub conv_lazy_steps: u64,
    pub conv_spine: u64,
    pub conv_spine_ok: u64,
    pub conv_stuck: u64,
    pub conv_eta: u64,
    pub conv_seta: u64,
    pub conv_unit: u64,
    pub conv_true: u64,
    pub conv_false: u64,
    pub lam_ty_checks: u64,
    pub binders: u64,
    pub unions: u64,
    pub is_proof_slow: u64,
    pub lv_eq_slow: u64,
    pub peak_vals: u64,
    pub peak_fw: u64,
    pub peak_ev: u64,
    pub peak_ty: u64,
    pub sum_vals: u64,
    pub sum_fw: u64,
    pub xchk: u64,
    pub new_tag: [u64; 16],
    pub found_tag: [u64; 16],
    pub frc_hit: u64,
    pub fr_n: u64,
    pub tel_steps: u64,
    pub tel_mat: u64,
    pub delta_hit: u64,
    pub ev_hit: u64,
    pub ev_miss: u64,
    pub hist_n: [u64; 32],
    pub hist_i: [u64; 32],
    pub syn_try: u64,
    pub syn_ok: u64,
    pub syn_giveup: u64,
    pub i_conv: u64,
    pub n_conv_top: u64,
    pub i_isproof: u64,
    pub i_natbig: u64,
    pub n_natbig: u64,
    pub n_natopk: [u64; 16],
    pub i_natopk: [u64; 16],
    pub l_natopk: [u64; 16],
    pub fr_words: u64,
    pub fr_probe: u64,
    pub v_probe: u64,
    pub substs: u64,
    pub subst_nodes: u64,
    pub same_try: u64,
    pub same_ok: u64,
    pub same_pp: u64,
    pub same_nn: u64,
    pub same_ty: u64,
    pub soft: u64,
    pub pos_up_closed: u64,
    pub pos_up_open: u64,
    pub pos_noup: u64,
    pub conv_pos: u64,
    pub lam_typed: u64,
    pub lam_infer: u64,
    pub eta_typed: u64,
    pub eta_infer: u64,
    pub force: u64,
    pub xchk_bad: u64,
    pub pc_lookup: u64,
    pub pc_above: u64,
    pub pc_below: u64,
    pub pc_hist: [u64; 16],
    pub pc_copy: u64,
    pub pc_copy_all: u64,
    pub pc_skip: u64,
}

pub struct Nm {
    // switches
    pub on: bool,
    pub sw_lamty: u8,
    pub sw_iota: bool,
    pub sw_pifast: bool,
    pub sw_uf: u8,
    pub sw_pi1: bool,
    pub sw_strict: u8,
    pub sw_guardi: bool,
    pub sw_sameh: bool,
    pub sw_samelt: bool,
    pub sw_upstrict: bool,
    pub sw_spec: bool,
    pub zstrict: bool,
    /// sticky: a packed field overflowed; every later check is rejected
    pub poison: bool,
    pub org: Vec<u64>,
    pub red: Vec<u32>,
    pub whist: HashMap<(u8, u32), u64>,
    pub frc: Vec<(u32, u32, u64, u32, u32)>,
    pub sw_frc: bool,
    pub sw_natopen: u64,
    pub sw_abbrev: u64,
    pub sw_prev: bool,
    pub sw_rrev: bool,
    pub fuel: u64,
    pub probe_out: bool,
    pub sw_red: bool,
    pub sw_kty: bool,
    pub pos: Tab64,
    pub syn_budget: u32,
    pub syn_limit: u32,
    pub conv_depth: u32,
    pub pi_depth: u32,
    pub fc: Vec<u32>,
    pub far_tab: Tab64,
    pub sw_same: bool,
    pub sw_trace: u32,
    pub tdepth: usize,
    pub dbg_max: usize,
    pub spf: Tab64,
    pub sw_retain: bool,
    pub sw_trim: bool,
    pub sw_neg: bool,
    pub sw_stats: bool,
    pub sw_xchk: bool,
    pub sw_check: bool,
    pub flush_limit: usize,
    // con-ron context (valid during a call)
    pub pers: *const PersTier,
    pub st: *mut AState,
    pub fe: *const IFEnv,
    pub pins_ok: bool,
    pub p: Pins,
    // levels (persistent)
    pub lv: Vec<Lv>,
    pub lv_map: HashMap<(u8, u32, u32), u32>,
    pub lv_tree: Vec<Option<klevel::Level>>,
    pub lv_conv: HashMap<u32, u32>,
    pub ll: Vec<u32>,
    pub ll_idx: Vec<(u32, u32, bool)>,
    pub ll_map: HashMap<Vec<u32>, u32>,
    pub ls_conv: HashMap<u32, u32>,
    pub insts: Vec<(u32, u32)>,
    pub inst_map: HashMap<(u32, u32), u32>,
    pub inst_tab: Tab64,
    pub sw_cc: bool,
    pub sw_mbeta: bool,
    pub sw_lc: bool,
    /// leaf cache (region): (instance + 1, node) -> value of a sort node or a constant node with level arguments
    pub lc: Vec<(u64, u32)>,
    pub sw_tel: bool,
    pub sw_subst: u8,
    pub sw_ltx: u8,
    /// NM_PROVED: inference and checking as proved in Lean (PROOF-ARCH section 13)
    pub sw_proved: bool,
    /// NM_IOGRADE: the cheap ("io") inference grade exists (false: every inference is full)
    pub sw_io: u8,
    /// inside a cheap-grade inference
    pub cheap: bool,
    /// NM_PCLASS: 0 = `is_proof` by full rows only, 1 = the stored-data readers may answer "not a proof", 2 = both answers
    pub sw_pclass: u8,
    /// NM_BLET: a syntactic beta-redex is typed like a `let` (the body is typed with the argument bound only)
    pub sw_blet: bool,
    /// NM_CHKMEMO: verdict memo of the lambda-against-Pi check
    pub sw_chkmemo: bool,
    /// round 8: `check_lam` memo as proved (key = (closure, type as given), level from the closure and the type)
    pub sw_chkp: bool,
    pub io_strict: bool,
    /// round 8: an applied lambda's type by `subst` on the body's FULL type at the canonical variable (16.7 item 1 (i))
    pub sw_bsub: bool,
    /// round 8: closure congruence in its provable form (16.7 item 2)
    pub sw_samep: bool,
    pub cu_full: bool,
    pub cc_hit: bool,
    /// measurement: the provable closure congruence also at an evaluated application with a recorded origin (node, frame)
    pub sw_samepa: bool,
    pub dbg_bsub: u32,
    /// NM_PFULL: `is_proof` by full rows (0: round 6's cheap rows, for measurement)
    pub sw_pfull: bool,
    /// always-on counters of rare events (see `PV_*`)
    pub pv: [u64; 64],
    /// NM_PROVED: conversion as proved (`cp.rs`)
    pub sw_cp: bool,
    /// NM_XR: rules outside the proved machine (`cp::XR_*`)
    pub sw_xr: u32,
    pub sw_lvf: bool,
    pub lvf_bits: u32,
    /// NM_CHECK: [LAMTY in frame, in far cell, as spine head, as spine argument, as variable type, as projection subject, in union-find, raw spines]
    pub chk: [u64; 8],
    /// per constant: its value at the empty level list in the current region (0 = not made)
    pub cval: Vec<u32>,
    pub linst_memo: Tab64,
    pub lsinst_memo: Tab64,
    pub lveq_memo: HashMap<(u32, u32), bool>,
    // literals (persistent)
    pub nats: Vec<Nat>,
    /// hash of the limbs -> ids of the big literals with that hash (compared limb by limb)
    pub nat_map: HashMap<u64, Vec<u32>>,
    pub blobs: Vec<Vec<u32>>, // code points (Str) or bytes (Bytes), one u32 each
    pub blob_map: HashMap<(bool, Vec<u32>), u32>,
    // nodes (persistent)
    pub nd: Vec<Node>,
    pub nmask: MaskTab,
    pub amap: Vec<u32>,
    pub emap: Vec<Vec<u32>>,
    // constants (persistent)
    pub cinfo: Vec<CInfo>,
    pub cmap: HashMap<u32, u32>,
    pub pin_pool: Vec<u32>,
    pub nat_stored: bool,
    // flushable region
    pub vals: Vec<Val>,
    pub vm: Vec<VMemo>,
    /// argument pool of the application spines (region)
    pub sp: Vec<u32>,
    pub vt: ITab,
    pub fw: Vec<u32>,
    pub ft: ITab,
    pub ev: Tab64,
    pub tyt: Tab64,
    pub neg: Tab64,
    pub guard_ok: Tab64,
    /// region memo of `check_lam`: (lambda type, Pi) -> (level << 1) | verdict
    pub chkm: Tab64,
    pub sw_lsub: u8,
    /// NM_ORGW: the sites whose strict application values get an origin (bits O_*)
    pub sw_orgw: u16,
    pub sw_sip: bool,
    pub sw_pjio: bool,
    pub sip: Vec<(u32, u32)>,
    pub sw_samek: u32,
    pub sw_orgty: bool,
    pub sw_pair2: bool,
    pub pd: Vec<u32>,
    pub px: Tab64,
    pub sw_orgb: u64,
    pub lso: Tab64,
    pub tyo: Tab64,
    pub lsq: Vec<(u32, u32)>,
    pub lsr: Vec<(u32, u32, u32)>,
    pub lsp: Vec<(u32, u32)>,
    pub fbuf: Vec<u32>,
    pub eager: bool,
    pub c: Cnt,
    // own front end (NM_FE)
    pub fe_mode: bool,
    pub fe_ingest: bool,
    pub rt_next: u32,
    pub rt_end: u32,
    pub nps: Vec<u16>,
    /// round 8, option Z (`NM_HC`): nodes hash-consed on (tag, a, b, c); slot = node id, 0 = empty
    pub hc: bool,
    pub nhc: Vec<u32>,
    pub nhc_bits: u32,
    pub nhc_n: usize,
    pub nhc_slot: usize,
    pub nhc_probes: u64,
    pub dp: [u32; 8],
    pub dpm: [u32; 8],
    pub sp_top: usize,
    pub sp_max: usize,
}

pub static mut NM: *mut Nm = std::ptr::null_mut();

pub fn nm() -> &'static mut Nm {
    unsafe {
        if NM.is_null() {
            NM = Box::into_raw(Box::new(Nm::new()));
        }
        &mut *NM
    }
}

fn envb(name: &str, d: bool) -> bool {
    match std::env::var(name) {
        Ok(v) => v != "0",
        Err(_) => d,
    }
}

impl Nm {
    pub fn new() -> Nm {
        let flush_limit = std::env::var("NM_FLUSH").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(2_000_000);
        let mut m = Nm {
            on: envb("NM", true),
            sw_lamty: std::env::var("NM_LAMTY").ok().and_then(|v| v.parse::<u8>().ok()).unwrap_or(1),
            sw_iota: envb("NM_IOTA", true),
            sw_pifast: envb("NM_PIFAST", true),
            sw_uf: std::env::var("NM_UF").ok().and_then(|v| v.parse::<u8>().ok()).unwrap_or(1),
            sw_pi1: envb("NM_PI1", true),
            org: Vec::new(),
            red: Vec::new(),
            whist: HashMap::new(),
            frc: vec![(0, 0, 0, 0, 0); 1 << 16],
            sw_frc: envb("NM_FRC", true),
            sw_natopen: std::env::var("NM_NATOPEN").ok().and_then(|x| x.parse().ok()).unwrap_or(256),
            fuel: u64::MAX,
            sw_rrev: envb("NM_RREV", false),
            sw_prev: envb("NM_PREV", false),
            sw_abbrev: std::env::var("NM_ABBREV").ok().and_then(|x| x.parse().ok()).unwrap_or(256),
            probe_out: false,
            sw_red: envb("NM_RED", true),
            sw_strict: std::env::var("NM_STRICT").ok().and_then(|v| v.parse::<u8>().ok()).unwrap_or(1),
            sw_kty: envb("NM_KTY", true),
            sw_guardi: envb("NM_GUARDI", true),
            sw_sameh: envb("NM_SAMEH", true),
            sw_samelt: envb("NM_SAMELT", false),
            sw_upstrict: envb("NM_UPSTRICT", true),
            sw_spec: envb("NM_SPEC", false),
            zstrict: false,
            poison: false,
            pos: Tab64::new(12),
            syn_budget: 0,
            syn_limit: std::env::var("NM_SYN").ok().and_then(|v| v.parse::<u32>().ok()).unwrap_or(0),
            conv_depth: 0,
            pi_depth: 0,
            fc: Vec::new(),
            far_tab: Tab64::new(10),
            sw_same: envb("NM_SAMENODE", true),
            sw_trace: std::env::var("NM_TRACE").ok().and_then(|v| v.parse::<u32>().ok()).unwrap_or(0),
            tdepth: 0,
            dbg_max: std::env::var("NM_MAXVALS").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(usize::MAX),
            spf: Tab64::new(10),
            sw_retain: envb("NM_RETAIN", true),
            sw_trim: envb("NM_TRIM", true),
            sw_neg: envb("NM_NEG", true),
            sw_stats: envb("NM_STATS", false),
            sw_xchk: envb("NM_XCHK", false),
            sw_check: envb("NM_CHECK", false),
            flush_limit,
            pers: std::ptr::null(),
            st: std::ptr::null_mut(),
            fe: std::ptr::null(),
            pins_ok: false,
            p: Pins::default(),
            lv: Vec::new(),
            lv_map: HashMap::new(),
            lv_tree: Vec::new(),
            lv_conv: HashMap::new(),
            ll: Vec::new(),
            ll_idx: Vec::new(),
            ll_map: HashMap::new(),
            ls_conv: HashMap::new(),
            insts: vec![(0, 0)],
            inst_map: HashMap::new(),
            inst_tab: Tab64::new(12),
            sw_cc: envb("NM_CC", true),
            sw_mbeta: envb("NM_MBETA", true),
            sw_lc: envb("NM_LC", true),
            lc: vec![(0, 0); 1 << 16],
            sw_tel: envb("NM_TEL", true),
            sw_ltx: std::env::var("NM_LTX").ok().and_then(|v| v.parse::<u8>().ok()).unwrap_or(if envb("NM_PROVED", false) { 2 } else { 1 }),
            chk: [0; 8],
            sw_lvf: envb("NM_LVF", true),
            lvf_bits: std::env::var("NM_LVFBITS").ok().and_then(|v| v.parse::<u32>().ok()).unwrap_or(20),
            sw_subst: std::env::var("NM_SUBST").ok().and_then(|v| v.parse::<u8>().ok()).unwrap_or(if envb("NM_PROVED", false) { 0 } else { 2 }),
            sw_proved: envb("NM_PROVED", false),
            sw_io: std::env::var("NM_IOGRADE").ok().and_then(|v| v.parse::<u8>().ok()).unwrap_or(if envb("NM_PROVED", false) { 0 } else { 7 }),
            cheap: false,
            sw_pclass: std::env::var("NM_PCLASS").ok().and_then(|v| v.parse::<u8>().ok()).unwrap_or(if envb("NM_PROVED", false) { 0 } else { 2 }),
            sw_blet: envb("NM_BLET", false),
            sw_chkmemo: envb("NM_CHKMEMO", true),
            sw_chkp: envb("NM_CHKP", false),
            io_strict: false,
            sw_bsub: envb("NM_BSUB", false),
            sw_samep: envb("NM_SAMEP", false),
            cu_full: false,
            cc_hit: false,
            sw_samepa: envb("NM_SAMEPA", false),
            dbg_bsub: std::env::var("NM_BSUBDIAG").ok().and_then(|v| v.parse::<u32>().ok()).unwrap_or(0),
            sw_pfull: envb("NM_PFULL", true),
            pv: [0; 64],
            sw_cp: false,
            sw_xr: 0xffff,
            cval: Vec::new(),
            linst_memo: Tab64::new(12),
            lsinst_memo: Tab64::new(12),
            lveq_memo: HashMap::new(),
            nats: Vec::new(),
            nat_map: HashMap::new(),
            blobs: Vec::new(),
            blob_map: HashMap::new(),
            nd: vec![Node { a: 0, b: 0, c: 0, tag: 0, flags: 0, rng: 0 }],
            nmask: MaskTab::new(),
            amap: Vec::new(),
            emap: (0..16).map(|_| Vec::new()).collect(),
            cinfo: Vec::new(),
            cmap: HashMap::new(),
            pin_pool: Vec::new(),
            nat_stored: false,
            vals: Vec::new(),
            vm: Vec::new(),
            sp: Vec::new(),
            vt: ITab::new(16),
            fw: Vec::new(),
            ft: ITab::new(16),
            ev: Tab64::new(16),
            tyt: Tab64::new(16),
            neg: Tab64::new(12),
            guard_ok: Tab64::new(8),
            chkm: Tab64::new(8),
            sw_lsub: std::env::var("NM_LSUB").ok().and_then(|v| v.parse::<u8>().ok()).unwrap_or(0),
            lso: Tab64::new(8),
            tyo: Tab64::new(8),
            lsq: Vec::new(),
            sw_orgw: std::env::var("NM_ORGW").ok().and_then(|v| v.parse::<u16>().ok()).unwrap_or(O_ALL),
            sw_sip: envb("NM_SIP", true),
            sw_pjio: envb("NM_PJIO", false),
            sip: Vec::new(),
            sw_samek: std::env::var("NM_SAMEK").ok().and_then(|v| v.parse::<u32>().ok()).unwrap_or(0),
            sw_orgty: envb("NM_ORGTY", false),
            sw_pair2: envb("NM_PAIR2", true),
            pd: Vec::new(),
            px: Tab64::new(8),
            sw_orgb: std::env::var("NM_ORGB").ok().and_then(|v| v.parse::<u64>().ok()).unwrap_or(0),
            lsr: Vec::new(),
            lsp: Vec::new(),
            fbuf: Vec::new(),
            eager: false,
            c: Cnt::default(),
            fe_mode: false,
            fe_ingest: false,
            hc: envb("NM_HC", true),
            nhc: vec![0; 1usize << std::env::var("NM_HC_BITS").ok().and_then(|v| v.parse::<u32>().ok()).unwrap_or(20)],
            nhc_bits: std::env::var("NM_HC_BITS").ok().and_then(|v| v.parse::<u32>().ok()).unwrap_or(20),
            nhc_n: 0,
            nhc_slot: 0,
            nhc_probes: 0,
            dp: [0; 8],
            dpm: [0; 8],
            sp_top: 0,
            sp_max: 0,
            rt_next: 0,
            rt_end: 0,
            nps: Vec::new(),
        };
        // NM_PROVED: 1 = exactly the proved machine; 2 = the proved rules with the rules
        // outside it kept on (NM_XR), the cheap grade (NM_IOGRADE) and the readers (NM_PCLASS)
        m.io_strict = m.sw_io & tc::IO_STRICT != 0;
        let pl = std::env::var("NM_PROVED").ok().and_then(|v| v.parse::<u8>().ok()).unwrap_or(0);
        let has = |n: &str| std::env::var_os(n).is_some();
        if pl >= 1 {
            m.sw_cp = envb("NM_CP", true);
            // round 8: level 2 = round 7's Y with the rules proved since in their proved form
            // (no literal gate on the probe, extMore / unitRule in place of round 6's eta rules)
            m.sw_xr = std::env::var("NM_XR").ok().and_then(|v| v.parse::<u32>().ok()).unwrap_or(if pl >= 2 { 0x7fff | cp::XR_UPRE } else { 0 });
            // round 8: level 1 = the machine proved at ~/cp-nm 2702321 (PROOF-ARCH 16): guard rows,
            // unit eta, extMore, Nat probe and abbreviation attempt under budget 32, no is_proof
            // at sort/Pi pairs, is_proof filter, cheap grade as proved at the proved sites,
            // check_lam memo keyed (closure, A)
            // round 9: level 1 = the machine proved at ~/cp-nm 634b003 (PROOF-ARCH 18): F1/F2,
            // the stored-data readers as proved (NM_PCLASS=3), the literal gate of the probe,
            // the unit pre-test, closure congruence at a recorded origin (sameOrg)
            if pl == 1 && !has("NM_XR") {
                m.sw_xr = 3407 | cp::XR_SAME | cp::XR_PGATE | cp::XR_UPRE | cp::XR_SPTEL;
            }
            // round 10: level 1 = the machine proved at ~/cp-nm e166165 (PROOF-ARCH 19, 20):
            // NM_LSUB=5 (substituted lambda type: origin per walk and in the type memo, keyed by
            // the subject), NM_ORGW=31 (origins at beta, force, zeta, delta, the full walk's
            // codomain; nested included), NM_PCLASS=2 (readProof2 = the head reader, then the
            // reader on the readback; computed by round 6's readers), NM_PJIO (cheap type at a
            // projection head of the spine walk).  NM_SIP (in-progress guard) has no claim.
            if pl == 1 && !has("NM_PCLASS") {
                m.sw_pclass = 2;
            }
            if pl == 1 && !has("NM_LSUB") {
                m.sw_lsub = 5;
            }
            if pl == 1 && !has("NM_ORGW") {
                m.sw_orgw = O_PROVED;
            }
            if pl == 1 && !has("NM_PJIO") {
                m.sw_pjio = true;
            }
            if pl == 1 && !has("NM_SAMEPA") {
                m.sw_samepa = true;
            }
            if pl == 1 && !has("NM_ORGTY") {
                m.sw_orgty = true;
            }
            if pl == 1 {
                if !has("NM_BSUB") {
                    m.sw_bsub = true;
                }
                if !has("NM_SAMEP") {
                    m.sw_samep = true;
                }
            }
            if pl == 1 && !has("NM_IOGRADE") {
                m.sw_io = 56;
                m.io_strict = true;
            }
            if !has("NM_CHKP") {
                m.sw_chkp = true;
            }
            if !has("NM_NATOPEN") {
                m.sw_natopen = 32;
            }
            if !has("NM_ABBREV") {
                m.sw_abbrev = 32;
            }
            if m.sw_bsub {
                m.sw_subst = 2;
            }
            if pl >= 2 {
                if !has("NM_IOGRADE") {
                    m.sw_io = 7;
                }
                if !has("NM_PCLASS") {
                    m.sw_pclass = 2;
                }
            }
            if m.sw_cp && !has("NM_UF") {
                m.sw_uf = if m.sw_xr & cp::XR_UF != 0 { 1 } else { 0 };
            }
        }
        if m.sw_orgw != O_ALL && m.sw_strict == 1 {
            // bit 4: an `ev` hit at a write site records an origin (only needed when some site does not write)
            m.sw_strict = 5;
        }
        // level 0 = zero, list 0 = empty
        m.lv.push(Lv { tag: L_ZERO, flags: LF_ZERO, a: 0, b: 0 });
        m.lv_tree.push(None);
        m.lv_map.insert((L_ZERO, 0, 0), 0);
        m.ll_idx.push((0, 0, false));
        m.ll_map.insert(Vec::new(), 0);
        m.reset_region();
        m
    }

    fn reset_region(&mut self) {
        self.vals.clear();
        self.vals.push(Val { a: 0, b: 0, head: 0, vd: 0, unf: 0, tag: V_DUMMY, flags: 0, nargs: 0 });
        self.vm.clear();
        self.vm.push(VMemo::default());
        self.sp.clear();
        self.sp.push(0);
        for e in self.lc.iter_mut() {
            *e = (0, 0);
        }
        self.vt.clear();
        self.fw.clear();
        self.fw.resize(8, 0);
        self.ft.clear();
        self.ev.clear();
        self.org.clear();
        self.red.clear();
        for e in self.frc.iter_mut() {
            e.4 = 0;
        }
        self.tyt.clear();
        self.neg.clear();
        self.pos.clear();
        self.fc.clear();
        self.fc.resize(5, 0);
        self.far_tab.clear();
        self.spf.clear();
        self.guard_ok.clear();
        self.chkm.clear();
        self.pd.clear();
        self.px.clear();
        self.lso.clear();
        self.tyo.clear();
        self.lsq.clear();
        self.lsr.clear();
        self.lsp.clear();
        if self.sw_lvf {
            // round 6: the level-instantiation memos are region tables (their results are
            // interned levels and lists, so a lost entry is recomputed to the same id)
            // adaptive: entries survive a flush until the table passes 2^lvf_bits slots
            if self.linst_memo.bits > self.lvf_bits {
                self.linst_memo.clear_shrink(16);
            }
            if self.lsinst_memo.bits > self.lvf_bits {
                self.lsinst_memo.clear_shrink(16);
            }
        }
        for x in self.cval.iter_mut() {
            *x = 0;
        }
    }

    /// A table outgrew its 32-bit (31-bit for values) id space: no id may wrap, so stop the process.
    #[cold]
    pub fn cap_abort(&self, what: &str) -> ! {
        eprintln!("con-ron: rejected: nm capacity exceeded ({})", what);
        std::process::exit(1)
    }

    pub fn note_peaks(&mut self) {
        let c = &mut self.c;
        c.peak_vals = c.peak_vals.max(self.vals.len() as u64);
        c.peak_fw = c.peak_fw.max(self.fw.len() as u64);
        c.peak_ev = c.peak_ev.max(self.ev.n as u64);
        c.peak_ty = c.peak_ty.max(self.tyt.n as u64);
    }

    /// Diagnostic (NM_CHECK=1): where does a V_LAMTY value sit in the region about to be dropped?
    pub fn check_region(&mut self) {
        let lt = |s: &Nm, v: u32| v != 0 && s.vals[v as usize].tag == V_LAMTY;
        let mut c = [0u64; 8];
        let mut o = 8usize;
        while o < self.fw.len() {
            let n = self.fw[o + 5] as usize;
            for k in 0..n {
                if lt(self, self.fw[o + FH + k]) {
                    c[0] += 1;
                }
            }
            o += FH + n;
        }
        let mut q = 5usize;
        while q < self.fc.len() {
            if lt(self, self.fc[q]) {
                c[1] += 1;
            }
            q += 5;
        }
        for i in 1..self.vals.len() {
            let x = self.vals[i];
            match x.tag {
                V_APP => {
                    if lt(self, x.head) {
                        c[2] += 1;
                    }
                    let ht = self.vals[x.head as usize].tag;
                    if ht == V_LAM || ht == V_THUNK {
                        c[7] += 1;
                    }
                    for j in 0..x.nargs as usize {
                        if lt(self, self.sp[x.a as usize + j]) {
                            c[3] += 1;
                        }
                    }
                }
                V_VAR => {
                    if lt(self, x.b) {
                        c[4] += 1;
                    }
                }
                V_PROJ => {
                    if lt(self, x.b) {
                        c[5] += 1;
                    }
                }
                _ => {}
            }
            let p = self.vm[i].uf;
            if p != 0 && (x.tag == V_LAMTY || lt(self, p)) {
                c[6] += 1;
            }
        }
        for k in 0..8 {
            self.chk[k] += c[k];
        }
    }
    pub fn flush(&mut self) {
        if self.sw_check {
            self.check_region();
        }
        self.note_peaks();
        cnt!(self, flushes);
        self.c.sum_vals += self.vals.len() as u64;
        self.c.sum_fw += self.fw.len() as u64;
        self.reset_region();
    }

    #[inline(always)]
    pub fn pers(&self) -> &'static PersTier {
        unsafe { &*self.pers }
    }
    #[inline(always)]
    pub fn st(&self) -> &'static mut AState {
        unsafe { &mut *self.st }
    }
    #[inline(always)]
    pub fn fe(&self) -> &'static IFEnv {
        unsafe { &*self.fe }
    }

    // ------------------------------------------------------------ levels
    pub fn lv_mk(&mut self, tag: u8, a: u32, b: u32) -> u32 {
        if let Some(&i) = self.lv_map.get(&(tag, a, b)) {
            return i;
        }
        let (fa, fb) = if tag == L_PARAM { (0, 0) } else { (self.lv[a as usize].flags, self.lv[b as usize].flags) };
        let flags = match tag {
            L_SUCC => fa & LF_PARAM,
            L_MAX => ((fa | fb) & LF_PARAM) | (fa & fb & LF_ZERO),
            L_IMAX => ((fa | fb) & LF_PARAM) | (fb & LF_ZERO),
            L_PARAM => LF_PARAM,
            _ => LF_ZERO,
        };
        if self.lv.len() >= u32::MAX as usize - 1 {
            self.cap_abort("levels");
        }
        let i = self.lv.len() as u32;
        self.lv.push(Lv { tag, flags, a, b });
        self.lv_tree.push(None);
        self.lv_map.insert((tag, a, b), i);
        i
    }
    pub fn lv_succ(&mut self, a: u32) -> u32 {
        self.lv_mk(L_SUCC, a, 0)
    }
    #[inline]
    pub fn lv_is_zero(&self, l: u32) -> bool {
        self.lv[l as usize].flags & LF_ZERO != 0
    }
    pub fn lv_never_zero(&self, l: u32) -> bool {
        let x = self.lv[l as usize];
        match x.tag {
            L_SUCC => true,
            L_MAX => self.lv_never_zero(x.a) || self.lv_never_zero(x.b),
            L_IMAX => self.lv_never_zero(x.b),
            _ => false,
        }
    }
    /// zeronessOf: None = never; Some(ps) = zero iff all of ps are.
    pub fn zeroness(&self, l: u32) -> Option<Vec<u32>> {
        let x = self.lv[l as usize];
        match x.tag {
            L_ZERO => Some(Vec::new()),
            L_SUCC => None,
            L_PARAM => Some(vec![x.a]),
            L_MAX => match (self.zeroness(x.a), self.zeroness(x.b)) {
                (Some(mut p), Some(q)) => {
                    for y in q {
                        if !p.contains(&y) {
                            p.push(y)
                        }
                    }
                    Some(p)
                }
                _ => None,
            },
            _ => self.zeroness(x.b),
        }
    }
    pub fn zero_where_zero(&self, s: u32, u: u32) -> bool {
        match self.zeroness(s) {
            None => true,
            Some(ps) => match self.zeroness(u) {
                None => false,
                Some(qs) => qs.iter().all(|q| ps.contains(q)),
            },
        }
    }
    pub fn lv_tree_of(&mut self, l: u32) -> klevel::Level {
        if let Some(t) = &self.lv_tree[l as usize] {
            return klevel::dup(t);
        }
        let x = self.lv[l as usize];
        let t = match x.tag {
            L_ZERO => klevel::zero(),
            L_SUCC => klevel::succ(self.lv_tree_of(x.a)),
            L_MAX => {
                let a = self.lv_tree_of(x.a);
                let b = self.lv_tree_of(x.b);
                klevel::max(a, b)
            }
            L_IMAX => {
                let a = self.lv_tree_of(x.a);
                let b = self.lv_tree_of(x.b);
                klevel::imax(a, b)
            }
            _ => klevel::param(kname::mk_num(kname::anonymous(), x.a as u64)),
        };
        self.lv_tree[l as usize] = Some(klevel::dup(&t));
        t
    }
    pub fn lv_eq(&mut self, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        let k = if a < b { (a, b) } else { (b, a) };
        if let Some(&r) = self.lveq_memo.get(&k) {
            return r;
        }
        cnt!(self, lv_eq_slow);
        let ta = self.lv_tree_of(a);
        let tb = self.lv_tree_of(b);
        let r = klevel::is_equiv(&ta, &tb);
        self.lveq_memo.insert(k, r);
        r
    }
    pub fn ll_mk(&mut self, xs: &[u32], has_param: bool) -> u32 {
        if let Some(&i) = self.ll_map.get(xs) {
            return i;
        }
        if self.ll.len() + xs.len() >= u32::MAX as usize - 1 {
            self.cap_abort("level lists");
        }
        let i = self.ll_idx.len() as u32;
        let off = self.ll.len() as u32;
        self.ll.extend_from_slice(xs);
        self.ll_idx.push((off, xs.len() as u32, has_param));
        self.ll_map.insert(xs.to_vec(), i);
        i
    }
    pub fn ll_levels(&mut self, xs: &[u32]) -> u32 {
        let hp = xs.iter().any(|&l| self.lv[l as usize].flags & LF_PARAM != 0);
        self.ll_mk(xs, hp)
    }
    #[inline]
    pub fn ll_len(&self, l: u32) -> u32 {
        self.ll_idx[l as usize].1
    }
    #[inline]
    pub fn ll_get(&self, l: u32, i: u32) -> u32 {
        self.ll[(self.ll_idx[l as usize].0 + i) as usize]
    }
    pub fn ll_vec(&self, l: u32) -> Vec<u32> {
        let (o, n, _) = self.ll_idx[l as usize];
        self.ll[o as usize..(o + n) as usize].to_vec()
    }
    pub fn lvs_eq(&mut self, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        let n = self.ll_len(a);
        if n != self.ll_len(b) {
            return false;
        }
        for i in 0..n {
            let (x, y) = (self.ll_get(a, i), self.ll_get(b, i));
            if !self.lv_eq(x, y) {
                return false;
            }
        }
        true
    }
    /// instance = (parameter-name list, level list); 0 = identity.
    pub fn inst_mk(&mut self, lps: u32, us: u32) -> u32 {
        if self.ll_len(lps) == 0 {
            return 0;
        }
        let key = ((lps as u64) << 32) | us as u64; // lps != 0 here
        if self.sw_cc {
            let r = self.inst_tab.get(key);
            if r != 0 {
                return r;
            }
        } else if let Some(&i) = self.inst_map.get(&(lps, us)) {
            return i;
        }
        if self.insts.len() >= u32::MAX as usize - 1 {
            self.cap_abort("level instances");
        }
        let i = self.insts.len() as u32;
        self.insts.push((lps, us));
        if self.sw_cc {
            self.inst_tab.put(key, i);
        } else {
            self.inst_map.insert((lps, us), i);
        }
        i
    }
    pub fn linst(&mut self, l: u32, inst: u32) -> u32 {
        if inst == 0 || self.lv[l as usize].flags & LF_PARAM == 0 {
            return l;
        }
        let key = ((inst as u64) << 32) | (l as u64 + 1);
        let r = self.linst_memo.get(key);
        if r != 0 {
            return r - 1;
        }
        let x = self.lv[l as usize];
        let r = match x.tag {
            L_PARAM => {
                let (lps, us) = self.insts[inst as usize];
                let n = self.ll_len(lps);
                let mut r = l;
                for i in 0..n {
                    if self.ll_get(lps, i) == x.a {
                        r = if i < self.ll_len(us) { self.ll_get(us, i) } else { l };
                        break;
                    }
                }
                r
            }
            L_SUCC => {
                let a = self.linst(x.a, inst);
                self.lv_mk(L_SUCC, a, 0)
            }
            t => {
                let a = self.linst(x.a, inst);
                let b = self.linst(x.b, inst);
                self.lv_mk(t, a, b)
            }
        };
        self.linst_memo.put(key, r + 1);
        r
    }
    pub fn lsinst(&mut self, ls: u32, inst: u32) -> u32 {
        if inst == 0 || !self.ll_idx[ls as usize].2 {
            return ls;
        }
        let key = ((inst as u64) << 32) | (ls as u64 + 1);
        let r = self.lsinst_memo.get(key);
        if r != 0 {
            return r - 1;
        }
        let xs = self.ll_vec(ls);
        let ys: Vec<u32> = xs.iter().map(|&l| self.linst(l, inst)).collect();
        let r = self.ll_levels(&ys);
        self.lsinst_memo.put(key, r + 1);
        r
    }

    // ------------------------------------------------------------ literals
    pub fn big_mk(&mut self, n: Nat) -> u32 {
        let mut h: u64 = n.limbs.len() as u64;
        for &l in n.limbs.iter() {
            h = (h.rotate_left(5) ^ l).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        }
        let i = self.nats.len() as u32;
        let e = self.nat_map.entry(h).or_default();
        for &j in e.iter() {
            if self.nats[j as usize].limbs == n.limbs {
                return j;
            }
        }
        e.push(i);
        self.nats.push(n);
        i
    }
    pub fn blob_mk(&mut self, bytes: bool, xs: Vec<u32>) -> u32 {
        let k = (bytes, xs);
        if let Some(&i) = self.blob_map.get(&k) {
            return i;
        }
        let i = self.blobs.len() as u32;
        self.blobs.push(k.1.clone());
        self.blob_map.insert(k, i);
        i
    }

    // ------------------------------------------------------------ nodes
    fn conv_level(&mut self, l: &LIdx) -> R<u32> {
        let pers = l.is_persistent();
        if pers {
            if let Some(&r) = self.lv_conv.get(&l.word) {
                return Ok(r);
            }
        }
        let v = match self.st().store.ls().view(self.pers(), l) {
            Some(v) => v,
            None => return Err(internal("nm: dangling level")),
        };
        let r = match v {
            LNodeView::Zero => 0,
            LNodeView::Succ(a) => {
                let a = self.conv_level(&a)?;
                self.lv_mk(L_SUCC, a, 0)
            }
            LNodeView::Max(a, b) => {
                let a = self.conv_level(&a)?;
                let b = self.conv_level(&b)?;
                self.lv_mk(L_MAX, a, b)
            }
            LNodeView::Imax(a, b) => {
                let a = self.conv_level(&a)?;
                let b = self.conv_level(&b)?;
                self.lv_mk(L_IMAX, a, b)
            }
            LNodeView::Param(n) => self.lv_mk(L_PARAM, n.word, 0),
        };
        if pers {
            self.lv_conv.insert(l.word, r);
        }
        Ok(r)
    }
    fn conv_levels(&mut self, ls: &LsIdx) -> R<u32> {
        let pers = ls.is_persistent();
        if pers {
            if let Some(&r) = self.ls_conv.get(&ls.word) {
                return Ok(r);
            }
        }
        let v = match self.st().store.ls_s().view(self.pers(), ls) {
            Some(v) => v,
            None => return Err(internal("nm: dangling level list")),
        };
        let mut xs = Vec::with_capacity(v.len());
        for l in v.iter() {
            xs.push(self.conv_level(l)?);
        }
        let r = self.ll_levels(&xs);
        if pers {
            self.ls_conv.insert(ls.word, r);
        }
        Ok(r)
    }
    pub fn names_list(&mut self, ns: &Vec<NIdx>) -> u32 {
        let xs: Vec<u32> = ns.iter().map(|n| n.word).collect();
        // name lists share the list pool; mark them with a sentinel so they never collide with level lists
        let mut key = Vec::with_capacity(xs.len() + 1);
        key.push(u32::MAX);
        key.extend_from_slice(&xs);
        if let Some(&i) = self.ll_map.get(&key) {
            return i;
        }
        let i = self.ll_idx.len() as u32;
        let off = self.ll.len() as u32;
        self.ll.extend_from_slice(&xs);
        self.ll_idx.push((off, xs.len() as u32, false));
        self.ll_map.insert(key, i);
        i
    }

    #[inline]
    pub fn shift_down(m: u64) -> u64 {
        let mut r = (m & LOW63) >> 1;
        if m & OVF != 0 {
            r |= OVF | (1u64 << 62);
        }
        r
    }
    /// Option Z.  The structural key of a node is (tag, a, b, c) with c = 0 for an application
    /// (its `c` is derived).  Two multiplications, no wide product.
    #[inline(always)]
    pub fn node_hash(tag: u8, a: u32, b: u32, c: u32) -> u64 {
        let h = ((a as u64) | ((b as u64) << 32)).wrapping_mul(0x9E3779B97F4A7C15);
        (h ^ (h >> 29) ^ ((c as u64) | ((tag as u64) << 32))).wrapping_mul(0xC2B2AE3D27D4EB4F)
    }
    /// The node with this key, or 0; then `nhc_slot` is the empty slot where it belongs.
    #[inline(always)]
    pub fn node_find(&mut self, tag: u8, a: u32, b: u32, c: u32) -> u32 {
        if (self.nhc_n + 1) * 2 > self.nhc.len() {
            self.node_grow();
        }
        let c = if tag == N_APP { 0 } else { c };
        let msk = self.nhc.len() - 1;
        let mut i = (Self::node_hash(tag, a, b, c) >> (64 - self.nhc_bits)) as usize;
        loop {
            let id = unsafe { *self.nhc.get_unchecked(i) };
            if id == 0 {
                self.nhc_slot = i;
                return 0;
            }
            let n = unsafe { self.nd.get_unchecked(id as usize) };
            if n.a == a && n.b == b && n.tag == tag && (tag == N_APP || n.c == c) {
                return id;
            }
            i = (i + 1) & msk;
        }
    }
    #[inline(always)]
    pub fn node_ins(&mut self, id: u32) {
        self.nhc[self.nhc_slot] = id;
        self.nhc_n += 1;
    }
    #[cold]
    #[inline(never)]
    fn node_grow(&mut self) {
        let old = std::mem::replace(&mut self.nhc, vec![0; 2usize << self.nhc_bits]);
        self.nhc_bits += 1;
        let msk = self.nhc.len() - 1;
        for id in old {
            if id != 0 {
                let n = self.nd[id as usize];
                let c = if n.tag == N_APP { 0 } else { n.c };
                let mut i = (Self::node_hash(n.tag, n.a, n.b, c) >> (64 - self.nhc_bits)) as usize;
                while self.nhc[i] != 0 {
                    i = (i + 1) & msk;
                }
                self.nhc[i] = id;
            }
        }
    }
    pub fn push_node(&mut self, tag: u8, a: u32, b: u32, c: u32, flags: u8, rng: u32, mut mask: u64) -> u32 {
        if rng <= 63 {
            mask &= (1u64 << rng) - 1;
        }
        if self.hc && self.fe_mode {
            let id = self.node_find(tag, a, b, c);
            if id != 0 {
                return id;
            }
        }
        let r = self.push_node_new(tag, a, b, c, flags, rng, mask);
        if self.hc && self.fe_mode {
            self.node_ins(r);
        }
        r
    }
    fn push_node_new(&mut self, tag: u8, a: u32, b: u32, c: u32, flags: u8, rng: u32, mask: u64) -> u32 {
        cnt!(self, nodes);
        let c = if tag == N_APP {
            // an application node carries the node at the head of its spine
            let fnode = self.nd[a as usize];
            if fnode.tag == N_APP { fnode.c } else { a }
        } else {
            c
        };
        if self.fe_mode {
            if self.fe_ingest {
                self.nps.push(0);
            } else {
                // a node made outside the ingest lives in the reserved low region
                let i = self.rt_next;
                if i >= self.rt_end {
                    panic!("nm-fe: reserved node region exhausted (NM_FE_RT)");
                }
                self.rt_next += 1;
                self.nd[i as usize] = Node { a, b, c, tag, flags, rng: rng.min(65535) as u16 };
                self.nmask.set(i as usize, mask);
                return i;
            }
        }
        let i = self.nd.len() as u32;
        self.nd.push(Node { a, b, c, tag, flags, rng: rng.min(65535) as u16 });
        self.nmask.push(mask);
        i
    }
    /// As `push_node`, with the mask taken as given.
    pub fn push_node_raw(&mut self, tag: u8, a: u32, b: u32, c: u32, flags: u8, rng: u32, mask: u64) -> u32 {
        let r = self.push_node(tag, a, b, c, flags, 0, 0);
        self.nd[r as usize].rng = rng.min(65535) as u16;
        self.nmask.set(r as usize, mask);
        r
    }
    /// Front end: the con-ron handle `e` denotes the node `n` (so `cv_node` gives it back).
    pub fn memo_handle(&mut self, e: &EIdx, n: u32) {
        if !e.is_persistent() {
            return;
        }
        let (wide, tag, idx) = (e.is_wide(), e.tag() as usize, e.idx_nat());
        let m = if wide { &mut self.amap } else { &mut self.emap[tag] };
        if idx >= m.len() {
            let want = (idx + 1).max(m.len() * 2).max(1024);
            m.resize(want, 0);
        }
        if m[idx] == 0 {
            m[idx] = n;
        }
    }
    pub fn mk_lit_node(&mut self, l: &Literal) -> u32 {
        match l {
            Literal::NatVal(p) => {
                let n: &Nat = &**p;
                match nat::to_u64(n) {
                    Some(x) if x < (1u64 << 32) => self.push_node(N_NAT, x as u32, 0, 0, 0, 0, 0),
                    _ => {
                        let i = self.big_mk(nat::clone(n));
                        self.push_node(N_BIG, i, 0, 0, 0, 0, 0)
                    }
                }
            }
            Literal::StrVal(p) => {
                let i = self.blob_mk(false, (**p).clone());
                self.push_node(N_STR, i, 0, 0, 0, 0, 0)
            }
            Literal::ByteArrayVal(p) => {
                let i = self.blob_mk(true, (**p).iter().map(|&b| b as u32).collect());
                self.push_node(N_BYTES, i, 0, 0, 0, 0, 0)
            }
        }
    }

    /// Convert a con-ron term to a node (memoised for persistent handles).
    #[inline(never)]
    pub fn cv_node(&mut self, e: &EIdx) -> R<u32> {
        let pers = e.is_persistent();
        let (wide, tag, idx) = (e.is_wide(), e.tag() as usize, e.idx_nat());
        if pers {
            let m = if wide { &self.amap } else { &self.emap[tag] };
            if idx < m.len() && m[idx] != 0 {
                return Ok(m[idx]);
            }
        }
        let v = match self.st().store.view(self.pers(), e) {
            Some(v) => v,
            None => return Err(internal("nm: dangling expression")),
        };
        let r = match v {
            ENodeView::BVar(i) => {
                if i >= (1 << 30) {
                    return Err(internal("nm: bound variable index too large"));
                }
                let m = if i < 63 { 1u64 << i } else { OVF };
                let rng = (i + 1).min(1 << 30) as u32;
                self.push_node_raw(N_BVAR, v_u32(rng - 1), 0, 0, 0, rng, m)
            }
            ENodeView::FVar(_, _) => return Err(CheckError::Invalid(code_points(&crate::arena::core::M_FVAR))),
            ENodeView::Sort(l) => {
                let l = self.conv_level(&l)?;
                let f = if self.lv[l as usize].flags & LF_PARAM != 0 { NF_LP } else { 0 };
                self.push_node(N_SORT, l, 0, 0, f, 0, 0)
            }
            ENodeView::Const(n, us) => {
                let c = self.cid_of(n.word);
                let ls = self.conv_levels(&us)?;
                let f = if self.ll_idx[ls as usize].2 { NF_LP } else { 0 };
                self.push_node(N_CONST, c, ls, 0, f, 0, 0)
            }
            ENodeView::App(f, a) => {
                let f = self.cv_node(&f)?;
                let a = self.cv_node(&a)?;
                let (nf, na) = (self.nd[f as usize], self.nd[a as usize]);
                let m = self.nmask.g(f as usize) | self.nmask.g(a as usize);
                self.push_node(N_APP, f, a, 0, (nf.flags | na.flags) & NF_LP, (nf.rng as u32).max(na.rng as u32), m)
            }
            ENodeView::Lam(t, b) | ENodeView::ForallE(t, b) => {
                let tg = if tag as u32 == ETAG_LAM { N_LAM } else { N_PI };
                let t = self.cv_node(&t)?;
                let b = self.cv_node(&b)?;
                let (nt, nb) = (self.nd[t as usize], self.nd[b as usize]);
                let m = self.nmask.g(t as usize) | Self::shift_down(self.nmask.g(b as usize));
                let rng = (nt.rng as u32).max(rng_dec(nb.rng));
                self.push_node(tg, t, b, 0, (nt.flags | nb.flags) & NF_LP, rng, m)
            }
            ENodeView::LetE(t, v, b) => {
                let t = self.cv_node(&t)?;
                let v = self.cv_node(&v)?;
                let b = self.cv_node(&b)?;
                let (nt, nv, nb) = (self.nd[t as usize], self.nd[v as usize], self.nd[b as usize]);
                let m = self.nmask.g(t as usize) | self.nmask.g(v as usize) | Self::shift_down(self.nmask.g(b as usize));
                let rng = (nt.rng as u32).max(nv.rng as u32).max(rng_dec(nb.rng));
                self.push_node(N_LET, t, v, b, (nt.flags | nv.flags | nb.flags) & NF_LP, rng, m)
            }
            ENodeView::Lit(l) => self.mk_lit_node(&l),
            ENodeView::Proj(n, i, x) => {
                if (i as u64) > u32::MAX as u64 {
                    return Err(internal("nm: projection index too large"));
                }
                let c = self.cid_of(n.word);
                let x = self.cv_node(&x)?;
                let nx = self.nd[x as usize];
                let m = self.nmask.g(x as usize);
                self.push_node(N_PROJ, c, x, i as u32, nx.flags & NF_LP, nx.rng as u32, m)
            }
        };
        if pers {
            let m = if wide { &mut self.amap } else { &mut self.emap[tag] };
            if idx >= m.len() {
                let want = (idx + 1).max(m.len() * 2).max(1024);
                m.resize(want, 0);
            }
            m[idx] = r;
        }
        Ok(r)
    }

    #[inline]
    pub fn lp(&self, n: u32) -> bool {
        self.nd[n as usize].flags & NF_LP != 0
    }

    // ------------------------------------------------------------ constants
    pub fn cid_of(&mut self, word: u32) -> u32 {
        if let Some(&c) = self.cmap.get(&word) {
            return c;
        }
        let c = self.cinfo.len() as u32;
        self.cinfo.push(CInfo {
            name: word,
            kind: K_NONE,
            ty: 0,
            val: 0,
            lps: 0,
            nlps: 0,
            rank: 0,
            regular: false,
            eta: false,
            never_zero: false,
            nparams: 0,
            nidx: 0,
            ctors: Vec::new(),
            cnp: 0,
            cnf: 0,
            induct: 0,
            mi: 0,
            rp: 0,
            isk: false,
            rules: Vec::new(),
            tbl: None,
            pi_arity: 0,
            res_sort: NONE32,
            pd_state: 0,
            pd_level: 0,
            old: false,
            conv: false,
        });
        self.cmap.insert(word, c);
        c
    }

    /// The constant's kind, loading its record from the environment on first use.
    #[inline]
    pub fn kind(&mut self, c: u32) -> R<u8> {
        let k = self.cinfo[c as usize].kind;
        if k != K_NONE {
            return Ok(k);
        }
        if self.fe_mode && !self.cinfo[c as usize].old {
            return Ok(K_NONE);
        }
        self.load_const(c)
    }

    #[inline(never)]
    fn load_const(&mut self, c: u32) -> R<u8> {
        let n = NIdx::of_word(self.cinfo[c as usize].name);
        let info: &IConstantInfo = match ifenv_find(self.pers(), self.fe(), &n) {
            None => return Ok(K_NONE),
            Some(i) => i,
        };
        let cv: &IConstantVal = match info {
            IConstantInfo::AxiomInfo(cv) => cv,
            IConstantInfo::DefnInfo(cv, _, _) => cv,
            IConstantInfo::ThmInfo(cv) => cv,
            IConstantInfo::IndInfo(cv, _) => cv,
            IConstantInfo::CtorInfo(cv, _, _, _) => cv,
            IConstantInfo::RecInfo(cv, _, _, _, _) => cv,
        };
        let ty = self.cv_node(&cv.ty)?;
        let lps = self.names_list(&cv.level_params);
        let nlps = cv.level_params.len() as u32;
        // syntactic Pi arity and residual sort
        let mut ar = 0u32;
        let mut t = ty;
        while self.nd[t as usize].tag == N_PI {
            ar += 1;
            t = self.nd[t as usize].b;
        }
        let res_sort = if self.nd[t as usize].tag == N_SORT { self.nd[t as usize].a } else { NONE32 };
        let mut kind = K_AX;
        let mut val = 0;
        let mut rank = 0u64;
        let mut regular = false;
        match info {
            IConstantInfo::AxiomInfo(_) => {}
            IConstantInfo::ThmInfo(_) => kind = K_THM,
            IConstantInfo::DefnInfo(_, v, h) => {
                kind = K_DEFN;
                val = self.cv_node(v)?;
                match h {
                    ReducibilityHint::Opaque => rank = 0,
                    ReducibilityHint::Abbrev => rank = u64::MAX,
                    ReducibilityHint::Regular(x) => {
                        rank = x.saturating_add(1);
                        regular = true
                    }
                }
            }
            IConstantInfo::IndInfo(_, caps) => {
                kind = K_IND;
                let ctors: Vec<u32> = caps.ctors.iter().map(|n| n.word).collect();
                let ctors: Vec<u32> = ctors.into_iter().map(|w| self.cid_of(w)).collect();
                let ci = &mut self.cinfo[c as usize];
                ci.eta = caps.eta;
                ci.never_zero = caps.never_zero;
                ci.nparams = u32c(caps.nparams as u64)?;
                ci.nidx = u32c(caps.n_idx as u64)?;
                ci.ctors = ctors;
            }
            IConstantInfo::CtorInfo(_, np, nf, t) => {
                kind = K_CTOR;
                let ind = self.cid_of(t.word);
                let ci = &mut self.cinfo[c as usize];
                ci.cnp = u32c(*np as u64)?;
                ci.cnf = u32c(*nf as u64)?;
                ci.induct = ind;
            }
            IConstantInfo::RecInfo(_, mi, rp, isk, rules) => {
                kind = K_REC;
                let mut rs = Vec::with_capacity(rules.len());
                for r in rules.iter() {
                    let ctor = self.cid_of(r.ctor.word);
                    let rhs = self.cv_node(&r.rhs)?;
                    let mut b = rhs;
                    let mut ok = true;
                    for _ in 0..(*rp + r.nfields) {
                        if self.nd[b as usize].tag == N_LAM {
                            b = self.nd[b as usize].b;
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    let (fire, lvls, pin_off, pin_len) = match &r.fire {
                        IRecRuleFire::Plain => (0u8, 0, 0, 0),
                        IRecRuleFire::Levels(ls) => {
                            let mut xs = Vec::new();
                            for l in ls.iter() {
                                xs.push(self.conv_level(l)?);
                            }
                            (2u8, self.ll_levels(&xs), 0, 0)
                        }
                        IRecRuleFire::Nested(ls, pins) => {
                            let mut xs = Vec::new();
                            for l in ls.iter() {
                                xs.push(self.conv_level(l)?);
                            }
                            let l = self.ll_levels(&xs);
                            let mut ps = Vec::new();
                            for p in pins.iter() {
                                ps.push(self.cv_node(p)?);
                            }
                            let off = self.pin_pool.len() as u32;
                            self.pin_pool.extend_from_slice(&ps);
                            (1u8, l, off, ps.len() as u32)
                        }
                    };
                    rs.push(Rule { ctor, nfields: u32c(r.nfields as u64)?, body: if ok { b } else { 0 }, fire, lvls, pin_off, pin_len });
                }
                let ci = &mut self.cinfo[c as usize];
                ci.mi = u32c(*mi as u64)?;
                ci.rp = u32c(*rp as u64)?;
                ci.isk = *isk;
                ci.rules = rs;
            }
        }
        let ci = &mut self.cinfo[c as usize];
        ci.ty = ty;
        ci.val = val;
        ci.lps = lps;
        ci.nlps = nlps;
        ci.rank = rank;
        ci.regular = regular;
        ci.pi_arity = ar;
        ci.res_sort = res_sort;
        ci.kind = kind;
        Ok(kind)
    }

    /// The structure's projection table, if stored (loaded on demand).
    pub fn tbl(&mut self, c: u32) -> R<bool> {
        if self.cinfo[c as usize].tbl.is_some() {
            return Ok(true);
        }
        if self.kind(c)? == K_NONE {
            return Ok(false);
        }
        let n = NIdx::of_word(self.cinfo[c as usize].name);
        match ifenv_find_table(self.pers(), self.fe(), &n) {
            None => Ok(false),
            Some(t) => {
                let ctor = self.cid_of(t.ctor.word);
                let lps = self.names_list(&t.level_params);
                let mut bodies = Vec::with_capacity(t.bodies.len());
                for b in t.bodies.iter() {
                    bodies.push(self.cv_node(b)?);
                }
                self.cinfo[c as usize].tbl =
                    Some(Box::new(Tbl { ctor, np: u32c(t.num_params as u64)?, nf: u32c(t.num_fields as u64)?, lps, bodies }));
                Ok(true)
            }
        }
    }

    pub fn stored(&mut self, c: u32) -> R<bool> {
        Ok(self.kind(c)? != K_NONE)
    }
    pub fn nat_lit_stored(&mut self) -> R<bool> {
        Ok(self.fe().nat_lit)
    }
    pub fn byte_lit_stored(&mut self) -> R<bool> {
        Ok(crate::arena::env::byte_lit_stored_by(self.pers(), self.fe()))
    }
    pub fn str_lit_stored(&mut self) -> R<bool> {
        Ok(self.fe().str_lit)
    }
    pub fn str_table_ok(&mut self) -> R<bool> {
        let p = self.p.clone();
        if !self.tbl(p.string)? {
            return Ok(false);
        }
        let t = self.cinfo[p.string as usize].tbl.as_ref().unwrap();
        Ok(t.nf > 1 && t.ctor == p.string_of_byte_array && t.np == 0 && t.nf == 2 && self.ll_len(t.lps) == 0)
    }
    pub fn byte_table_ok(&mut self) -> R<bool> {
        let p = self.p.clone();
        if !self.tbl(p.byte_array)? {
            return Ok(false);
        }
        let t = self.cinfo[p.byte_array as usize].tbl.as_ref().unwrap();
        Ok(t.ctor == p.byte_array_mk && t.np == 0 && t.nf == 1 && self.ll_len(t.lps) == 0)
    }

    // ------------------------------------------------------------ frames
    // A frame is [inst, vd, mask lo, mask hi, far, n, entries...]: the entries are the
    // bindings of the de Bruijn indices in the mask's low 63 bits, by decreasing index.
    // Indices >= 63 live in `far`, an untrimmed hash-consed skip list (cells of
    // [value, next, jump, len, vd]); index 63 is its head.  `far` is 0 unless the mask
    // has the overflow bit.
    #[inline(always)]
    pub fn fr_mask(&self, f: u32) -> u64 {
        let f = f as usize;
        (self.fw[f + 2] as u64) | ((self.fw[f + 3] as u64) << 32)
    }
    #[inline(always)]
    pub fn fr_vd(&self, f: u32) -> u32 {
        self.fw[f as usize + 1]
    }
    #[inline(always)]
    pub fn fr_inst(&self, f: u32) -> u32 {
        self.fw[f as usize]
    }
    pub fn far_cons(&mut self, v: u32, next: u32) -> u32 {
        let key = (((v as u64) + 1) << 32) | next as u64;
        let r = self.far_tab.get(key);
        if r != 0 {
            return r;
        }
        if self.fc.len() + 5 >= u32::MAX as usize {
            self.cap_abort("far cells");
        }
        let id = self.fc.len() as u32;
        let (nlen, njump, nvd) = if next == 0 {
            (0, 0, 0)
        } else {
            let n = next as usize;
            (self.fc[n + 3], self.fc[n + 2], self.fc[n + 4])
        };
        let mut jump = next;
        if next != 0 && njump != 0 {
            let jl = self.fc[njump as usize + 3];
            let jj = self.fc[njump as usize + 2];
            let jjl = if jj == 0 { 0 } else { self.fc[jj as usize + 3] };
            if nlen - jl == jl - jjl {
                jump = jj;
            }
        }
        let vd = if v == 0 { nvd } else { nvd.max(self.vals[v as usize].vd) };
        self.fc.extend_from_slice(&[v, next, jump, nlen + 1, vd]);
        self.far_tab.put(key, id);
        id
    }
    pub fn far_lookup(&self, mut c: u32, k: u32) -> u32 {
        if c == 0 {
            return 0;
        }
        let len = self.fc[c as usize + 3];
        if k >= len {
            return 0;
        }
        let t = len - k;
        loop {
            let cu = c as usize;
            if self.fc[cu + 3] == t {
                return self.fc[cu];
            }
            let j = self.fc[cu + 2];
            if j != 0 && self.fc[j as usize + 3] >= t {
                c = j;
            } else {
                c = self.fc[cu + 1];
            }
        }
    }
    /// Value at de Bruijn index i (0 = absent).
    #[inline(always)]
    pub fn fr_lookup(&self, f: u32, i: u32) -> u32 {
        let fu = f as usize;
        debug_assert!(fu + FH <= self.fw.len());
        if i < 63 {
            unsafe {
                let p = self.fw.as_ptr().add(fu);
                let m = (*p.add(2) as u64) | ((*p.add(3) as u64) << 32);
                if (m >> i) & 1 == 0 {
                    return 0;
                }
                if STATS {
                    PCS[0] += 1;
                    PCS[1] += (((m & LOW63) >> i) >> 1).count_ones() as u64;
                    PCS[2] += (m & ((1u64 << i) - 1)).count_ones() as u64;
                    PCS[4 + (i as usize).min(15)] += 1;
                    PCS[20 + ((m & LOW63).count_ones() as usize).min(15)] += 1;
                }
                let pos = if FRORD { popc(m & ((1u64 << i) - 1)) } else { popc(((m & LOW63) >> i) >> 1) };
                *p.add(FH + pos as usize)
            }
        } else {
            self.far_lookup(self.fw[fu + 4], i - 63)
        }
    }

    #[inline(always)]
    fn fr_h0(inst: u32, m: u64, far: u32) -> u64 {
        (m ^ ((inst as u64) << 32) ^ (far as u64)).wrapping_mul(0x9E3779B97F4A7C15)
    }
    #[inline(always)]
    fn fr_h1(h: u64, v: u32) -> u64 {
        (h.rotate_left(23) ^ v as u64).wrapping_mul(0xC2B2AE3D27D4EB4F)
    }
    #[inline(always)]
    fn fr_h2(mut h: u64) -> u32 {
        h ^= h >> 29;
        h = h.wrapping_mul(0x165667B19E3779F9);
        (h >> 32) as u32
    }

    fn fr_intern(&mut self, inst: u32, m: u64, far: u32, buf: &[u32]) -> u32 {
        let mut h = Self::fr_h0(inst, m, far);
        for &v in buf {
            h = Self::fr_h1(h, v);
        }
        let h32 = Self::fr_h2(h);
        self.ft.reserve1();
        let mask = self.ft.s.len() - 1;
        let mut i = (h32 >> (32 - self.ft.bits)) as usize;
        let n = buf.len();
        loop {
            let s = unsafe { *self.ft.s.get_unchecked(i) };
            if s == 0 {
                break;
            }
            if (s >> 32) as u32 == h32 {
                let o = (s as u32) as usize;
                let fw = &self.fw;
                if fw[o] == inst && fw[o + 5] == n as u32 && fw[o + 4] == far && fw[o + 2] == m as u32 && fw[o + 3] == (m >> 32) as u32 {
                    let mut same = true;
                    for k in 0..n {
                        if unsafe { *fw.get_unchecked(o + FH + k) } != buf[k] {
                            same = false;
                            break;
                        }
                    }
                    if same {
                        cnt!(self, fr_found);
                        return o as u32;
                    }
                }
            }
            i = (i + 1) & mask;
        }
        let mut vd = if far == 0 { 0 } else { self.fc[far as usize + 4] };
        for &v in buf {
            vd = vd.max(self.vals[v as usize].vd);
        }
        let o = self.fw.len();
        if o + FH + n >= u32::MAX as usize {
            self.cap_abort("frame words");
        }
        self.fw.reserve(FH + n);
        self.fw.extend_from_slice(&[inst, vd, m as u32, (m >> 32) as u32, far, n as u32]);
        self.fw.extend_from_slice(buf);
        self.ft.s[i] = ((h32 as u64) << 32) | o as u64;
        self.ft.n += 1;
        cnt!(self, fr_new);
        o as u32
    }

    pub fn fr_root(&mut self, inst: u32) -> u32 {
        self.fr_intern(inst, 0, 0, &[])
    }

    /// The frame for a node with mask `m` (and level-parameter flag `lp`) evaluated under
    /// `src` extended as `push` says: 0 = as is, 1 = one more innermost binding `pv`,
    /// 2 = one more innermost binding that the node does not use.
    #[inline(always)]
    pub fn fr_make(&mut self, src: u32, m: u64, lp: bool, push: u8, pv: u32) -> R<u32> {
        cnt!(self, fr_calls);
        if push == 0 {
            let su = src as usize;
            debug_assert!(su + FH <= self.fw.len());
            let (i0, sm) = unsafe {
                let p = self.fw.as_ptr().add(su);
                (*p, (*p.add(2) as u64) | ((*p.add(3) as u64) << 32))
            };
            if !self.sw_trim || (m == sm && (lp || i0 == 0)) {
                cnt!(self, fr_same);
                return Ok(src);
            }
        }
        self.fr_make_c(src, m, lp, push, pv)
    }
    #[inline(never)]
    fn fr_make_c(&mut self, src: u32, m: u64, lp: bool, push: u8, pv: u32) -> R<u32> {
        if !self.sw_frc {
            return self.fr_make_slow(src, m, lp, push, pv);
        }
        let tagw = (push as u32) | ((lp as u32) << 2);
        let h = (((src as u64) << 32 | pv as u64) ^ ((tagw as u64) << 29)).wrapping_mul(0x9E3779B97F4A7C15) ^ m.wrapping_mul(0xC2B2AE3D27D4EB4F);
        let i = (h >> 48) as usize;
        let e = unsafe { *self.frc.get_unchecked(i) };
        if e.0 == src && e.1 == pv && e.2 == m && e.3 == tagw && e.4 != 0 {
            cnt!(self, frc_hit);
            return Ok(e.4);
        }
        let r = self.fr_make_slow(src, m, lp, push, pv)?;
        self.frc[i] = (src, pv, m, tagw, r);
        Ok(r)
    }
    /// Builds the candidate frame at the end of `fw` and interns it in place.
    #[inline]
    fn fr_make_slow(&mut self, src: u32, m: u64, lp: bool, push: u8, pv: u32) -> R<u32> {
        if !self.sw_trim {
            return self.fr_make_notrim(src, m, lp, push, pv);
        }
        let su = src as usize;
        let sm = self.fr_mask(src);
        let sinst = self.fw[su];
        let sfar = self.fw[su + 4];
        let inst = if lp { sinst } else { 0 };
        let off = (push != 0) as u32;
        let mut far = 0u32;
        let mut ovf = 0u64;
        if m & OVF != 0 {
            far = sfar;
            if off == 1 {
                let v62 = if (sm >> 62) & 1 != 0 { self.fw[su + FH + if FRORD { self.fw[su + 5] as usize - 1 } else { 0 }] } else { 0 };
                if v62 != 0 || sfar != 0 {
                    far = self.far_cons(v62, sfar);
                }
            }
            if far != 0 {
                ovf = OVF;
            }
        }
        let want = m & LOW63;
        let extra = off == 1 && want & 1 != 0;
        if extra && push != 1 {
            return Err(internal("nm: skipped binding is used"));
        }
        let sm63 = sm & LOW63;
        // bits of the source frame that the node asks for (a binding absent in the source is
        // one the node cannot use: masks over-approximate beyond index 62)
        let take = (want >> off) & sm63;
        let fm = ovf | (take << off) | (extra as u64);
        let o = self.fw.len();
        if o + FH + 64 >= u32::MAX as usize {
            self.cap_abort("frame words");
        }
        self.fw.reserve(FH + 64);
        let mut h = Self::fr_h0(inst, fm, far);
        let mut k = 0usize;
        unsafe {
            let base = self.fw.as_mut_ptr();
            let dst = base.add(o + FH);
            let sp = base.add(su + FH) as *const u32;
            let mut t = take;
            if FRORD && extra {
                *dst.add(k) = pv;
                h = Self::fr_h1(h, pv);
                k += 1;
            }
            if t == sm63 {
                let cnt = *base.add(su + 5) as usize;
                let k0 = k;
                while k - k0 < cnt {
                    let v = *sp.add(k - k0);
                    *dst.add(k) = v;
                    h = Self::fr_h1(h, v);
                    k += 1;
                }
                cnt!(self, pc_copy_all);
            } else if FRORD {
                // ascending walk of the source mask: no rank query, no leading-zero count
                let mut sm = sm63;
                let mut pos = 0usize;
                while t != 0 {
                    let b = t & t.wrapping_neg();
                    t ^= b;
                    loop {
                        let sb = sm & sm.wrapping_neg();
                        sm ^= sb;
                        if sb == b {
                            break;
                        }
                        pos += 1;
                        cnt!(self, pc_skip);
                    }
                    let v = *sp.add(pos);
                    pos += 1;
                    *dst.add(k) = v;
                    h = Self::fr_h1(h, v);
                    k += 1;
                    cnt!(self, pc_copy);
                }
            } else {
                while t != 0 {
                    let i = hibit(t);
                    t ^= 1u64 << i;
                    let v = *sp.add(popc((sm63 >> i) >> 1) as usize);
                    *dst.add(k) = v;
                    h = Self::fr_h1(h, v);
                    k += 1;
                    cnt!(self, pc_copy);
                }
            }
            if !FRORD && extra {
                *dst.add(k) = pv;
                h = Self::fr_h1(h, pv);
                k += 1;
            }
            Ok(self.fr_commit(o, k, inst, fm, far, h))
        }
    }
    /// Interns the candidate frame whose `k` entries sit (uncommitted) at `fw[o + FH ..]`.
    #[inline(always)]
    unsafe fn fr_commit(&mut self, o: usize, k: usize, inst: u32, fm: u64, far: u32, h: u64) -> u32 {
        unsafe {
            let base = self.fw.as_mut_ptr();
            let dst = base.add(o + FH);
            let h32 = Self::fr_h2(h);
            self.ft.reserve1();
            let mask = self.ft.s.len() - 1;
            let mut i = (h32 >> (32 - self.ft.bits)) as usize;
            let tab = self.ft.s.as_ptr();
            loop {
                let sl = *tab.add(i);
                if sl == 0 {
                    break;
                }
                if (sl >> 32) as u32 == h32 {
                    let q = base.add((sl as u32) as usize) as *const u32;
                    if *q == inst && *q.add(5) == k as u32 && *q.add(4) == far && *q.add(2) == fm as u32 && *q.add(3) == (fm >> 32) as u32 {
                        let mut same = true;
                        for j in 0..k {
                            if *q.add(FH + j) != *dst.add(j) {
                                same = false;
                                break;
                            }
                        }
                        if same {
                            cnt!(self, fr_found);
                            return sl as u32;
                        }
                    }
                }
                i = (i + 1) & mask;
            }
            let mut vd = if far == 0 { 0 } else { self.fc[far as usize + 4] };
            for j in 0..k {
                vd = vd.max(self.vals[*dst.add(j) as usize].vd);
            }
            let hd = base.add(o);
            *hd = inst;
            *hd.add(1) = vd;
            *hd.add(2) = fm as u32;
            *hd.add(3) = (fm >> 32) as u32;
            *hd.add(4) = far;
            *hd.add(5) = k as u32;
            self.fw.set_len(o + FH + k);
            self.ft.s[i] = ((h32 as u64) << 32) | o as u64;
            self.ft.n += 1;
            cnt!(self, fr_new);
            o as u32
        }
    }
    /// The frame for a node with mask `m` (no overflow bit) under `src` extended with the
    /// bindings `pend` (outermost first; 0 = a binding known to be unused).
    pub fn fr_make_n(&mut self, src: u32, m: u64, lp: bool, pend: &[u32]) -> R<u32> {
        let k = pend.len();
        if k == 0 {
            return self.fr_make(src, m, lp, 0, 0);
        }
        if k == 1 || !self.sw_trim {
            if !self.sw_trim {
                return Err(internal("nm: fr_make_n without trimming"));
            }
            return if m & 1 == 0 { self.fr_make(src, m, lp, 2, 0) } else { self.fr_make(src, m, lp, 1, pend[0]) };
        }
        if m & OVF != 0 {
            return Err(internal("nm: fr_make_n on a mask with the overflow bit"));
        }
        cnt!(self, fr_calls);
        cnt!(self, fr_n);
        let su = src as usize;
        let sm63 = self.fr_mask(src) & LOW63;
        let inst = if lp { self.fw[su] } else { 0 };
        let (take, low) = if k >= 63 { (0u64, m) } else { ((m >> k) & sm63, m & ((1u64 << k) - 1)) };
        let fm = if k >= 63 { low } else { (take << k) | low };
        let o = self.fw.len();
        if o + FH + 64 >= u32::MAX as usize {
            self.cap_abort("frame words");
        }
        self.fw.reserve(FH + 64);
        let mut h = Self::fr_h0(inst, fm, 0);
        let mut n = 0usize;
        unsafe {
            let base = self.fw.as_mut_ptr();
            let dst = base.add(o + FH);
            let sp = base.add(su + FH) as *const u32;
            let mut t = take;
            if FRORD {
                let kk = k.min(63);
                for i in 0..kk {
                    if (low >> i) & 1 != 0 {
                        let v = pend[k - 1 - i];
                        if v == 0 {
                            return Err(internal("nm: skipped binding is used"));
                        }
                        *dst.add(n) = v;
                        h = Self::fr_h1(h, v);
                        n += 1;
                    }
                }
                if t == sm63 {
                    let cnt = *base.add(su + 5) as usize;
                    let n0 = n;
                    while n - n0 < cnt {
                        let v = *sp.add(n - n0);
                        *dst.add(n) = v;
                        h = Self::fr_h1(h, v);
                        n += 1;
                    }
                } else {
                    let mut sm = sm63;
                    let mut pos = 0usize;
                    while t != 0 {
                        let b = t & t.wrapping_neg();
                        t ^= b;
                        loop {
                            let sb = sm & sm.wrapping_neg();
                            sm ^= sb;
                            if sb == b {
                                break;
                            }
                            pos += 1;
                        }
                        let v = *sp.add(pos);
                        pos += 1;
                        *dst.add(n) = v;
                        h = Self::fr_h1(h, v);
                        n += 1;
                    }
                }
                return Ok(self.fr_commit(o, n, inst, fm, 0, h));
            }
            if t == sm63 {
                let cnt = *base.add(su + 5) as usize;
                while n < cnt {
                    let v = *sp.add(n);
                    *dst.add(n) = v;
                    h = Self::fr_h1(h, v);
                    n += 1;
                }
            } else {
                while t != 0 {
                    let i = hibit(t);
                    t ^= 1u64 << i;
                    let v = *sp.add(popc((sm63 >> i) >> 1) as usize);
                    *dst.add(n) = v;
                    h = Self::fr_h1(h, v);
                    n += 1;
                }
            }
            let mut l = low;
            while l != 0 {
                let i = hibit(l) as usize;
                l ^= 1u64 << i;
                let v = pend[k - 1 - i];
                if v == 0 {
                    return Err(internal("nm: skipped binding is used"));
                }
                *dst.add(n) = v;
                h = Self::fr_h1(h, v);
                n += 1;
            }
            Ok(self.fr_commit(o, n, inst, fm, 0, h))
        }
    }
    #[inline(never)]
    fn fr_make_notrim(&mut self, src: u32, mut m: u64, lp: bool, push: u8, pv: u32) -> R<u32> {
        if FRORD {
            return Err(internal("nm: NM_TRIM=0 is not available in the ascending-frame build"));
        }
        let sm = self.fr_mask(src);
        let su = src as usize;
        let sinst = self.fw[su];
        let sfar = self.fw[su + 4];
        let mut inst = if lp { sinst } else { 0 };
        let mut push = push;
        if !self.sw_trim {
            inst = sinst;
            let mut r = ((sm & LOW63) << 1) & LOW63;
            if sm & OVF != 0 || (sm >> 62) & 1 != 0 {
                r |= OVF;
            }
            m = r | 1;
            if push == 2 {
                push = 1;
            }
        }
        let off = if push == 0 { 0 } else { 1 };
        let mut far = 0u32;
        if m & OVF != 0 {
            far = sfar;
            if off == 1 {
                let v62 = if (sm >> 62) & 1 != 0 { self.fw[su + FH] } else { 0 };
                if v62 != 0 || sfar != 0 {
                    far = self.far_cons(v62, sfar);
                }
            }
            if far == 0 {
                m &= LOW63;
            }
        }
        let mut buf = std::mem::take(&mut self.fbuf);
        buf.clear();
        let mut bits = m & LOW63;
        while bits != 0 {
            let i = hibit(bits);
            bits &= !(1u64 << i);
            let v = if off == 1 && i == 0 {
                if push == 1 {
                    pv
                } else {
                    self.fbuf = buf;
                    return Err(internal("nm: skipped binding is used"));
                }
            } else {
                let x = self.fr_lookup(src, i - off);
                if x == 0 {
                    // masks over-approximate once an index beyond 62 is involved: an absent
                    // binding is one the node cannot use
                    m &= !(1u64 << i);
                    continue;
                }
                x
            };
            buf.push(v);
        }
        let r = self.fr_intern(inst, m, far, &buf);
        self.fbuf = buf;
        Ok(r)
    }

    /// A frame from explicit bindings (outermost first) for a node with mask `m`.
    pub fn fr_build(&mut self, inst: u32, vs: &[u32], m: u64, lp: bool) -> R<u32> {
        let len = vs.len();
        let mut m = m;
        let mut inst = if lp { inst } else { 0 };
        if !self.sw_trim {
            inst = inst;
            m = if len >= 63 { LOW63 | if len > 63 { OVF } else { 0 } } else { (1u64 << len) - 1 };
        }
        let mut far = 0u32;
        if m & OVF != 0 && len > 63 {
            for k in 0..len - 63 {
                far = self.far_cons(vs[k], far);
            }
        } else {
            m &= LOW63;
        }
        let mut buf = std::mem::take(&mut self.fbuf);
        buf.clear();
        if FRORD {
            for i in 0..63usize {
                if (m >> i) & 1 != 0 {
                    if i >= len {
                        m &= !(1u64 << i);
                    } else {
                        buf.push(vs[len - 1 - i]);
                    }
                }
            }
        }
        let mut bits = if FRORD { 0 } else { m & LOW63 };
        while bits != 0 {
            let i = hibit(bits) as usize;
            bits &= !(1u64 << i);
            if i >= len {
                m &= !(1u64 << i);
                continue;
            }
            buf.push(vs[len - 1 - i]);
        }
        let r = self.fr_intern(inst, m, far, &buf);
        self.fbuf = buf;
        Ok(r)
    }

    // ------------------------------------------------------------ substitution on values
    /// `v` with the variable `x` replaced by `a` (the instantiation of a type computed at a
    /// canonical variable).
    pub fn subst(&mut self, v: u32, x: u32, a: u32) -> R<u32> {
        let l = self.vals[x as usize].a;
        if self.vals[v as usize].vd <= l {
            return Ok(v);
        }
        let mut memo: HashMap<u32, u32> = HashMap::new();
        cnt!(self, substs);
        if self.sw_bsub {
            // substV as proved (PROOF-ARCH 17.1): pure at the root too; the `vd <= l` shortcut
            // and the per-call memo are refinements of the pure function
            // (round 9: the occurrence test is by LEVEL, as proved: `substm` with one pair)
            return self.substm_go(v, &[(l, a)], l, &mut memo);
        }
        if self.sw_subst == 2 {
            // variant A: beta only at the root (the head of the type); below it a spine whose
            // head became a lambda or a thunk stays an unreduced ("raw") spine
            let y = self.vals[v as usize];
            if y.tag == V_APP {
                let f = self.subst_go(y.head, x, a, l, &mut memo)?;
                let old = self.args_of(v);
                let mut args: Vec<u32> = Vec::with_capacity(old.len());
                for &e in old.iter() {
                    args.push(self.subst_go(e, x, a, l, &mut memo)?);
                }
                return self.apply_all(f, &args);
            }
        }
        self.subst_go(v, x, a, l, &mut memo)
    }
    fn subst_go(&mut self, v: u32, x: u32, a: u32, l: u32, memo: &mut HashMap<u32, u32>) -> R<u32> {
        if v == x {
            return Ok(a);
        }
        let y = self.vals[v as usize];
        if y.vd <= l {
            return Ok(v);
        }
        if let Some(&r) = memo.get(&v) {
            return Ok(r);
        }
        cnt!(self, subst_nodes);
        self.pv[45] += 1;
        let r = match y.tag {
            V_VAR => {
                // a variable above `x` whose type mentions `x` would be renamed by this; no such
                // variable can occur in a type computed at a canonical variable (PO-1)
                if self.sw_bsub {
                    return Ok(v);
                }
                return Err(internal("nm: subst under a dependent variable"));
            }
            V_APP => {
                let f = self.subst_go(y.head, x, a, l, memo)?;
                let old = self.args_of(v);
                let mut args: Vec<u32> = Vec::with_capacity(old.len());
                for &e in old.iter() {
                    args.push(self.subst_go(e, x, a, l, memo)?);
                }
                if self.sw_subst == 2 {
                    // no beta, no forcing: if `f` is a lambda or a thunk this is a raw spine
                    self.mk_app(f, &args)
                } else {
                    self.apply_all(f, &args)?
                }
            }
            V_PROJ => {
                let s = self.subst_go(y.b, x, a, l, memo)?;
                self.intern(V_PROJ, y.a, s, y.head)
            }
            V_LAM | V_PI | V_LAMTY | V_THUNK => {
                let f = y.b as usize;
                let n = self.fw[f + 5] as usize;
                let (inst, m, far) = (self.fw[f], self.fr_mask(y.b), self.fw[f + 4]);
                let mut buf: Vec<u32> = Vec::with_capacity(n);
                for k in 0..n {
                    let e = self.fw[f + FH + k];
                    buf.push(self.subst_go(e, x, a, l, memo)?);
                }
                let far2 = self.subst_far(far, x, a, l, memo)?;
                let f2 = self.fr_intern(inst, m, far2, &buf);
                let r = self.intern(y.tag, y.a, f2, 0);
                if y.tag == V_LAMTY && self.dbg_bsub != 0 && r != v {
                    self.vals[r as usize].flags |= 64;
                }
                r
            }
            _ => v,
        };
        memo.insert(v, r);
        Ok(r)
    }
    /// `substVs`: simultaneous substitution of values for variables BY LEVEL (`ps` = (level,
    /// value) pairs with distinct levels); pure: no forcing, no beta, at the root either.
    /// With one pair this is `substV` of PROOF-ARCH 17.1.  Refinements: a value whose `vd` is
    /// at most the lowest level is returned as it is; a memo per call.
    pub fn substm(&mut self, v: u32, ps: &[(u32, u32)]) -> R<u32> {
        let mut lmin = u32::MAX;
        for p in ps {
            lmin = lmin.min(p.0);
        }
        if self.vals[v as usize].vd <= lmin {
            return Ok(v);
        }
        cnt!(self, substs);
        let mut memo: HashMap<u32, u32> = HashMap::new();
        self.substm_go(v, ps, lmin, &mut memo)
    }
    fn substm_go(&mut self, v: u32, ps: &[(u32, u32)], lmin: u32, memo: &mut HashMap<u32, u32>) -> R<u32> {
        let y = self.vals[v as usize];
        if y.vd <= lmin {
            return Ok(v);
        }
        if y.tag == V_VAR {
            for p in ps {
                if p.0 == y.a {
                    return Ok(p.1);
                }
            }
            return Ok(v);
        }
        if let Some(&r) = memo.get(&v) {
            return Ok(r);
        }
        cnt!(self, subst_nodes);
        let r = match y.tag {
            V_APP => {
                let f = self.substm_go(y.head, ps, lmin, memo)?;
                let old = self.args_of(v);
                let mut args: Vec<u32> = Vec::with_capacity(old.len());
                for &e in old.iter() {
                    args.push(self.substm_go(e, ps, lmin, memo)?);
                }
                self.mk_app(f, &args)
            }
            V_PROJ => {
                let s = self.substm_go(y.b, ps, lmin, memo)?;
                self.intern(V_PROJ, y.a, s, y.head)
            }
            V_LAM | V_PI | V_LAMTY | V_THUNK => {
                let f = y.b as usize;
                let n = self.fw[f + 5] as usize;
                let (inst, m, far) = (self.fw[f], self.fr_mask(y.b), self.fw[f + 4]);
                let mut buf: Vec<u32> = Vec::with_capacity(n);
                for k in 0..n {
                    let e = self.fw[f + FH + k];
                    buf.push(self.substm_go(e, ps, lmin, memo)?);
                }
                let mut far2 = far;
                if far != 0 && self.fc[far as usize + 4] > lmin {
                    let mut cells: Vec<u32> = Vec::new();
                    let mut cur = far;
                    while cur != 0 && self.fc[cur as usize + 4] > lmin {
                        cells.push(cur);
                        cur = self.fc[cur as usize + 1];
                    }
                    far2 = cur;
                    for &cell in cells.iter().rev() {
                        let e = self.fc[cell as usize];
                        let e2 = if e == 0 { 0 } else { self.substm_go(e, ps, lmin, memo)? };
                        far2 = self.far_cons(e2, far2);
                    }
                }
                let f2 = self.fr_intern(inst, m, far2, &buf);
                self.intern(y.tag, y.a, f2, 0)
            }
            _ => v,
        };
        memo.insert(v, r);
        Ok(r)
    }
    fn subst_far(&mut self, c: u32, x: u32, a: u32, l: u32, memo: &mut HashMap<u32, u32>) -> R<u32> {
        if c == 0 || self.fc[c as usize + 4] <= l {
            return Ok(c);
        }
        // collect the cells whose suffix mentions the variable, rebuild from the first clean one
        let mut cells: Vec<u32> = Vec::new();
        let mut cur = c;
        while cur != 0 && self.fc[cur as usize + 4] > l {
            cells.push(cur);
            cur = self.fc[cur as usize + 1];
        }
        let mut acc = cur;
        for &cell in cells.iter().rev() {
            let v = self.fc[cell as usize];
            let v2 = if v == 0 { 0 } else { self.subst_go(v, x, a, l, memo)? };
            acc = self.far_cons(v2, acc);
        }
        Ok(acc)
    }

    // ------------------------------------------------------------ values
    #[inline]
    pub fn intern(&mut self, tag: u8, a: u32, b: u32, k: u32) -> u32 {
        let mut h = (((a as u64) << 32) | b as u64).wrapping_mul(0x9E3779B97F4A7C15);
        h = (h ^ (h >> 32) ^ (tag as u64) ^ ((k as u64) << 8)).wrapping_mul(0xC2B2AE3D27D4EB4F);
        let h32 = (h >> 32) as u32;
        self.vt.reserve1();
        let mask = self.vt.s.len() - 1;
        let mut i = (h32 >> (32 - self.vt.bits)) as usize;
        unsafe {
            let tab = self.vt.s.as_ptr();
            let vals = self.vals.as_ptr();
            loop {
                let s = *tab.add(i);
                if s == 0 {
                    break;
                }
                if (s >> 32) as u32 == h32 {
                    let id = s as u32;
                    let v = &*vals.add(id as usize);
                    if v.tag == tag && v.a == a && v.b == b && (tag != V_PROJ || v.head == k) {
                        cnt!(self, vals_found);
                        cnt!(self, found_tag[(tag & 15) as usize]);
                        return id;
                    }
                }
                i = (i + 1) & mask;
            }
        }
        self.intern_new(tag, a, b, k, i, h32)
    }
    #[inline(never)]
    fn intern_new(&mut self, tag: u8, a: u32, b: u32, k: u32, i: usize, h32: u32) -> u32 {
        if self.vals.len() >= (1usize << 31) - 1 {
            self.cap_abort("values");
        }
        let id = self.vals.len() as u32;
        if id as usize > self.dbg_max {
            if CTX {
                self.dbg_max = usize::MAX;
                #[allow(static_mut_refs)]
                let cs = unsafe { CTXS.clone() };
                for (i, (w, a, b)) in cs.iter().enumerate() {
                    let sa = if *a != 0 { self.show(*a, 4) } else { String::new() };
                    let sb = if *b != 0 { self.show(*b, 4) } else { String::new() };
                    eprintln!("CTX {} {} | {} | {}", i, w, sa.chars().take(600).collect::<String>(), sb.chars().take(600).collect::<String>());
                }
            }
            panic!("nm: value limit");
        }
        let (vd, head, nargs) = match tag {
            V_VAR => (a + 1, 0, 0),
            V_LAM | V_PI | V_LAMTY | V_THUNK => (self.fw[b as usize + 1], 0, 0),
            V_APP => panic!("nm: spines are made by mk_app"),
            V_PROJ => (self.vals[b as usize].vd, k, 0),
            _ => (0, 0, 0),
        };
        self.vals.push(Val { a, b, head, vd, unf: 0, tag, flags: 0, nargs });
        self.vm.push(VMemo::default());
        self.vt.s[i] = ((h32 as u64) << 32) | id as u64;
        self.vt.n += 1;
        cnt!(self, vals_new);
        cnt!(self, new_tag[(tag & 15) as usize]);
        id
    }
    #[inline(always)]
    pub fn tag(&self, v: u32) -> u8 {
        unsafe { self.vals.get_unchecked(v as usize).tag }
    }
    #[inline(always)]
    pub fn vd(&self, v: u32) -> u32 {
        self.vals[v as usize].vd
    }
    #[inline]
    pub fn head_of(&self, v: u32) -> u32 {
        let x = &self.vals[v as usize];
        if x.tag == V_APP {
            x.head
        } else {
            v
        }
    }
    #[inline]
    pub fn nargs(&self, v: u32) -> u32 {
        let x = &self.vals[v as usize];
        if x.tag == V_APP {
            x.nargs as u32
        } else {
            0
        }
    }
    /// The arguments of a spine (empty for a non-application).
    #[inline]
    pub fn app_args(&self, v: u32) -> &[u32] {
        let x = &self.vals[v as usize];
        if x.tag == V_APP {
            &self.sp[x.a as usize..x.a as usize + x.nargs as usize]
        } else {
            &[]
        }
    }
    pub fn args_of(&self, v: u32) -> Vec<u32> {
        self.app_args(v).to_vec()
    }
    #[inline]
    pub fn arg_at(&self, v: u32, i: u32) -> u32 {
        let x = &self.vals[v as usize];
        debug_assert!(x.tag == V_APP && i < x.nargs as u32);
        self.sp[(x.a + i) as usize]
    }
    #[inline(always)]
    fn app_h1(h: u64, v: u32) -> u64 {
        (h.rotate_left(23) ^ v as u64).wrapping_mul(0xC2B2AE3D27D4EB4F)
    }
    /// The neutral application of `f` (not a lambda, not a thunk; a spine is extended) to `more`.
    /// One value per (head, argument list).
    pub fn mk_app(&mut self, f: u32, more: &[u32]) -> u32 {
        if more.is_empty() {
            return f;
        }
        let fv = self.vals[f as usize];
        let (head, off, n0) = if fv.tag == V_APP { (fv.head, fv.a as usize, fv.nargs as usize) } else { (f, 0usize, 0usize) };
        let mut more = more;
        if n0 + more.len() > 65535 {
            // a spine longer than 65535 arguments: the run is poisoned (every check rejects)
            self.poison = true;
            more = &more[..65535 - n0];
            if more.is_empty() {
                return f;
            }
        }
        let n = n0 + more.len();
        let mut h = ((head as u64) ^ ((n as u64) << 40) ^ 0xB5).wrapping_mul(0x9E3779B97F4A7C15);
        self.vt.reserve1();
        let mask = self.vt.s.len() - 1;
        let i;
        unsafe {
            let sp = self.sp.as_ptr();
            for j in 0..n0 {
                h = Self::app_h1(h, *sp.add(off + j));
            }
            for &a in more {
                h = Self::app_h1(h, a);
            }
            h ^= h >> 29;
            h = h.wrapping_mul(0x165667B19E3779F9);
            let h32 = (h >> 32) as u32;
            let mut ix = (h32 >> (32 - self.vt.bits)) as usize;
            let tab = self.vt.s.as_ptr();
            let vals = self.vals.as_ptr();
            'probe: loop {
                let s = *tab.add(ix);
                if s == 0 {
                    break;
                }
                if (s >> 32) as u32 == h32 {
                    let id = s as u32;
                    let v = &*vals.add(id as usize);
                    if v.tag == V_APP && v.head == head && v.nargs as usize == n {
                        let q = sp.add(v.a as usize);
                        if v.a as usize != off {
                            for j in 0..n0 {
                                if *q.add(j) != *sp.add(off + j) {
                                    ix = (ix + 1) & mask;
                                    continue 'probe;
                                }
                            }
                        }
                        for j in 0..more.len() {
                            if *q.add(n0 + j) != *more.get_unchecked(j) {
                                ix = (ix + 1) & mask;
                                continue 'probe;
                            }
                        }
                        cnt!(self, vals_found);
                        cnt!(self, found_tag[V_APP as usize]);
                        return id;
                    }
                }
                ix = (ix + 1) & mask;
            }
            i = ix;
            self.app_new(head, off, n0, more, fv.vd, i, h32)
        }
    }
    #[inline(never)]
    fn app_new(&mut self, head: u32, off: usize, n0: usize, more: &[u32], vd0: u32, slot: usize, h32: u32) -> u32 {
        if self.vals.len() >= (1usize << 31) - 1 {
            self.cap_abort("values");
        }
        if self.sp.len() + n0 + more.len() >= u32::MAX as usize {
            self.cap_abort("spine words");
        }
        let id = self.vals.len() as u32;
        if id as usize > self.dbg_max {
            panic!("nm: value limit");
        }
        // an extension of the spine that ends the pool shares its arguments
        let noff = if n0 > 0 && off + n0 == self.sp.len() {
            off
        } else {
            let o = self.sp.len();
            if n0 > 0 {
                self.sp.extend_from_within(off..off + n0);
            }
            o
        };
        self.sp.extend_from_slice(more);
        let mut vd = vd0;
        for &a in more {
            vd = vd.max(self.vals[a as usize].vd);
        }
        let n = n0 + more.len();
        self.vals.push(Val { a: noff as u32, b: more[more.len() - 1], head, vd, unf: 0, tag: V_APP, flags: 0, nargs: n as u16 });
        self.vm.push(VMemo::default());
        self.vt.s[slot] = ((h32 as u64) << 32) | id as u64;
        self.vt.n += 1;
        cnt!(self, vals_new);
        cnt!(self, new_tag[V_APP as usize]);
        id
    }
    /// The spine cut to its first k arguments.
    pub fn prefix(&mut self, v: u32, k: u32) -> u32 {
        let x = self.vals[v as usize];
        if x.tag != V_APP || k >= x.nargs as u32 {
            return v;
        }
        if k == 0 {
            return x.head;
        }
        let args: Vec<u32> = self.sp[x.a as usize..(x.a + k) as usize].to_vec();
        self.mk_app(x.head, &args)
    }
    pub fn mk_const(&mut self, c: u32, ls: u32) -> u32 {
        self.intern(V_CONST, c, ls, 0)
    }
    pub fn mk_small(&mut self, n: u64) -> u32 {
        if n < (1u64 << 32) {
            self.intern(V_NAT, n as u32, 0, 0)
        } else {
            let i = self.big_mk(nat::from_u64(n));
            self.intern(V_BIG, i, 0, 0)
        }
    }
    pub fn mk_nat(&mut self, n: Nat) -> u32 {
        match nat::to_u64(&n) {
            Some(x) if x < (1u64 << 32) => self.intern(V_NAT, x as u32, 0, 0),
            _ => {
                let i = self.big_mk(n);
                self.intern(V_BIG, i, 0, 0)
            }
        }
    }
    /// A fresh variable for a binder whose closure(s) have variable depth `vd`.
    #[inline]
    pub fn fresh(&mut self, vd: u32, ty: u32) -> u32 {
        let l = vd.max(self.vals[ty as usize].vd);
        self.intern(V_VAR, l, ty, 0)
    }

    // union-find
    #[inline]
    pub fn find(&mut self, mut v: u32) -> u32 {
        loop {
            let p = self.vm[v as usize].uf;
            if p == 0 {
                return v;
            }
            let g = self.vm[p as usize].uf;
            if g == 0 {
                return p;
            }
            self.vm[v as usize].uf = g;
            v = g;
        }
    }
    #[inline]
    pub fn union(&mut self, a: u32, b: u32) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            cnt!(self, unions);
            // the later value (usually the more reduced one) becomes the root
            if ra < rb {
                self.vm[ra as usize].uf = rb;
            } else {
                self.vm[rb as usize].uf = ra;
            }
        }
    }

    // ------------------------------------------------------------ eval
    /// Thunk creation: no reduction happens here.  Leaves are values; App/Let are
    /// hash-consed thunks (node, trimmed frame); Proj is a projection value on a thunk.
    #[inline(always)]
    pub fn eval(&mut self, n: u32, env: u32) -> R<u32> {
        self.eval_s::<{ O_OTHER }>(n, env)
    }
    /// `eval` at a named origin write site (NM_ORGW).
    #[inline(always)]
    pub fn eval_s<const S: u16>(&mut self, n: u32, env: u32) -> R<u32> {
        let nd = self.nd[n as usize];
        if nd.tag == N_BVAR {
            let v = self.fr_lookup(env, nd.a);
            if v != 0 {
                return Ok(v);
            }
        } else if nd.tag == N_CONST && nd.b == 0 {
            if let Some(&v) = self.cval.get(nd.a as usize) {
                if v != 0 && self.sw_cc {
                    return Ok(v);
                }
            }
        }
        self.eval_c::<S>(n, env)
    }
    #[inline(never)]
    pub fn eval_c<const S: u16>(&mut self, n: u32, env: u32) -> R<u32> {
        dep!(self, 0);
        let nd = self.nd[n as usize];
        match nd.tag {
            N_BVAR => {
                let v = self.fr_lookup(env, nd.a);
                if v == 0 {
                    return Err(internal("nm: loose bound variable (eval)"));
                }
                Ok(v)
            }
            N_SORT | N_CONST if self.sw_lc && (nd.tag == N_SORT || nd.b != 0) => {
                let inst = if nd.flags & NF_LP != 0 { self.fw[env as usize] } else { 0 };
                let key = ((inst as u64 + 1) << 32) | n as u64;
                let i = (key.wrapping_mul(0x9E3779B97F4A7C15) >> 48) as usize;
                let e = unsafe { *self.lc.get_unchecked(i) };
                if e.0 == key {
                    return Ok(e.1);
                }
                let v = if nd.tag == N_SORT {
                    let l = self.linst(nd.a, inst);
                    self.intern(V_SORT, l, 0, 0)
                } else {
                    let ls = self.lsinst(nd.b, inst);
                    self.intern(V_CONST, nd.a, ls, 0)
                };
                self.lc[i] = (key, v);
                Ok(v)
            }
            N_SORT => {
                let l = self.linst(nd.a, self.fw[env as usize]);
                Ok(self.intern(V_SORT, l, 0, 0))
            }
            N_CONST => {
                if nd.b == 0 && self.sw_cc {
                    // no level arguments: one value per constant and region
                    let c = nd.a as usize;
                    if c < self.cval.len() {
                        let v = self.cval[c];
                        if v != 0 {
                            return Ok(v);
                        }
                    } else {
                        let l = self.cinfo.len();
                        self.cval.resize(l, 0);
                    }
                    let v = self.intern(V_CONST, nd.a, 0, 0);
                    self.cval[c] = v;
                    return Ok(v);
                }
                let ls = self.lsinst(nd.b, self.fw[env as usize]);
                Ok(self.intern(V_CONST, nd.a, ls, 0))
            }
            N_NAT => Ok(self.intern(V_NAT, nd.a, 0, 0)),
            N_BIG => Ok(self.intern(V_BIG, nd.a, 0, 0)),
            N_STR => Ok(self.intern(V_STR, nd.a, 0, 0)),
            N_BYTES => Ok(self.intern(V_BYTES, nd.a, 0, 0)),
            N_PROJ => {
                let ve = self.eval_s::<S>(nd.b, env)?;
                Ok(self.intern(V_PROJ, nd.a, ve, nd.c))
            }
            _ => {
                cnt!(self, eval_calls);
                let f = self.fr_make(env, self.nmask.g(n as usize), nd.flags & NF_LP != 0, 0, 0)?;
                let st = self.sw_strict;
                if nd.tag == N_APP && st != 0 {
                    let mut ok = st == 2;
                    if !ok {
                        let hn = self.nd[nd.c as usize];
                        ok = match hn.tag {
                            N_CONST | N_PROJ => true,
                            N_BVAR => {
                                let hv = self.fr_lookup(f, hn.a);
                                let t = self.vals[hv as usize].tag;
                                hv != 0 && t != V_LAM && t != V_THUNK
                            }
                            _ => false,
                        };
                    }
                    if ok {
                        let key = ((f as u64) << 32) | n as u64;
                        let c = self.ev.get(key);
                        let v = if c != 0 {
                            cnt!(self, ev_hit);
                            if st & 4 == 0 {
                                return Ok(c);
                            }
                            c
                        } else {
                            cnt!(self, ev_miss);
                            let v = self.force_app::<S>(n, f)?;
                            self.ev.put(key, v);
                            v
                        };
                        // an `ev` hit at a write site records too unless every site writes (then the miss did)
                        if self.sw_orgw & S != 0 && self.vals[v as usize].tag == V_APP {
                            if self.org.len() <= v as usize {
                                let l = self.vals.len();
                                self.org.resize(l, 0);
                            }
                            if self.org[v as usize] == 0 {
                                self.org[v as usize] = key;
                                self.pv[60] += 1;
                            }
                        }
                        return Ok(v);
                    }
                }
                let t = match nd.tag {
                    N_LAM => V_LAM,
                    N_PI => V_PI,
                    _ => V_THUNK,
                };
                Ok(self.intern(t, n, f, 0))
            }
        }
    }

    /// Frame for `body` under `env` plus the binding `v`.
    #[inline]
    pub fn open(&mut self, body: u32, env: u32, v: u32) -> R<u32> {
        let m = self.nmask.g(body as usize);
        let lp = self.lp(body);
        if m & 1 == 0 && self.sw_trim {
            cnt!(self, beta_skip);
            self.fr_make(env, m, lp, 2, 0)
        } else {
            self.fr_make(env, m, lp, 1, v)
        }
    }

    /// Application at a head: the function is head-normalised (whnf-core), beta fires,
    /// the argument stays a thunk.
    pub fn apply(&mut self, vf: u32, va: u32) -> R<u32> {
        let mut vf = vf;
        if self.tag(vf) == V_THUNK {
            vf = self.whnf_core(vf, true)?;
        }
        let f = self.vals[vf as usize];
        if f.tag == V_LAM {
            cnt!(self, beta);
            let body = self.nd[f.a as usize].b;
            let f2 = self.open(body, f.b, va)?;
            self.eval_s::<{ O_BETA }>(body, f2)
        } else {
            Ok(self.mk_app(vf, &[va]))
        }
    }
    #[inline]
    pub fn open_is_skip(&self, body: u32) -> bool {
        self.nmask.g(body as usize) & 1 == 0 && self.sw_trim
    }
    /// `eval` of `n` under `src` extended with `pend` (outermost first; 0 = unused binding).
    /// Every compound node met has a mask without the overflow bit (callers check the root).
    pub fn eval_n(&mut self, n: u32, src: u32, pend: &[u32]) -> R<u32> {
        self.eval_ns::<{ O_OTHER }>(n, src, pend)
    }
    pub fn eval_ns<const S: u16>(&mut self, n: u32, src: u32, pend: &[u32]) -> R<u32> {
        let k = pend.len() as u32;
        if k == 0 {
            return self.eval_s::<S>(n, src);
        }
        let nd = self.nd[n as usize];
        match nd.tag {
            N_BVAR => {
                let v = if nd.a < k { pend[(k - 1 - nd.a) as usize] } else { self.fr_lookup(src, nd.a - k) };
                if v == 0 {
                    return Err(internal("nm: loose bound variable (eval_n)"));
                }
                Ok(v)
            }
            N_SORT | N_CONST | N_NAT | N_BIG | N_STR | N_BYTES => self.eval(n, src),
            N_PROJ => {
                let ve = self.eval_ns::<S>(nd.b, src, pend)?;
                Ok(self.intern(V_PROJ, nd.a, ve, nd.c))
            }
            _ => {
                let f = self.fr_make_n(src, self.nmask.g(n as usize), nd.flags & NF_LP != 0, pend)?;
                self.eval_s::<S>(n, f)
            }
        }
    }
    /// `h` applied to the arguments of the spine `old`.
    pub fn reapply_go(&mut self, h: u32, old: u32) -> R<u32> {
        let n = self.nargs(old) as usize;
        if n == 0 {
            return Ok(h);
        }
        if n <= 16 {
            let mut buf = [0u32; 16];
            buf[..n].copy_from_slice(self.app_args(old));
            return self.apply_all(h, &buf[..n]);
        }
        let args = self.args_of(old);
        self.apply_all(h, &args)
    }
    /// Application of `f` to `args` in order: thunk heads are forced (whnf-core), beta fires
    /// (several binders at once when the lambda nodes are nested), arguments stay as they are.
    pub fn apply_all(&mut self, mut f: u32, args: &[u32]) -> R<u32> {
        dep!(self, 0);
        let n = args.len();
        let mut i = 0usize;
        while i < n {
            if self.tag(f) == V_THUNK {
                f = self.whnf_core(f, true)?;
            }
            let fv = self.vals[f as usize];
            if fv.tag == V_LAM {
                let b1 = self.nd[fv.a as usize].b;
                let mut b = b1;
                let mut j = 1usize;
                if self.sw_mbeta {
                    while i + j < n && self.nd[b as usize].tag == N_LAM {
                        b = self.nd[b as usize].b;
                        j += 1;
                    }
                    if j > 1 && self.nmask.g(b as usize) & OVF != 0 {
                        b = b1;
                        j = 1;
                    }
                }
                if STATS {
                    self.c.beta += j as u64;
                }
                let fr = if j == 1 { self.open(b, fv.b, args[i])? } else { self.fr_make_n(fv.b, self.nmask.g(b as usize), self.lp(b), &args[i..i + j])? };
                f = self.eval_s::<{ O_BETA }>(b, fr)?;
                i += j;
            } else {
                return Ok(self.mk_app(f, &args[i..]));
            }
        }
        Ok(f)
    }
}

/// A count read from the environment must fit 32 bits (never truncated silently).
#[inline]
pub fn u32c(x: u64) -> R<u32> {
    if x > u32::MAX as u64 {
        Err(internal("nm: count too large"))
    } else {
        Ok(x as u32)
    }
}

#[inline(always)]
fn v_u32(x: u32) -> u32 {
    x
}

/// The range of a binder's body seen from outside; 65535 is "65535 or more" and stays.
#[inline(always)]
fn rng_dec(r: u16) -> u32 {
    if r == 65535 {
        65535
    } else {
        (r as u32).saturating_sub(1)
    }
}
