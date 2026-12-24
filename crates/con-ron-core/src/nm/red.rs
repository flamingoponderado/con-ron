//! nm reduction: forcing of thunks and whnf-core (beta, zeta, iota, projections),
//! whnf (plus Nat literal acceleration and delta), the major-premise machinery.
use super::*;
use crate::arena::core::{M_NAT_NUMERAL_TOO_BIG, M_NAT_POW_COUNT, M_NAT_POW_TOO_BIG, M_NAT_SHIFT_COUNT};
use crate::arena::pins::max_nat_size;

impl Nm {
    #[inline(always)]
    pub fn is_whnf_tag(t: u8) -> bool {
        !(t == V_APP || t == V_PROJ || t == V_CONST || t == V_THUNK)
    }
    #[inline(always)]
    fn is_red_tag(t: u8) -> bool {
        t == V_APP || t == V_PROJ || t == V_THUNK
    }

    /// whnfCore: `cheap` reduces a projection's subject with whnf-core only.
    pub fn whnf_core(&mut self, v0: u32, cheap: bool) -> R<u32> {
        if !Self::is_red_tag(self.tag(v0)) {
            return Ok(v0);
        }
        cnt!(self, wcc_calls);
        let m = self.vm[v0 as usize].wcc;
        let mut cur = if m != 0 {
            cnt!(self, wcc_hit);
            m
        } else {
            self.whnf_core_run(v0)?
        };
        if cheap {
            return Ok(cur);
        }
        loop {
            let h = self.head_of(cur);
            let hv = self.vals[h as usize];
            if hv.tag != V_PROJ {
                return Ok(cur);
            }
            let c = self.whnf(hv.b)?;
            match self.reduce_proj_core(hv.a, hv.head, c)? {
                None => return Ok(cur),
                Some(x) => {
                    cnt!(self, proj);
                    let r = self.reapply(x, cur)?;
                    cur = self.whnf_core(r, true)?;
                }
            }
        }
    }

    fn whnf_core_run(&mut self, v0: u32) -> R<u32> {
        super::dep!(self, 3);
        let mut cur = v0;
        let mut trail: Vec<u32> = Vec::new();
        loop {
            if !Self::is_red_tag(self.tag(cur)) {
                break;
            }
            let m = self.vm[cur as usize].wcc;
            if m != 0 {
                cur = m;
                break;
            }
            match self.core_step(cur)? {
                None => break,
                Some(nx) => {
                    trail.push(cur);
                    cur = nx;
                }
            }
        }
        if Self::is_red_tag(self.tag(cur)) {
            self.vm[cur as usize].wcc = cur;
        }
        for &x in trail.iter() {
            self.vm[x as usize].wcc = cur;
            if self.sw_uf == 2 {
                self.union(x, cur);
            }
        }
        Ok(cur)
    }

    fn core_step(&mut self, cur: u32) -> R<Option<u32>> {
        let v = self.vals[cur as usize];
        match v.tag {
            V_THUNK => {
                cnt!(self, force);
                let nd = self.nd[v.a as usize];
                if nd.tag == N_APP {
                    Ok(Some(self.force_app::<{ O_FORCE }>(v.a, v.b)?))
                } else {
                    cnt!(self, zeta);
                    let vv = self.eval_s::<{ O_ZETA }>(nd.b, v.b)?;
                    let f2 = self.open(nd.c, v.b, vv)?;
                    Ok(Some(self.eval_s::<{ O_ZETA }>(nd.c, f2)?))
                }
            }
            V_APP => {
                let hv = self.vals[v.head as usize];
                match hv.tag {
                    V_CONST => {
                        if self.kind(hv.a)? == K_REC {
                            self.iota(cur)
                        } else {
                            Ok(None)
                        }
                    }
                    // a raw spine (built by `subst` below the root of a type, or an extension
                    // of one): forced here, at a head, like a thunk
                    V_LAM | V_THUNK => Ok(Some(self.reapply(v.head, cur)?)),
                    V_PROJ => {
                        let hp = self.whnf_core(v.head, true)?;
                        if hp != v.head {
                            Ok(Some(self.reapply(hp, cur)?))
                        } else {
                            Ok(None)
                        }
                    }
                    _ => Ok(None),
                }
            }
            V_PROJ => {
                let c = self.whnf_core(v.b, true)?;
                match self.reduce_proj_core(v.a, v.head, c)? {
                    Some(x) => {
                        cnt!(self, proj);
                        Ok(Some(x))
                    }
                    None => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    /// Apply the arguments of the spine `old` to the new head `h`.
    #[inline]
    pub fn reapply(&mut self, h: u32, old: u32) -> R<u32> {
        self.reapply_go(h, old)
    }
    pub fn force_app<const S: u16>(&mut self, n: u32, fr: u32) -> R<u32> {
        let nd = self.nd[n as usize];
        if nd.tag != N_APP {
            return self.eval_s::<S>(n, fr);
        }
        // the argument nodes of the spine, outermost application last
        let mut buf = [0u32; 16];
        let mut big: Vec<u32> = Vec::new();
        let mut cnt = 0usize;
        let mut h = n;
        loop {
            let x = self.nd[h as usize];
            if x.tag != N_APP {
                break;
            }
            if cnt < 16 {
                buf[cnt] = x.b;
            } else {
                if cnt == 16 {
                    big.extend_from_slice(&buf);
                }
                big.push(x.b);
            }
            cnt += 1;
            h = x.a;
        }
        let f = self.eval_s::<S>(h, fr)?;
        if cnt <= 16 {
            let mut vs = [0u32; 16];
            for i in 0..cnt {
                vs[i] = self.eval_s::<S>(buf[cnt - 1 - i], fr)?;
            }
            self.apply_all(f, &vs[..cnt])
        } else {
            let mut vs: Vec<u32> = Vec::with_capacity(cnt);
            for i in 0..cnt {
                vs.push(self.eval_s::<S>(big[cnt - 1 - i], fr)?);
            }
            self.apply_all(f, &vs)
        }
    }

    /// Full weak-head normal form (whnf-core, Nat literal acceleration, delta).
    pub fn whnf(&mut self, v0: u32) -> R<u32> {
        super::dep!(self, 4);
        if Self::is_whnf_tag(self.tag(v0)) {
            return Ok(v0);
        }
        cnt!(self, whnf_calls);
        let m = self.vm[v0 as usize].w;
        if m != 0 {
            cnt!(self, whnf_hit);
            return Ok(m);
        }
        let mut cur = v0;
        let mut trail: Vec<u32> = Vec::new();
        let res;
        loop {
            if Self::is_whnf_tag(self.tag(cur)) {
                res = cur;
                break;
            }
            let m = self.vm[cur as usize].w;
            if m != 0 {
                res = m;
                break;
            }
            let e1 = self.whnf_core(cur, false)?;
            if e1 != cur {
                trail.push(cur);
                cur = e1;
                continue;
            }
            if let Some(e2) = self.reduce_nat(cur)? {
                trail.push(cur);
                let t2 = self.tag(e2);
                if t2 == V_NAT || t2 == V_BIG {
                    res = e2;
                    break;
                }
                cur = e2;
                continue;
            }
            match self.unfold(cur)? {
                Some(e2) => {
                    trail.push(cur);
                    cur = e2;
                }
                None => {
                    res = cur;
                    break;
                }
            }
        }
        if !Self::is_whnf_tag(self.tag(res)) {
            self.vm[res as usize].w = res;
        }
        for &x in trail.iter() {
            self.vm[x as usize].w = res;
            if self.sw_uf == 2 {
                self.union(x, res);
            }
        }
        Ok(res)
    }

    /// The delta rank of the head, when the head is an unfoldable definition.
    #[inline]
    pub fn unfoldable(&mut self, v: u32) -> R<Option<(u64, bool, u32)>> {
        let h = self.head_of(v);
        let hv = self.vals[h as usize];
        if hv.tag != V_CONST {
            return Ok(None);
        }
        if self.kind(hv.a)? != K_DEFN {
            return Ok(None);
        }
        let ci = &self.cinfo[hv.a as usize];
        if ci.nlps != self.ll_len(hv.b) {
            return Ok(None);
        }
        Ok(Some((ci.rank, ci.regular, hv.a)))
    }

    /// One delta step at the head.
    pub fn unfold(&mut self, v: u32) -> R<Option<u32>> {
        let h = self.head_of(v);
        let hv = self.vals[h as usize];
        if hv.tag != V_CONST {
            return Ok(None);
        }
        if self.kind(hv.a)? != K_DEFN {
            return Ok(None);
        }
        let (nlps, lps, val) = {
            let ci = &self.cinfo[hv.a as usize];
            (ci.nlps, ci.lps, ci.val)
        };
        if nlps != self.ll_len(hv.b) {
            return Ok(None);
        }
        if self.sw_red {
            if let Some(&r) = self.red.get(v as usize) {
                if r != 0 {
                    cnt!(self, delta_hit);
                    return Ok(Some(r));
                }
            }
        }
        self.burn()?;
        cnt!(self, delta);
        if unsafe { super::hook::WATCH } {
            let e = self.whist.entry((0, hv.a)).or_insert(0);
            *e += 1;
            let k = *e;
            if (k == 5 || k == 500) && std::env::var("NM_WCONST").map(|w| w == self.cname(hv.a)).unwrap_or(false) {
                let bt = format!("{}", std::backtrace::Backtrace::force_capture());
                for l in bt.lines().filter(|l| l.contains("nm::") && !l.contains("unfold")).take(14) {
                    eprintln!("NWB {}", l.trim());
                }
                eprintln!("NWB --");
            }
        }
        let mut body = hv.unf;
        if body == 0 {
            let inst = self.inst_mk(lps, hv.b);
            let fr = self.fr_root(inst);
            body = self.eval_s::<{ O_DELTA }>(val, fr)?;
            self.vals[h as usize].unf = body;
        }
        let r = self.reapply(body, v)?;
        if self.sw_red {
            if self.red.len() <= v as usize {
                let l = self.vals.len();
                self.red.resize(l, 0);
            }
            self.red[v as usize] = r;
        }
        Ok(Some(r))
    }

    // ------------------------------------------------------------ Nat
    pub fn raw_nat(&self, w: u32) -> Option<Nat> {
        let v = &self.vals[w as usize];
        match v.tag {
            V_NAT => Some(nat::from_u64(v.a as u64)),
            V_BIG => Some(nat::clone(&self.nats[v.a as usize])),
            V_CONST => {
                if v.a == self.p.nat_zero && v.b == 0 {
                    Some(nat::zero())
                } else {
                    None
                }
            }
            _ => None,
        }
    }
    #[inline]
    fn raw_small(&self, w: u32) -> Option<u64> {
        let v = &self.vals[w as usize];
        match v.tag {
            V_NAT => Some(v.a as u64),
            V_CONST if v.a == self.p.nat_zero && v.b == 0 => Some(0),
            _ => None,
        }
    }
    fn bool_const(&mut self, b: bool) -> u32 {
        let c = if b { self.p.bool_true } else { self.p.bool_false };
        self.mk_const(c, 0)
    }
    fn nat_sized(&mut self, n: Nat) -> R<Result<u32, Nat>> {
        if nat::size_bytes_gt(&n, max_nat_size(self.st())) {
            return Err(CheckError::Invalid(code_points(&M_NAT_NUMERAL_TOO_BIG)));
        }
        Ok(Err(n))
    }
    /// The result of a binary operation: `Ok(id)` for a boolean constant, `Err(n)` for a number
    /// the caller interns.  Does not touch the literal table.
    fn nat_op_raw(&mut self, op: usize, a: &Nat, b: &Nat) -> R<Result<u32, Nat>> {
        // order of p.ops: add sub mul pow beq ble div mod gcd land lor xor shl shr
        let mx = max_nat_size(self.st());
        Ok(match op {
            0 => return self.nat_sized(nat::add(a, b)),
            1 => return self.nat_sized(nat::sub(a, b)),
            2 => return self.nat_sized(nat::mul(a, b)),
            3 => {
                if nat::blt(&nat::from_u64(4294967295), b) {
                    return Err(CheckError::Invalid(code_points(&M_NAT_POW_COUNT)));
                }
                if !nat::ble(a, &nat::one()) && !nat::is_zero(b) && nat::size_bytes_gt(a, &nat::div(mx, b)) {
                    return Err(CheckError::Invalid(code_points(&M_NAT_POW_TOO_BIG)));
                }
                Err(nat::pow_nat(a, b))
            }
            4 => Ok(self.bool_const(nat::beq(a, b))),
            5 => Ok(self.bool_const(nat::ble(a, b))),
            6 => Err(nat::div(a, b)),
            7 => Err(nat::modulo(a, b)),
            8 => Err(nat::gcd(a, b)),
            9 => Err(nat::land(a, b)),
            10 => Err(nat::lor(a, b)),
            11 => Err(nat::xor(a, b)),
            12 => {
                if !nat::is_zero(a) {
                    if nat::blt(&nat::from_u64(4294967295), b) {
                        return Err(CheckError::Invalid(code_points(&M_NAT_SHIFT_COUNT)));
                    }
                    let s = nat::add(&nat::add(&nat::size_bytes(a), &nat::shift_right(b, 3)), &nat::one());
                    if nat::blt(mx, &s) {
                        return Err(CheckError::Invalid(code_points(&M_NAT_NUMERAL_TOO_BIG)));
                    }
                }
                Err(nat::shift_left_nat(a, b))
            }
            _ => Err(nat::shift_right_nat(a, b)),
        })
    }
    #[inline]
    fn raw_nat_is_none(&self, w: u32) -> bool {
        let v = &self.vals[w as usize];
        !(v.tag == V_NAT || v.tag == V_BIG || (v.tag == V_CONST && v.a == self.p.nat_zero && v.b == 0))
    }

    /// One unit of a probe's step budget (no-op outside probes).
    #[inline]
    pub fn burn(&mut self) -> R<()> {
        if self.fuel != u64::MAX {
            if self.fuel == 0 {
                self.probe_out = true;
                return Err(internal("probe budget"));
            }
            self.fuel -= 1;
        }
        Ok(())
    }

    /// `reduce_nat` on a possibly open term: the operands are read under a step budget; running out means "no".
    pub fn reduce_nat_probe(&mut self, e: u32) -> R<Option<u32>> {
        if self.fuel != u64::MAX {
            return self.reduce_nat(e);
        }
        self.fuel = self.sw_natopen;
        let r = self.reduce_nat(e);
        self.fuel = u64::MAX;
        match r {
            Err(_) if self.probe_out => {
                self.probe_out = false;
                cnt!(self, probe_out);
                Ok(None)
            }
            r => r,
        }
    }

    /// reduceNat: `Nat.succ` on a literal, the binary operations, the two ByteArray readers.
    pub fn reduce_nat(&mut self, e: u32) -> R<Option<u32>> {
        let v = self.vals[e as usize];
        if v.tag != V_APP || v.nargs > 2 {
            return Ok(None);
        }
        let hv = self.vals[v.head as usize];
        if hv.tag != V_CONST || hv.b != 0 {
            return Ok(None);
        }
        let c = hv.a;
        if v.nargs == 1 {
            if c == self.p.nat_succ {
                if !self.nat_lit_stored()? {
                    return Ok(None);
                }
                let w = self.whnf(v.b)?;
                if let Some(n) = self.raw_small(w) {
                    cnt!(self, natop);
                    return Ok(Some(self.mk_small(n + 1)));
                }
                return Ok(match self.raw_nat(w) {
                    Some(n) => {
                        cnt!(self, natop);
                        Some(self.mk_nat(nat::add(&n, &nat::one())))
                    }
                    None => None,
                });
            }
            if c == self.p.byte_array_size {
                let w = self.whnf(v.b)?;
                let wv = self.vals[w as usize];
                if wv.tag == V_BYTES && self.byte_lit_stored()? {
                    let n = self.blobs[wv.a as usize].len() as u64;
                    return Ok(Some(self.mk_small(n)));
                }
            }
            return Ok(None);
        }
        let op = match self.p.ops.iter().position(|&x| x == c) {
            Some(i) => i,
            None => {
                if c == self.p.byte_array_get {
                    let a = self.sp[v.a as usize];
                    let wa = self.whnf(a)?;
                    let wav = self.vals[wa as usize];
                    if wav.tag != V_BYTES {
                        return Ok(None);
                    }
                    let wb = self.whnf(v.b)?;
                    let i = match self.raw_nat(wb) {
                        Some(i) => i,
                        None => return Ok(None),
                    };
                    if !self.byte_lit_stored()? {
                        return Ok(None);
                    }
                    let bl = &self.blobs[wav.a as usize];
                    let x = match nat::to_u64(&i) {
                        Some(k) if (k as usize) < bl.len() => bl[k as usize] as u64,
                        _ => 0,
                    };
                    return Ok(Some(self.mk_small(x)));
                }
                return Ok(None);
            }
        };
        if !self.nat_lit_stored()? {
            return Ok(None);
        }
        let a = self.sp[v.a as usize];
        let wa = self.whnf(a)?;
        if self.raw_nat_is_none(wa) {
            return Ok(None);
        }
        let wb = self.whnf(v.b)?;
        if self.raw_nat_is_none(wb) {
            return Ok(None);
        }
        cnt!(self, natop);
        if let (Some(x), Some(y)) = (self.raw_small(wa), self.raw_small(wb)) {
            let r = match op {
                0 => Some(x + y),
                1 => Some(x.saturating_sub(y)),
                2 => Some(x * y),
                6 => Some(if y == 0 { 0 } else { x / y }),
                7 => Some(if y == 0 { x } else { x % y }),
                9 => Some(x & y),
                10 => Some(x | y),
                11 => Some(x ^ y),
                13 => Some(if y >= 64 { 0 } else { x >> y }),
                _ => None,
            };
            if let Some(r) = r {
                return Ok(Some(self.mk_small(r)));
            }
            if op == 4 {
                return Ok(Some(self.bool_const(x == y)));
            }
            if op == 5 {
                return Ok(Some(self.bool_const(x <= y)));
            }
        }
        let i0 = super::hook::instr_now();
        // big operands are borrowed, not copied: the literal table is detached for the duration
        // of the operation and new literals are appended to it afterwards
        let (ta, tb) = (self.vals[wa as usize], self.vals[wb as usize]);
        let s1 = if ta.tag == V_BIG { None } else { self.raw_nat(wa) };
        let s2 = if tb.tag == V_BIG { None } else { self.raw_nat(wb) };
        let held = std::mem::take(&mut self.nats);
        let n1: &Nat = match &s1 { Some(x) => x, None => &held[ta.a as usize] };
        let n2: &Nat = match &s2 { Some(x) => x, None => &held[tb.a as usize] };
        let (l1, l2) = (n1.limbs.len(), n2.limbs.len());
        let r = self.nat_op_raw(op, n1, n2);
        debug_assert!(self.nats.is_empty());
        self.nats = held;
        let r = match r {
            Ok(Ok(v)) => Ok(v),
            Ok(Err(n)) => Ok(self.mk_nat(n)),
            Err(e) => Err(e),
        };
        let di = super::hook::instr_now() - i0;
        self.c.i_natbig += di;
        cnt!(self, n_natbig);
        cnt!(self, n_natopk[op & 15]);
        self.c.i_natopk[op & 15] += di;
        let ml = l1.max(l2) as u64;
        if ml > self.c.l_natopk[op & 15] {
            self.c.l_natopk[op & 15] = ml;
        }
        Ok(Some(r?))
    }

    // ------------------------------------------------------------ projections
    fn utf8(cps: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(cps.len());
        for &c in cps {
            if c < 0x80 {
                out.push(c);
            } else if c < 0x800 {
                out.push(0xC0 | (c >> 6));
                out.push(0x80 | (c & 0x3F));
            } else if c < 0x10000 {
                out.push(0xE0 | (c >> 12));
                out.push(0x80 | ((c >> 6) & 0x3F));
                out.push(0x80 | (c & 0x3F));
            } else {
                out.push(0xF0 | (c >> 18));
                out.push(0x80 | ((c >> 12) & 0x3F));
                out.push(0x80 | ((c >> 6) & 0x3F));
                out.push(0x80 | (c & 0x3F));
            }
        }
        out
    }
    fn lit_list(&mut self, elem_ty: u32, of_nat: u32, xs: &[u32]) -> R<u32> {
        let p = self.p.clone();
        let l0 = self.ll_levels(&[0]);
        let et = self.mk_const(elem_ty, 0);
        let nil = self.mk_const(p.list_nil, l0);
        let mut acc = self.mk_app(nil, &[et]);
        let cons = self.mk_const(p.list_cons, l0);
        let cons1 = self.mk_app(cons, &[et]);
        let ofnat = self.mk_const(of_nat, 0);
        for &b in xs.iter().rev() {
            let lit = self.mk_small(b as u64);
            let x = self.mk_app(ofnat, &[lit]);
            let c2 = self.mk_app(cons1, &[x]);
            acc = self.mk_app(c2, &[acc]);
        }
        Ok(acc)
    }
    /// `Array.mk.{0} UInt8 [UInt8.ofNat b, ...]`
    fn byte_lit_data(&mut self, blob: u32) -> R<u32> {
        let p = self.p.clone();
        let bytes = self.blobs[blob as usize].clone();
        let l = self.lit_list(p.uint8, p.uint8_of_nat, &bytes)?;
        let l0 = self.ll_levels(&[0]);
        let u8t = self.mk_const(p.uint8, 0);
        let mk = self.mk_const(p.array_mk, l0);
        let mk1 = self.mk_app(mk, &[u8t]);
        Ok(self.mk_app(mk1, &[l]))
    }
    /// `String.ofList [Char.ofNat c, ...]`
    pub fn str_lit_of_list(&mut self, blob: u32) -> R<u32> {
        let p = self.p.clone();
        let cps = self.blobs[blob as usize].clone();
        let l = self.lit_list(p.char_, p.char_of_nat, &cps)?;
        let of = self.mk_const(p.string_of_list, 0);
        Ok(self.mk_app(of, &[l]))
    }

    /// reduceProjCore on a reduced subject.
    pub fn reduce_proj_core(&mut self, s: u32, i: u32, c: u32) -> R<Option<u32>> {
        let cv = self.vals[c as usize];
        if cv.tag == V_STR {
            if s == self.p.string && i == 0 && self.str_lit_stored()? && self.str_table_ok()? {
                let bytes = Self::utf8(&self.blobs[cv.a as usize]);
                let b = self.blob_mk(true, bytes);
                return Ok(Some(self.intern(V_BYTES, b, 0, 0)));
            }
            return Ok(None);
        }
        if cv.tag == V_BYTES {
            if s == self.p.byte_array && i == 0 && self.byte_lit_stored()? && self.byte_table_ok()? {
                return Ok(Some(self.byte_lit_data(cv.a)?));
            }
            return Ok(None);
        }
        if cv.tag != V_APP && cv.tag != V_CONST {
            return Ok(None);
        }
        let h = self.head_of(c);
        let hv = self.vals[h as usize];
        if hv.tag != V_CONST {
            return Ok(None);
        }
        if !self.tbl(s)? {
            return Ok(None);
        }
        let (tc, np, nf, tlps) = {
            let t = self.cinfo[s as usize].tbl.as_ref().unwrap();
            (t.ctor, t.np, t.nf, t.lps)
        };
        let na = self.nargs(c);
        if hv.a != tc || i >= nf || na != np + nf || self.ll_len(hv.b) != self.ll_len(tlps) {
            return Ok(None);
        }
        // projCert: the constructor's stored type has the spine's arity
        if self.kind(tc)? != K_CTOR || self.cinfo[tc as usize].pi_arity < na {
            return Ok(None);
        }
        Ok(Some(self.arg_at(c, np + i)))
    }

    // ------------------------------------------------------------ iota
    /// The syntactic head constant of a value (through an unevaluated application spine).
    pub fn syn_head_const(&self, v: u32) -> Option<(u32, u32)> {
        let x = &self.vals[v as usize];
        match x.tag {
            V_CONST => Some((x.a, x.b)),
            V_APP => {
                let h = &self.vals[x.head as usize];
                if h.tag == V_CONST {
                    Some((h.a, h.b))
                } else {
                    None
                }
            }
            V_THUNK => {
                let mut n = x.a;
                while self.nd[n as usize].tag == N_APP {
                    n = self.nd[n as usize].a;
                }
                if self.nd[n as usize].tag == N_CONST {
                    Some((self.nd[n as usize].a, NONE32))
                } else {
                    None
                }
            }
            _ => None,
        }
    }
    /// Force a thunk whose syntactic head is a constructor (no reduction can happen).
    pub fn peek_ctor(&mut self, v: u32) -> R<u32> {
        if self.tag(v) == V_THUNK {
            if let Some((c, _)) = self.syn_head_const(v) {
                if self.kind(c)? == K_CTOR {
                    return self.whnf_core(v, true);
                }
            }
        }
        Ok(v)
    }
    pub fn is_ctor_app(&mut self, v: u32) -> R<bool> {
        let h = self.head_of(v);
        let hv = self.vals[h as usize];
        Ok(hv.tag == V_CONST && self.kind(hv.a)? == K_CTOR)
    }
    fn is_nat_succ_app(&self, v: u32) -> bool {
        let x = &self.vals[v as usize];
        if x.tag != V_APP || x.nargs != 1 {
            return false;
        }
        let h = &self.vals[x.head as usize];
        h.tag == V_CONST && h.a == self.p.nat_succ && h.b == 0
    }
    fn rules_never_zero(&mut self, rec: u32) -> R<bool> {
        let r0 = match self.cinfo[rec as usize].rules.first() {
            Some(r) => *r,
            None => return Ok(false),
        };
        if self.kind(r0.ctor)? != K_CTOR {
            return Ok(false);
        }
        let t = self.cinfo[r0.ctor as usize].induct;
        if self.kind(t)? != K_IND {
            return Ok(false);
        }
        Ok(self.cinfo[t as usize].never_zero)
    }
    fn major_is_proof(&mut self, rec: u32, m: u32) -> R<bool> {
        if self.rules_never_zero(rec)? {
            return Ok(false);
        }
        match self.fast_class(m)? {
            2 => return Ok(false),
            1 => return Ok(true),
            _ => {}
        }
        self.is_proof(m)
    }

    /// The stuck-major rescues (K, structure eta).
    fn major_to_ctor(&mut self, rec: u32, major: u32) -> R<u32> {
        let major = self.peek_ctor(major)?;
        if self.is_ctor_app(major)? {
            return Ok(major);
        }
        let (isk, nrules) = {
            let ci = &self.cinfo[rec as usize];
            (ci.isk, ci.rules.len())
        };
        if nrules != 1 {
            return Ok(major);
        }
        let rl = self.cinfo[rec as usize].rules[0];
        if self.kind(rl.ctor)? != K_CTOR {
            return Ok(major);
        }
        let (cnp, t, clps, cnlps) = {
            let ci = &self.cinfo[rl.ctor as usize];
            (ci.cnp, ci.induct, ci.lps, ci.nlps)
        };
        if self.kind(t)? != K_IND {
            return Ok(major);
        }
        let (tlps, tnlps, teta) = {
            let ci = &self.cinfo[t as usize];
            (ci.lps, ci.nlps, ci.eta)
        };
        if isk {
            let r = self.infer_val_p(major);
            let tm = match self.soft(r)? {
                Some(t) => t,
                None => return Ok(major),
            };
            if self.sw_proved && self.tag(tm) == V_LAMTY {
                self.pv[PV_RESCUE_LT] += 1;
                return Ok(major);
            }
            let tmaj = self.whnf(tm)?;
            let h = self.head_of(tmaj);
            let hv = self.vals[h as usize];
            if hv.tag != V_CONST || hv.a != t || cnlps != self.ll_len(hv.b) {
                return Ok(major);
            }
            if cnp > self.nargs(tmaj) {
                return Ok(major);
            }
            let args = self.args_of(tmaj);
            let c = self.mk_const(rl.ctor, hv.b);
            let fab = self.apply_all(c, &args[0..cnp as usize])?;
            if self.sw_kty {
                // the official kernel's check: the fabricated constructor's type against the major's
                let tf = self.infer_val_p(fab)?;
                if !self.conv_ty(tmaj, tf)? {
                    return Ok(major);
                }
            }
            // the model's check: the major is a proof
            if !self.is_proof(major)? {
                return Ok(major);
            }
            cnt!(self, iota_k);
            return Ok(fab);
        }
        // structure eta rescue
        if !teta || !self.tbl(t)? {
            return Ok(major);
        }
        let (tc, np, nf) = {
            let tb = self.cinfo[t as usize].tbl.as_ref().unwrap();
            (tb.ctor, tb.np, tb.nf)
        };
        if tc != rl.ctor || clps != tlps {
            return Ok(major);
        }
        let r = self.infer_val_p(major);
        let tm = match self.soft(r)? {
            Some(t) => t,
            None => return Ok(major),
        };
        if self.sw_proved && self.tag(tm) == V_LAMTY {
            self.pv[PV_RESCUE_LT] += 1;
            return Ok(major);
        }
        let tmaj = self.whnf(tm)?;
        let h = self.head_of(tmaj);
        let hv = self.vals[h as usize];
        if hv.tag != V_CONST || hv.a != t || self.nargs(tmaj) != np || self.ll_len(hv.b) != tnlps {
            return Ok(major);
        }
        let args = self.args_of(tmaj);
        let c = self.mk_const(tc, hv.b);
        let mut fab = self.apply_all(c, &args)?;
        for j in 0..nf {
            let pj = self.intern(V_PROJ, t, major, j);
            fab = self.mk_app(fab, &[pj]);
        }
        cnt!(self, iota_eta);
        Ok(fab)
    }

    fn lit_to_ctor(&mut self, v: u32) -> R<u32> {
        let x = self.vals[v as usize];
        if x.tag != V_NAT && x.tag != V_BIG {
            return Ok(v);
        }
        if !self.nat_lit_stored()? {
            return Ok(v);
        }
        let p = self.p.clone();
        if x.tag == V_NAT {
            if x.a == 0 {
                return Ok(self.mk_const(p.nat_zero, 0));
            }
            let s = self.mk_const(p.nat_succ, 0);
            let n = self.intern(V_NAT, x.a - 1, 0, 0);
            return Ok(self.mk_app(s, &[n]));
        }
        let n = nat::pred(&self.nats[x.a as usize]);
        let s = self.mk_const(p.nat_succ, 0);
        let n = self.mk_nat(n);
        Ok(self.mk_app(s, &[n]))
    }

    fn prepare_major(&mut self, rec: u32, major: u32) -> R<u32> {
        if self.cinfo[rec as usize].isk {
            return self.major_to_ctor(rec, major);
        }
        let me = self.major_to_ctor(rec, major)?;
        if self.is_ctor_app(me)? && !self.is_nat_succ_app(me) {
            return Ok(me);
        }
        if self.major_is_proof(rec, me)? {
            return Ok(me);
        }
        self.tdepth += 1;
        if self.sw_trace > 0 {
            eprintln!("NMT{:w$}major {}", "", self.show(me, self.sw_trace), w = self.tdepth);
        }
        let m0 = self.whnf(me);
        self.tdepth -= 1;
        let m0 = m0?;
        let m1 = self.lit_to_ctor(m0)?;
        self.major_to_ctor(rec, m1)
    }

    /// The sort a family's stored type reaches at the levels `us`, by head normalisation.
    pub fn former_sort_walk(&mut self, t: u32, us: u32) -> R<Option<u32>> {
        let (ty, lps, n) = {
            let ci = &self.cinfo[t as usize];
            (ci.ty, ci.lps, ci.nparams + ci.nidx)
        };
        let inst = self.inst_mk(lps, us);
        let fr = self.fr_root(inst);
        let mut cur = self.eval(ty, fr)?;
        for _ in 0..n {
            let w = self.whnf(cur)?;
            let wt = self.tag(w);
            if wt != V_PI && wt != V_LAMTY {
                return Ok(None);
            }
            let d = self.pi_dom(w)?;
            let x = self.fresh(self.vd(w), d);
            cur = self.pi_cod(w, x)?;
        }
        let w = self.whnf(cur)?;
        if self.tag(w) == V_SORT {
            Ok(Some(self.vals[w as usize].a))
        } else {
            Ok(None)
        }
    }
    pub fn former_never_zero_at(&mut self, t: u32, us: u32) -> R<bool> {
        let (rs, lps) = {
            let ci = &self.cinfo[t as usize];
            (ci.res_sort, ci.lps)
        };
        if rs != NONE32 {
            let inst = self.inst_mk(lps, us);
            let l = self.linst(rs, inst);
            return Ok(self.zeroness(l).is_none());
        }
        match self.former_sort_walk(t, us)? {
            Some(s) => Ok(self.zeroness(s).is_none()),
            None => Ok(false),
        }
    }

    /// iotaCaseAt: does this fire need the case-3 certificates?
    fn iota_case3(&mut self, isk: bool, induct: u32, us: u32) -> R<bool> {
        if isk {
            return Ok(false);
        }
        if self.kind(induct)? != K_IND {
            return Ok(true);
        }
        let (nz, nl) = {
            let ci = &self.cinfo[induct as usize];
            (ci.never_zero, ci.nlps)
        };
        let n = self.ll_len(us);
        if nz && nl == n {
            return Ok(false);
        }
        if nl == n {
            Ok(!self.former_never_zero_at(induct, us)?)
        } else {
            Ok(true)
        }
    }

    /// One iota step on a spine whose head is a recursor (over-application included).
    pub fn iota(&mut self, v: u32) -> R<Option<u32>> {
        super::dep!(self, 3);
        let h = self.head_of(v);
        let hv = self.vals[h as usize];
        let rec = hv.a;
        self.burn()?;
        if unsafe { super::hook::WATCH } {
            *self.whist.entry((1, rec)).or_insert(0) += 1;
        }
        let (mi, rp, isk, nlps, lps, ar) = {
            let ci = &self.cinfo[rec as usize];
            (ci.mi, ci.rp, ci.isk, ci.nlps, ci.lps, ci.pi_arity)
        };
        let na = self.nargs(v);
        if na < mi + 1 || self.ll_len(hv.b) != nlps || ar < mi + 1 {
            return Ok(None);
        }
        let all = self.args_of(v);
        let args = &all[0..(mi + 1) as usize];
        let major0 = args[mi as usize];
        let major = self.prepare_major(rec, major0)?;
        let mh = self.head_of(major);
        let mhv = self.vals[mh as usize];
        if mhv.tag != V_CONST || self.kind(mhv.a)? != K_CTOR {
            return Ok(None);
        }
        let cj = mhv.a;
        let (cnp, induct, cjlps, cjty) = {
            let ci = &self.cinfo[cj as usize];
            (ci.cnp, ci.induct, ci.lps, ci.ty)
        };
        let rl = match self.cinfo[rec as usize].rules.iter().find(|r| r.ctor == cj) {
            Some(r) => *r,
            None => return Ok(None),
        };
        if rl.body == 0 {
            return Ok(None);
        }
        let margs = self.args_of(major);
        if margs.len() as u32 != cnp + rl.nfields {
            return Ok(None);
        }
        let inst = self.inst_mk(lps, hv.b);
        if self.sw_iota {
            let cmp_lvls: u32 = match rl.fire {
                0 => {
                    let names = self.ll_vec(cjlps);
                    let mut xs = Vec::with_capacity(names.len());
                    for &p in names.iter() {
                        let pl = self.lv_mk(L_PARAM, p, 0);
                        xs.push(self.linst(pl, inst));
                    }
                    self.ll_levels(&xs)
                }
                _ => self.lsinst(rl.lvls, inst),
            };
            if self.iota_case3(isk, induct, cmp_lvls)? {
                cnt!(self, iota_cert);
                if !self.lvs_eq(mhv.b, cmp_lvls) {
                    return Ok(None);
                }
                if rl.fire == 1 {
                    if rl.pin_len != cnp {
                        return Ok(None);
                    }
                    for k in 0..cnp as usize {
                        let pn = self.pin_pool[rl.pin_off as usize + k];
                        let fr = self.fr_build(inst, &args[0..rp as usize], self.nmask.g(pn as usize), self.lp(pn))?;
                        let pv = self.eval(pn, fr)?;
                        if !self.conv(margs[k], pv)? {
                            return Ok(None);
                        }
                    }
                } else {
                    if (cnp as usize) > args.len() {
                        return Ok(None);
                    }
                    for k in 0..cnp as usize {
                        if !self.conv(margs[k], args[k])? {
                            return Ok(None);
                        }
                    }
                }
                // iotaCertsFull: every constructor argument at the full grade against its domain
                let cinst = self.inst_mk(cjlps, mhv.b);
                let cfr = self.fr_root(cinst);
                let mut ct = self.eval(cjty, cfr)?;
                for &a in margs.iter() {
                    let tg = self.tag(ct);
                    if tg != V_PI && tg != V_LAMTY {
                        return Ok(None);
                    }
                    let r = self.infer_val_full(a);
                    let ta = match self.soft(r)? {
                        Some(t) => t,
                        None => return Ok(None),
                    };
                    let d = self.pi_dom(ct)?;
                    if !self.check_ty(self.vd(a), ta, d)? {
                        return Ok(None);
                    }
                    ct = self.pi_cod(ct, a)?;
                }
                if mi != rp {
                    let ct = self.whnf_core(ct, true)?;
                    let rargs = self.args_of(ct);
                    let idx = &args[rp as usize..mi as usize];
                    if rargs.len() < cnp as usize || rargs.len() - cnp as usize != idx.len() {
                        return Ok(None);
                    }
                    for (k, &ix) in idx.iter().enumerate() {
                        if !self.conv(rargs[cnp as usize + k], ix)? {
                            return Ok(None);
                        }
                    }
                }
            }
        }
        // the reduct: the rule body under (leading rP arguments ++ fields)
        cnt!(self, iota);
        let mut vs: Vec<u32> = Vec::with_capacity(rp as usize + rl.nfields as usize);
        vs.extend_from_slice(&args[0..rp as usize]);
        vs.extend_from_slice(&margs[cnp as usize..]);
        let fr = self.fr_build(inst, &vs, self.nmask.g(rl.body as usize), self.lp(rl.body))?;
        let mut r = self.eval_s::<{ O_IOTA }>(rl.body, fr)?;
        if na > mi + 1 {
            r = self.apply_all(r, &all[(mi + 1) as usize..])?;
        }
        Ok(Some(r))
    }
}
