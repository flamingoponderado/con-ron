//! nm conversion as proved (PROOF-ARCH section 14): `cv(a, b, ty)` with an optional type VALUE
//! (`0` = none) in place of the flags `ST` / `UP` / `TY`.  Switch `NM_PROVED` (`sw_cp`).
//! The rules that are not in the proved machine are behind the bits of `NM_XR` (`XR_*`).
use super::tc::*;
use super::*;

pub const XR_UNIT: u32 = 1; // unit-like eta (S8)
pub const XR_RECETA: u32 = 2; // recursor eta (S6)
pub const XR_PSETA: u32 = 4; // structure eta against a partially applied constructor
pub const XR_PROBE: u32 = 8; // Nat probes on open terms, the same-head attempt at abbreviations, `eagerReduce`
pub const XR_SAME: u32 = 16; // closure congruence (`same_closure`)
pub const XR_UF: u32 = 32; // union-find over untyped verdicts on closed values
pub const XR_GUARD: u32 = 64; // projection out of a structure that may be a Prop
pub const XR_SPLAZY: u32 = 128; // the telescope walk of a spine stops at the last differing pair
pub const XR_SPTEL: u32 = 512; // the spine's type is walked as a telescope (same values, fewer closures)
pub const XR_PFILTER: u32 = 1024; // `is_proof`: the cheap grade may answer "not a proof" before the full rows are made
pub const XR_ABBREV: u32 = 2048; // round 8: the same-head attempt at abbreviations under a budget (was part of bit 8)
pub const XR_EAGER: u32 = 4096; // round 8: `eagerReduce` (was part of bit 8)
pub const XR_SPF: u32 = 8192; // round 8: the memo of failed same-head attempts
pub const XR_PGATE: u32 = 16384; // round 8: the probe of an open side only against a literal (round 6); 0 = as proved, every open side
pub const XR_OLDETA: u32 = 32768; // round 8: round 6's recursor eta / partial structure eta / unit eta; 0 = as proved (extMore, unitRule)
pub const XR_UPRE: u32 = 65536; // round 9: the cheap pre-test of the untyped unit rule (PROOF-ARCH 18.4)
pub const XR_TYNP: u32 = 256; // no `is_proof` at a query both of whose sides are types by their tag

#[inline]
fn ta_app(ta: u8, tb: u8) -> bool {
    ta == V_APP && tb == V_APP
}

impl Nm {
    #[inline]
    fn pkey(a: u32, b: u32) -> u64 {
        if a < b {
            ((a as u64) << 32) | b as u64
        } else {
            ((b as u64) << 32) | a as u64
        }
    }
    /// The pair caches (`neg` = the negative one).  An untyped "yes" holds at every type, a
    /// typed one only at that type; a "no" at a type is also a "no" without one.
    /// `NM_PAIR2=1` (round 9): every verdict is kept (a pair with verdicts at several types
    /// gets a pair number: entry = number | 2^31, the first verdict in `pd`, the others in `px`
    /// keyed (number, type)); 0 = round 7: one verdict a pair, a typed one overwritten by a
    /// verdict at another type (exponential on `discarded-argument` with the origin congruence).
    #[inline]
    fn pair_hit(&mut self, neg: bool, key: u64, ty: u32) -> bool {
        let p = if neg { self.neg.get(key) } else { self.pos.get(key) };
        if p == 0 {
            return false;
        }
        let t1 = ty.wrapping_add(1);
        if p >> 31 == 0 {
            return if neg { ty == 0 || p == t1 } else { p == 1 || p == t1 };
        }
        // several typed verdicts: `pd[q]` holds the first, `px` the others
        let q = p & 0x7fff_ffff;
        let c = self.pd[q as usize];
        if neg {
            ty == 0 || c == t1 || self.px.get(((q as u64) << 32) | t1 as u64) != 0
        } else {
            c == 1 || c == t1 || (ty != 0 && self.px.get(((q as u64) << 32) | t1 as u64) != 0)
        }
    }
    fn pair_store(&mut self, neg: bool, key: u64, ty: u32) {
        let t1 = ty.wrapping_add(1);
        let p = if neg { self.neg.get(key) } else { self.pos.get(key) };
        if !self.sw_pair2 {
            if neg {
                if ty != 0 || p == 0 {
                    self.neg.put(key, t1);
                }
            } else if p != 1 {
                self.pos.put(key, t1);
            }
            return;
        }
        if p == 0 {
            if neg {
                self.neg.put(key, t1);
            } else {
                self.pos.put(key, t1);
            }
            return;
        }
        let (q, c) = if p >> 31 == 0 { (0, p) } else { (p & 0x7fff_ffff, self.pd[(p & 0x7fff_ffff) as usize]) };
        if c == t1 {
            return;
        }
        if neg {
            if ty == 0 {
                return; // any "no" answers an untyped query
            }
            if c == 1 {
                // an untyped "no" is implied by the typed one that replaces it
                if q == 0 {
                    self.neg.put(key, t1);
                } else {
                    self.pd[q as usize] = t1;
                }
                return;
            }
        } else {
            if c == 1 {
                return;
            }
            if ty == 0 {
                // an untyped "yes" holds at every type
                if q == 0 {
                    self.pos.put(key, 1);
                } else {
                    self.pd[q as usize] = 1;
                }
                return;
            }
        }
        let q = if q == 0 {
            if self.pd.is_empty() {
                self.pd.push(0);
            }
            let q = self.pd.len() as u32;
            self.pd.push(c);
            if neg {
                self.neg.put(key, q | 0x8000_0000);
            } else {
                self.pos.put(key, q | 0x8000_0000);
            }
            q
        } else {
            q
        };
        self.px.put(((q as u64) << 32) | t1 as u64, 1);
    }
    /// `convT`: `ty` is the type both sides are known to lie in, or 0.
    pub fn cv(&mut self, a: u32, b: u32, ty: u32) -> R<bool> {
        super::dep!(self, 5);
        if a == b {
            return Ok(true);
        }
        cnt!(self, conv_calls);
        if self.sw_uf != 0 && self.find(a) == self.find(b) {
            cnt!(self, conv_uf);
            self.pv[PV_X_UF] += 1;
            return Ok(true);
        }
        // pair caches: an untyped verdict (stored 1) holds at every type, a typed one (stored
        // type id + 1) only at that type; one entry per pair
        let key = Self::pkey(a, b);
        if self.pair_hit(false, key, ty) {
            cnt!(self, conv_pos);
            return Ok(true);
        }
        if self.sw_neg && !self.eager && self.pair_hit(true, key, ty) {
            cnt!(self, conv_neg);
            return Ok(false);
        }
        if self.sw_trace > 0 {
            eprintln!("NMT{:w$}cv ty={} {}  =?=  {}", "", ty, self.show(a, self.sw_trace), self.show(b, self.sw_trace), w = self.tdepth);
            self.tdepth += 1;
        }
        self.cc_hit = false;
        let r = self.cv_main(a, b, ty);
        if self.sw_trace > 0 {
            self.tdepth -= 1;
            eprintln!("NMT{:w$}-> {:?}", "", r.as_ref().ok(), w = self.tdepth);
        }
        let r = r?;
        // closure congruence as proved is an UNCONDITIONAL verdict: its entry is untyped
        let ty = if self.cc_hit { 0 } else { ty };
        self.cc_hit = false;
        if self.tag(a) == V_LAMTY || self.tag(b) == V_LAMTY {
            return Ok(r);
        }
        if r {
            cnt!(self, conv_true);
            self.pair_store(false, key, ty);
            if self.sw_uf == 1 && ty == 0 && self.vals[a as usize].vd == 0 && self.vals[b as usize].vd == 0 {
                self.union(a, b);
            }
        } else {
            cnt!(self, conv_false);
            if !self.eager {
                self.pair_store(true, key, ty);
            }
        }
        Ok(r)
    }
    fn cv_main(&mut self, a: u32, b: u32, ty: u32) -> R<bool> {
        let (ta, tb) = (self.tag(a), self.tag(b));
        if ta == V_LAMTY || tb == V_LAMTY {
            return self.conv_lamty(a, b);
        }
        if self.sw_xr & XR_SAME != 0 && self.same_closure_b(a, b)? {
            self.cc_hit = self.sw_samep;
            cnt!(self, conv_quick);
            return Ok(true);
        }
        // one-sided proof irrelevance on the unreduced left side, in every mode
        let skip = self.sw_xr & XR_TYNP != 0 && (ta == V_SORT || ta == V_PI) && (tb == V_SORT || tb == V_PI);
        if !skip && self.is_proof(a)? {
            return Ok(true);
        }
        let a1 = self.whnf_core(a, true)?;
        let b1 = self.whnf_core(b, true)?;
        if a1 == b1 || (self.sw_uf != 0 && (a1 != a || b1 != b) && self.find(a1) == self.find(b1)) {
            cnt!(self, conv_quick);
            return Ok(true);
        }
        self.cv_lazy(a1, b1, ty)
    }
    /// Closure congruence; the origin form (two evaluated applications, PROOF-ARCH 18.5) runs
    /// under the step budget `NM_ORGB` when no budget is running (out of budget = the rule
    /// does not apply; 0 = no budget, the rule as stated in 18.5).
    fn same_closure_b(&mut self, a: u32, b: u32) -> R<bool> {
        if self.sw_samep && self.sw_orgb != 0 && self.fuel == u64::MAX {
            // cheap refusals first (no budget is set up for them)
            let (x, y) = (self.vals[a as usize], self.vals[b as usize]);
            if x.tag != y.tag {
                return Ok(false);
            }
            match x.tag {
                V_THUNK | V_LAM | V_PI => {
                    if x.a != y.a {
                        return Ok(false);
                    }
                }
                V_APP => {
                    let oa = self.org.get(a as usize).copied().unwrap_or(0);
                    let ob = self.org.get(b as usize).copied().unwrap_or(0);
                    if oa == 0 || ob == 0 || oa as u32 != ob as u32 {
                        return Ok(false);
                    }
                }
                _ => return Ok(false),
            }
            self.fuel = self.sw_orgb;
            let r = self.same_closure(a, b);
            self.fuel = u64::MAX;
            return match r {
                Err(_) if self.probe_out => {
                    self.probe_out = false;
                    self.pv[52] += 1;
                    Ok(false)
                }
                r => r,
            };
        }
        self.same_closure(a, b)
    }
    /// `convPi`: domains, then codomains at one fresh variable; untyped.
    fn cv_pi(&mut self, a: u32, b: u32) -> R<bool> {
        let da = self.pi_dom(a)?;
        let db = self.pi_dom(b)?;
        if !self.cv(da, db, 0)? {
            return Ok(false);
        }
        cnt!(self, binders);
        let x = self.fresh(self.vd(a).max(self.vd(b)), db);
        let ca = self.pi_cod(a, x)?;
        let cb = self.pi_cod(b, x)?;
        self.cv(ca, cb, 0)
    }
    /// `lamRule`: typed = `extRule` (lambda congruence and eta at once); untyped = `convUM`.
    fn lam_rule(&mut self, a: u32, b: u32, ty: u32) -> R<bool> {
        if ty == 0 {
            self.pv[PV_CONVU] += 1;
            return self.conv_u(a, b);
        }
        self.pv[PV_EXT] += 1;
        let w = if self.tag(ty) == V_PI { ty } else { self.whnf(ty)? };
        if self.tag(w) != V_PI {
            return Err(CheckError::Invalid(code_points(&crate::arena::core::M_FN)));
        }
        let d = self.pi_dom(w)?;
        cnt!(self, binders);
        let x = self.fresh(self.vd(a).max(self.vd(b)).max(self.vd(ty)), d);
        let a2 = self.apply(a, x)?;
        let b2 = self.apply(b, x)?;
        let c = self.pi_cod(w, x)?;
        self.cv(a2, b2, c)
    }
    /// `convUStep`: an untyped comparison that met a lambda.
    pub fn conv_u(&mut self, a: u32, b: u32) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        let (ta, tb) = if self.cu_full { (self.infer_val_full(a)?, self.infer_val_full(b)?) } else { (self.infer_val(a)?, self.infer_val(b)?) };
        let (la, lb) = (self.tag(ta) == V_LAMTY, self.tag(tb) == V_LAMTY);
        if !la {
            if ta != tb && !self.check_ty(self.vd(b), tb, ta)? {
                return Ok(false);
            }
            return self.cv(a, b, ta);
        }
        if !lb {
            if !self.check_lam(self.vd(a), ta, tb)? {
                return Ok(false);
            }
            return self.cv(a, b, tb);
        }
        // both are (equal to) lambda closures: `lamsRule` on the closures the types name
        let (xa, xb) = (self.vals[ta as usize], self.vals[tb as usize]);
        let (na, nb) = (self.nd[xa.a as usize], self.nd[xb.a as usize]);
        let da = self.eval(na.a, xa.b)?;
        let db = self.eval(nb.a, xb.b)?;
        if !self.cv(da, db, 0)? {
            return Ok(false);
        }
        cnt!(self, binders);
        let x = self.fresh(xa.vd.max(xb.vd), db);
        let fa = self.open(na.b, xa.b, x)?;
        let fb = self.open(nb.b, xb.b, x)?;
        let ba = self.eval(na.b, fa)?;
        let bb = self.eval(nb.b, fb)?;
        self.conv_u(ba, bb)
    }
    /// `headOk`.
    fn head_ok(&mut self, ha: u32, hb: u32) -> R<bool> {
        if ha == hb {
            return Ok(true);
        }
        let (va, vb) = (self.vals[ha as usize], self.vals[hb as usize]);
        if va.tag == V_CONST && vb.tag == V_CONST {
            Ok(va.a == vb.a && self.lvs_eq(va.b, vb.b))
        } else if va.tag == V_PROJ && vb.tag == V_PROJ && va.head == vb.head && va.a == vb.a {
            self.cv(va.b, vb.b, 0)
        } else {
            Ok(false)
        }
    }
    /// `appRule`: same-head spines; the arguments left to right, each pair at the domain of
    /// the head's type walked along the first spine's arguments (`spineT`); untyped where the
    /// type is no Pi or the head has no type value (`convArgs`).
    pub fn app_rule(&mut self, a: u32, b: u32) -> R<bool> {
        let (xa, xb) = (self.vals[a as usize], self.vals[b as usize]);
        if xa.tag != V_APP || xb.tag != V_APP || xa.nargs != xb.nargs {
            return Ok(false);
        }
        if !self.head_ok(xa.head, xb.head)? {
            return Ok(false);
        }
        let n = xa.nargs as usize;
        let (oa, ob) = (xa.a as usize, xb.a as usize);
        // XR_SPLAZY: the walk is needed only up to the last pair that differs
        let mut last = n;
        if self.sw_xr & XR_SPLAZY != 0 {
            while last > 0 && self.sp[oa + last - 1] == self.sp[ob + last - 1] {
                last -= 1;
            }
            if last == 0 {
                return Ok(true);
            }
        }
        self.pv[PV_SPINE] += 1;
        let mut t = if self.sw_pjio && !self.cheap && self.tag(xa.head) == V_PROJ {
            // PROOF-ARCH 20.4 (`headTyS`): the cheap type of a projection head
            self.cheap = true;
            let r = self.infer_val_io(xa.head);
            self.cheap = false;
            r?
        } else {
            self.infer_val(xa.head)?
        };
        let mut typed = self.tag(t) != V_LAMTY;
        // the head's type is walked as a telescope (Pi node, frame, pending arguments), as
        // `infer_app` does: a domain value is made only for a pair that differs, and no Pi
        // closure per argument; the values are those of the step rule (PO-35)
        let teln = self.sw_tel && self.sw_trim && self.sw_xr & XR_SPTEL != 0;
        let mut pbuf = [0u32; 16];
        let mut pk = 0usize;
        let mut tel = false;
        let (mut pn, mut pf) = (0u32, 0u32);
        for k in 0..last {
            let (p, q) = (self.sp[oa + k], self.sp[ob + k]);
            if tel {
                let x = self.nd[pn as usize];
                if x.tag != N_PI || self.nmask.g(x.b as usize) & OVF != 0 || pk >= 16 {
                    t = self.eval_n(pn, pf, &pbuf[..pk])?;
                    tel = false;
                }
            }
            if typed && !tel {
                let w = if self.tag(t) == V_PI { t } else { self.whnf(t)? };
                if self.tag(w) == V_PI {
                    let wv = self.vals[w as usize];
                    if teln && self.nmask.g(wv.a as usize) & OVF == 0 && self.nmask.g(self.nd[wv.a as usize].b as usize) & OVF == 0 {
                        tel = true;
                        pn = wv.a;
                        pf = wv.b;
                        pk = 0;
                    } else {
                        self.pv[PV_SPINE_STEP] += 1;
                        if p != q {
                            let d = self.pi_dom(w)?;
                            if !self.cv(p, q, d)? {
                                return Ok(false);
                            }
                        }
                        if k + 1 < last {
                            t = self.pi_cod(w, p)?;
                        }
                        continue;
                    }
                } else {
                    typed = false;
                }
            }
            if tel {
                self.pv[PV_SPINE_STEP] += 1;
                let x = self.nd[pn as usize];
                if p != q {
                    let d = self.eval_n(x.a, pf, &pbuf[..pk])?;
                    if !self.cv(p, q, d)? {
                        return Ok(false);
                    }
                }
                pbuf[pk] = if self.nmask.g(x.b as usize) & 1 == 0 { 0 } else { p };
                pk += 1;
                pn = x.b;
                continue;
            }
            if p != q && !self.cv(p, q, 0)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    /// `extGate`: headed by a recursor applied to at most its major index arguments, or by a
    /// constructor short of its fields.
    fn ext_gate(&mut self, v: u32) -> R<bool> {
        let h = self.vals[self.head_of(v) as usize];
        if h.tag != V_CONST {
            return Ok(false);
        }
        let k = self.kind(h.a)?;
        let n = self.nargs(v);
        let ci = &self.cinfo[h.a as usize];
        Ok((k == K_REC && n <= ci.mi) || (k == K_CTOR && n < ci.cnp + ci.cnf))
    }
    /// `setaRule` (S7 as proved): `a` a fully applied constructor of an eta family.
    fn seta_rule(&mut self, a: u32, b: u32) -> R<bool> {
        let h = self.vals[self.head_of(a) as usize];
        if h.tag != V_CONST || self.kind(h.a)? != K_CTOR {
            return Ok(false);
        }
        let (cnp, cnf) = {
            let ci = &self.cinfo[h.a as usize];
            (ci.cnp, ci.cnf)
        };
        if self.nargs(a) != cnp + cnf {
            if self.sw_xr & XR_PSETA != 0 && self.sw_xr & XR_OLDETA != 0 {
                let r = self.try_seta(a, b)?;
                if r {
                    self.pv[PV_X_PSETA] += 1;
                }
                return Ok(r);
            }
            return Ok(false);
        }
        if self.sw_xr & XR_OLDETA == 0 && self.tag(b) == V_LAM {
            return Ok(false);
        }
        let tb = self.infer_val_p(b)?;
        // `neverPi`: the type value must not be Pi-like before reduction
        let xt = self.vals[tb as usize];
        let never_pi = match xt.tag {
            V_PI | V_LAMTY => false,
            V_THUNK => {
                let t = self.nd[xt.a as usize].tag;
                t == N_APP || t == N_LET
            }
            V_APP => xt.nargs > 0,
            _ => true,
        };
        if !never_pi {
            return Ok(false);
        }
        let wtb = self.whnf(tb)?;
        self.seta_with(a, b, wtb)
    }
    /// `lazyM`.
    fn cv_lazy(&mut self, mut a: u32, mut b: u32, ty: u32) -> R<bool> {
        let probe = self.sw_xr & XR_PROBE != 0;
        loop {
            cnt!(self, conv_lazy_steps);
            if a == b {
                return Ok(true);
            }
            let (ta, tb) = (self.tag(a), self.tag(b));
            if ta == V_SORT && tb == V_SORT {
                let (x, y) = (self.vals[a as usize].a, self.vals[b as usize].a);
                return Ok(self.lv_eq(x, y));
            }
            if ta == V_PI && tb == V_PI {
                return self.cv_pi(a, b);
            }
            if ta == V_LAM && tb == V_LAM {
                return self.lam_rule(a, b, ty);
            }
            if (Self::is_lit_tag(ta) && Self::is_lit_tag(tb)) || (ta == V_STR && tb == V_STR) || (ta == V_BYTES && tb == V_BYTES) {
                return Ok(false);
            }
            if self.fe().nat_lit && (Self::is_lit_tag(ta) || Self::is_lit_tag(tb)) {
                if self.nat_zero_like(a) && self.nat_zero_like(b) {
                    return Ok(true);
                }
                if let Some(pa) = self.nat_pred_of(a) {
                    if let Some(pb) = self.nat_pred_of(b) {
                        return self.cv(pa, pb, 0);
                    }
                }
            }
            let eg = self.sw_xr & XR_EAGER != 0 && self.eager;
            let gate = self.sw_xr & XR_PGATE != 0;
            if eg || (self.vals[a as usize].vd == 0 && self.vals[b as usize].vd == 0) {
                if let Some(a2) = self.reduce_nat(a)? {
                    a = self.whnf_core(a2, true)?;
                    continue;
                }
                if let Some(b2) = self.reduce_nat(b)? {
                    b = self.whnf_core(b2, true)?;
                    continue;
                }
            } else {
                // a closed side is computed alone (proved); an open side under the budget (bit 8)
                let pr = probe && self.sw_natopen != 0;
                let (ca, cb) = (self.vals[a as usize].vd == 0, self.vals[b as usize].vd == 0);
                let ra = if ca {
                    self.reduce_nat(a)?
                } else if pr && (!gate || Self::is_lit_tag(tb)) {
                    let r = self.reduce_nat_probe(a)?;
                    if r.is_some() {
                        self.pv[PV_X_PROBE] += 1;
                    }
                    r
                } else {
                    None
                };
                if let Some(a2) = ra {
                    a = self.whnf_core(a2, true)?;
                    continue;
                }
                let rb = if cb {
                    self.reduce_nat(b)?
                } else if pr && (!gate || Self::is_lit_tag(ta)) {
                    let r = self.reduce_nat_probe(b)?;
                    if r.is_some() {
                        self.pv[PV_X_PROBE] += 1;
                    }
                    r
                } else {
                    None
                };
                if let Some(b2) = rb {
                    b = self.whnf_core(b2, true)?;
                    continue;
                }
            }
            let ua = self.unfoldable(a)?;
            let ub = self.unfoldable(b)?;
            match (ua, ub) {
                (None, None) => break,
                (Some(_), None) => {
                    if let Some(b2) = self.one_sided(b, a)? {
                        b = b2;
                    } else {
                        let x = self.unfold(a)?.unwrap();
                        a = self.whnf_core(x, true)?;
                    }
                }
                (None, Some(_)) => {
                    if let Some(a2) = self.one_sided(a, b)? {
                        a = a2;
                    } else {
                        let x = self.unfold(b)?.unwrap();
                        b = self.whnf_core(x, true)?;
                    }
                }
                (Some((ra, reg, ca)), Some((rb, _, cb))) => {
                    if ra > rb {
                        let x = self.unfold(a)?.unwrap();
                        a = self.whnf_core(x, true)?;
                    } else if ra < rb {
                        let x = self.unfold(b)?.unwrap();
                        b = self.whnf_core(x, true)?;
                    } else {
                        if ca == cb && (reg || (self.sw_xr & XR_ABBREV != 0 && self.sw_abbrev != 0)) && ta == V_APP && tb == V_APP && self.nargs(a) == self.nargs(b) {
                            let key = Self::pkey(a, b);
                            if self.sw_xr & XR_SPF == 0 || self.spf.get(key) == 0 {
                                cnt!(self, conv_spine);
                                let ok = if reg {
                                    self.app_rule(a, b)?
                                } else if self.fuel != u64::MAX {
                                    self.app_rule(a, b)?
                                } else {
                                    self.fuel = self.sw_abbrev;
                                    let r = self.app_rule(a, b);
                                    self.fuel = u64::MAX;
                                    match r {
                                        Err(_) if self.probe_out => {
                                            self.probe_out = false;
                                            false
                                        }
                                        r => {
                                            let r = r?;
                                            if r {
                                                self.pv[PV_X_ABBREV] += 1;
                                            }
                                            r
                                        }
                                    }
                                };
                                if ok {
                                    cnt!(self, conv_spine_ok);
                                    return Ok(true);
                                }
                                if self.sw_xr & XR_SPF != 0 {
                                    self.spf.put(key, 1);
                                }
                            }
                        }
                        let x = self.unfold(a)?.unwrap();
                        a = self.whnf_core(x, true)?;
                        let y = self.unfold(b)?.unwrap();
                        b = self.whnf_core(y, true)?;
                    }
                }
            }
            if self.sw_uf != 0 && self.find(a) == self.find(b) {
                return Ok(true);
            }
        }
        // the stuck phase
        cnt!(self, conv_stuck);
        let (xa, xb) = (self.vals[a as usize], self.vals[b as usize]);
        if (xa.tag == V_CONST && xb.tag == V_CONST) || (xa.tag == V_PROJ && xb.tag == V_PROJ) {
            if self.head_ok(a, b)? {
                return Ok(true);
            }
        }
        let a2 = self.whnf_core(a, false)?;
        let b2 = self.whnf_core(b, false)?;
        if a2 != a || b2 != b {
            return self.cv(a2, b2, ty);
        }
        if self.app_rule(a, b)? {
            return Ok(true);
        }
        let eta_tag = |t: u8| t == V_APP || t == V_CONST || t == V_VAR || t == V_PROJ;
        if (xa.tag == V_LAM && eta_tag(xb.tag)) || (xb.tag == V_LAM && eta_tag(xa.tag)) {
            cnt!(self, conv_eta);
            if self.lam_rule(a, b, ty)? {
                return Ok(true);
            }
        }
        if self.sw_xr & XR_OLDETA == 0 {
            // as proved: extMore, setaRule both ways, unitRule
            if self.sw_xr & (XR_RECETA | XR_PSETA) != 0 && (self.ext_gate(a)? || self.ext_gate(b)?) {
                let r = if ty != 0 {
                    let w = if self.tag(ty) == V_PI { ty } else { self.whnf(ty)? };
                    if self.tag(w) == V_PI { self.lam_rule(a, b, ty)? } else { false }
                } else {
                    self.pv[PV_CONVU] += 1;
                    self.conv_u(a, b)?
                };
                if r {
                    self.pv[PV_X_RECETA] += 1;
                    return Ok(true);
                }
            }
            if self.seta_rule(a, b)? || self.seta_rule(b, a)? {
                cnt!(self, conv_seta);
                return Ok(true);
            }
            if self.sw_xr & XR_UNIT != 0 && self.unit_rule(a, b, ty)? {
                self.pv[PV_X_UNIT] += 1;
                return Ok(true);
            }
            return Ok(false);
        }
        if self.sw_xr & XR_RECETA != 0 {
            let fl = if ty != 0 { ST } else { 0 };
            if self.try_receta(a, b, fl)? || self.try_receta(b, a, fl)? {
                self.pv[PV_X_RECETA] += 1;
                return Ok(true);
            }
        }
        if self.seta_rule(a, b)? || self.seta_rule(b, a)? {
            cnt!(self, conv_seta);
            return Ok(true);
        }
        if self.sw_xr & XR_UNIT != 0 && xa.tag != V_SORT && xa.tag != V_PI && self.try_unit(a, b)? {
            self.pv[PV_X_UNIT] += 1;
            return Ok(true);
        }
        Ok(false)
    }
}
