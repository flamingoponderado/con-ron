//! nm typing and conversion.
use super::*;
use crate::arena::core::{
    proj_miss_error, M_APP_MISMATCH, M_BYTES, M_FN, M_INVALID_PROJ, M_LET_VALUE, M_LEVELS, M_NAT, M_NAT_NUMERAL_TOO_BIG,
    M_NOENTRY, M_OTHER_STRUCT, M_PARAMS, M_PROJ_NO_SORT, M_PROP, M_SORRY, M_SORT, M_STR, M_UNKNOWN_CONST,
};
use crate::arena::pins::max_nat_size;

/// Conversion flags.  ST: both sides are members of one type (possibly only where the enclosing
/// claim is not vacuous).  UP: the verdict upgrades to an unconditional equation.  TY: both are types.
pub const ST: u8 = 1;
pub const UP: u8 = 2;
pub const TY: u8 = 4;
pub const TYF: u8 = 7;
/// `NM_IOGRADE` bits: where the cheap ("io") grade of inference is used.
pub const IO_BETA: u8 = 1; // the body of an applied lambda, typed with the argument bound
pub const IO_VAL: u8 = 2; // the type of a value asked by conversion, the rescues, the guard rows, a bound variable
pub const IO_PRV: u8 = 8; // round 8: the sites where the PROVED machine uses the cheap grade (rescues, S7, guard rows; the is_proof filter)
pub const IO_STRICT: u8 = 16; // round 8: the cheap grade as proved (no type at a lambda; a lambda/let-headed spine is reduced first; any other thunk head is an error)
pub const IO_BODY: u8 = 4; // a lambda body under a fresh variable, typed again (check against a Pi, lambda congruence, eta)

#[inline]
fn inv(m: &[u32]) -> CheckError {
    CheckError::Invalid(code_points(m))
}

impl Nm {
    /// A failure inside an optional rule (`NM_SPEC=1`): "the rule does not apply" instead of
    /// rejecting the declaration.  Internal errors (probe budget included) always propagate.
    #[inline]
    pub fn soft<T>(&mut self, r: R<T>) -> R<Option<T>> {
        match r {
            Ok(x) => Ok(Some(x)),
            Err(CheckError::Internal(m)) => Err(CheckError::Internal(m)),
            Err(e) => {
                if self.sw_spec && !self.probe_out && !self.poison {
                    cnt!(self, soft);
                    Ok(None)
                } else {
                    Err(e)
                }
            }
        }
    }
    // ------------------------------------------------------------ inference on nodes
    #[inline]
    pub fn is_pi_like(&self, v: u32) -> bool {
        let t = self.tag(v);
        t == V_PI || t == V_LAMTY
    }
    pub fn ensure_sort(&mut self, t: u32) -> R<u32> {
        let w = if self.tag(t) == V_SORT { t } else { self.whnf(t)? };
        if self.tag(w) == V_SORT {
            Ok(self.vals[w as usize].a)
        } else {
            Err(inv(&M_SORT))
        }
    }
    pub fn ensure_pi(&mut self, t: u32) -> R<u32> {
        if self.is_pi_like(t) {
            return Ok(t);
        }
        let w = self.whnf(t)?;
        if self.is_pi_like(w) {
            Ok(w)
        } else {
            Err(inv(&M_FN))
        }
    }
    pub fn pi_dom(&mut self, w: u32) -> R<u32> {
        let m = self.vm[w as usize].wcc;
        if m != 0 {
            return Ok(m);
        }
        let v = self.vals[w as usize];
        let d = self.eval_s::<{ O_DOM }>(self.nd[v.a as usize].a, v.b)?;
        self.vm[w as usize].wcc = d;
        Ok(d)
    }
    pub fn pi_cod(&mut self, w: u32, x: u32) -> R<u32> {
        self.pi_cod_og(w, x, O_OTHER)
    }
    /// The walk's step as proved (PROOF-ARCH 19.1, `walkP`): `og` is the walk's pending origin
    /// (`og.s` = the lambda type it belongs to, 0 = none; root closure `og.w0`; pending
    /// substitution `lsp[og.off .. og.off + og.len]`, newest first).  On return `og` is the
    /// origin of the result (none unless the result is a lambda type made here).
    /// NM_LSUB=3: `w` a lambda type, full grade: the ROOT's body typed at the root's canonical
    /// variable (a `tyt` hit), then ONE simultaneous substitution of (root level, x) :: pending.
    /// No level filter, no composition, no `s != t` test; the origin is never stored in a table.
    pub fn pi_cod_walk(&mut self, w: u32, x: u32, og: &mut Og) -> R<u32> {
        let v = self.vals[w as usize];
        if v.tag != V_LAMTY || self.sw_lsub < 3 || !self.sw_bsub || self.cheap || !self.sw_proved {
            *og = Og::default();
            let site = if self.cheap { O_OTHER } else { O_COD };
            return self.pi_cod_og(w, x, site);
        }
        let has = og.s == w && og.s != 0;
        let (w0, off, len) = if has { (og.w0, og.off as usize, og.len as usize) } else { (w, 0, 0) };
        *og = Og::default();
        self.pv[PV_LT_APP] += 1;
        if has {
            self.pv[56] += 1;
        } else if self.sw_lsub >= 4 {
            // measurement only (NM_LSUB=4): would the closure-keyed table of round 9 have had an origin here?
            if self.lso.get(w as u64 + 1) != 0 {
                self.pv[57] += 1;
            }
        }
        let v0 = self.vals[w0 as usize];
        let body0 = self.nd[v0.a as usize].b;
        let d0 = self.pi_dom(w0)?;
        let l = v0.vd;
        let xc0 = self.fresh(l, d0);
        let f2 = self.open(body0, v0.b, xc0)?;
        let i0 = if self.sw_lsub >= 4 { super::hook::instr_now() } else { 0 };
        let t = self.infer(body0, f2, true)?;
        if self.sw_lsub >= 4 {
            let dt = super::hook::instr_now() - i0;
            self.pv[58] += dt;
            if !has && self.lso.get(w as u64 + 1) != 0 {
                self.pv[59] += dt;
            }
        }
        // sigma' = (l0, x) :: sigma  (x == 0: the root's body does not mention its variable, so
        // level l0 does not occur in `t` and in no later root: the entry is left out, same value)
        let o2 = self.lsp.len();
        if x != 0 && !(len == 0 && x == xc0) {
            self.lsp.push((l, x));
        }
        for k in 0..len {
            let p = self.lsp[off + k];
            self.lsp.push(p);
        }
        let n2 = self.lsp.len() - o2;
        let s = if n2 == 0 {
            t
        } else {
            let ps: Vec<(u32, u32)> = self.lsp[o2..o2 + n2].to_vec();
            self.substm(t, &ps)?
        };
        if self.tag(t) == V_LAMTY {
            *og = Og { s, w0: t, off: o2 as u32, len: n2 as u32 };
            if self.sw_lsub >= 4 && s != t && self.lso.get(s as u64 + 1) == 0 {
                self.lso.put(s as u64 + 1, 1);
            }
        } else {
            self.lsp.truncate(o2);
        }
        Ok(s)
    }
    /// NM_LSUB=5 (PROOF-ARCH 20.2): the type memo's entry of a subject holds (type, origin).
    /// `tyo[key]` is the origin part: key = the `tyt` key (frame, node) of a node subject, or
    /// (value, 0xffffffff) of an application value typed by the value walk.
    pub fn og_store(&mut self, key: u64, og: Og, lsp0: usize) {
        // sigma is copied to the persistent (region) list `lsq`; the walk's scratch is released
        if self.tyo.get(key) == 0 {
            let o = self.lsq.len();
            for k in 0..og.len as usize {
                let p = self.lsp[og.off as usize + k];
                self.lsq.push(p);
            }
            self.lsr.push((og.w0, o as u32, og.len));
            self.tyo.put(key, self.lsr.len() as u32);
        }
        self.lsp.truncate(lsp0);
        self.pv[62] += 1;
    }
    /// The origin stored with the type `t` of the subject value `v` (none unless `v` is a thunk
    /// over an application, or an application typed through its origin's node or by the value walk).
    pub fn og_of_subject(&mut self, v: u32, t: u32) -> Og {
        let x = self.vals[v as usize];
        let key = match x.tag {
            V_THUNK if self.nd[x.a as usize].tag == N_APP => {
                match self.fr_make(x.b, self.nmask.g(x.a as usize), self.nd[x.a as usize].flags & NF_LP != 0, 0, 0) {
                    Ok(f) => ((f as u64) << 32) | x.a as u64,
                    Err(_) => return Og::default(),
                }
            }
            V_APP => {
                let o = self.org.get(v as usize).copied().unwrap_or(0);
                if self.sw_orgty && o != 0 && self.ev.get(o) == v {
                    o
                } else {
                    ((v as u64) << 32) | 0xffff_ffff
                }
            }
            _ => return Og::default(),
        };
        let r = self.tyo.get(key);
        if r == 0 {
            return Og::default();
        }
        // the entry belongs to the type stored for this subject
        let tk = if key as u32 == 0xffff_ffff { self.vm[v as usize].ty } else { self.tyt.get(key) >> 1 };
        if tk != t {
            return Og::default();
        }
        let (w0, off, len) = self.lsr[r as usize - 1];
        self.pv[63] += 1;
        // into the walk's scratch (released by the walk's truncation)
        let o = self.lsp.len();
        for k in 0..len as usize {
            let p = self.lsq[off as usize + k];
            self.lsp.push(p);
        }
        Og { s: t, w0, off: o as u32, len }
    }
    pub fn pi_cod_og(&mut self, w: u32, x: u32, site: u16) -> R<u32> {
        let v = self.vals[w as usize];
        let body = self.nd[v.a as usize].b;
        if v.tag == V_PI {
            let f2 = self.open(body, v.b, x)?;
            return if site == O_COD { self.eval_s::<{ O_COD }>(body, f2) } else { self.eval(body, f2) };
        }
        if self.sw_lsub >= 3 && self.sw_proved && self.sw_bsub && !self.cheap {
            let d = self.pi_dom(w)?;
            let xc = self.fresh(v.vd, d);
            if x != xc && x != 0 {
                // a caller outside the two spine walks: the proved step with origin none
                let mut og = Og::default();
                let lsp0 = self.lsp.len();
                let r = self.pi_cod_walk(w, x, &mut og);
                if self.sw_lsub >= 3 {
                    self.lsp.truncate(lsp0);
                }
                return r;
            }
        }
        // the type of a lambda: its body's type at the canonical variable, instantiated
        let d = self.pi_dom(w)?;
        let xc = self.fresh(v.vd, d);
        if self.sw_proved {
            // PROOF-ARCH 13: the type of the body with `x` bound; nothing is computed at the
            // canonical variable unless `x` is it (memo `vm.w`: a memo of `infer` at that frame)
            if x == xc || x == 0 {
                // `vm.w` may have been filled at the cheap grade: it answers only where the cheap grade is asked
                let io = self.cheap || self.sw_io & IO_BODY != 0;
                let t = self.vm[w as usize].w;
                if t != 0 && io {
                    return Ok(t);
                }
                let f2 = self.open(body, v.b, xc)?;
                let t = self.infer_at(body, f2, IO_BODY)?;
                self.vm[w as usize].w = t;
                return Ok(t);
            }
            self.pv[PV_LT_APP] += 1;
            if self.sw_bsub && !self.cheap && (self.sw_lsub == 1 || self.sw_lsub == 2) {
                // NM_LSUB (round 9; NOT in the proved machine, proposed to the proof side): a
                // lambda type that is `substVs(root, ps)` of a lambda type `root` typed at its
                // canonical variables keeps that origin; its body is not typed again with the
                // substituted frame: the body of ROOT at root's canonical variable (a `tyf`
                // hit) and ONE simultaneous substitution of all pending arguments and this one
                let (w0, off, len) = {
                    let r = self.lso.get(w as u64 + 1);
                    if r != 0 {
                        self.lsr[r as usize - 1]
                    } else {
                        (w, 0, 0)
                    }
                };
                let v0 = self.vals[w0 as usize];
                let body0 = self.nd[v0.a as usize].b;
                let d0 = self.pi_dom(w0)?;
                let xc0 = self.fresh(v0.vd, d0);
                let f2 = self.open(body0, v0.b, xc0)?;
                let saved = self.cheap;
                self.cheap = false;
                let t = self.infer(body0, f2, true);
                self.cheap = saved;
                let t = t?;
                let l = v0.vd;
                let mut ps: Vec<(u32, u32)> = Vec::with_capacity(len as usize + 1);
                for k in 0..len as usize {
                    let p = self.lsp[off as usize + k];
                    if p.0 < l {
                        ps.push(p);
                    }
                }
                ps.push((l, x));
                let s = self.substm(t, &ps)?;
                if self.tag(t) == V_LAMTY && s != t && self.lso.get(s as u64 + 1) == 0 {
                    // the origin of the instance: `t`'s own origin composed with `ps`, or `t`
                    let rt = self.lso.get(t as u64 + 1);
                    if rt == 0 {
                        let o = self.lsp.len() as u32;
                        self.lsp.extend_from_slice(&ps);
                        self.lsr.push((t, o, ps.len() as u32));
                        self.lso.put(s as u64 + 1, self.lsr.len() as u32);
                    } else if self.sw_lsub >= 2 {
                        let (tr, to, tl) = self.lsr[rt as usize - 1];
                        let mut qs: Vec<(u32, u32)> = Vec::with_capacity(tl as usize + ps.len());
                        for k in 0..tl as usize {
                            let p = self.lsp[to as usize + k];
                            let a2 = self.substm(p.1, &ps)?;
                            qs.push((p.0, a2));
                        }
                        for p in ps.iter() {
                            if !qs.iter().any(|q| q.0 == p.0) {
                                qs.push(*p);
                            }
                        }
                        let o = self.lsp.len() as u32;
                        self.lsp.extend_from_slice(&qs);
                        self.lsr.push((tr, o, qs.len() as u32));
                        self.lso.put(s as u64 + 1, self.lsr.len() as u32);
                    }
                }
                return Ok(s);
            }
            if self.sw_bsub && !self.cheap {
                // (only the FULL walk: inside a cheap inference the instance is typed at the cheap grade, which is the cheap grade's beta-first rule)
                // the body's FULL type at the canonical variable (a memo hit: the lambda was
                // typed there), then the argument substituted for the variable in that type
                let f2 = self.open(body, v.b, xc)?;
                let saved = self.cheap;
                self.cheap = false;
                let i0 = if self.dbg_bsub != 0 { super::hook::instr_now() } else { 0 };
                let t = self.infer(body, f2, true);
                self.cheap = saved;
                let t = t?;
                let i1 = if self.dbg_bsub != 0 { super::hook::instr_now() } else { 0 };
                let s = self.subst(t, xc, x)?;
                if self.dbg_bsub != 0 {
                    let i2 = super::hook::instr_now();
                    self.pv[43] += i1 - i0;
                    if v.flags & 64 != 0 {
                        self.pv[48] += i1 - i0;
                        self.pv[49] += 1;
                    }
                    if i1 - i0 > 3000 {
                        self.pv[50] += 1;
                        if v.flags & 64 != 0 {
                            self.pv[51] += 1;
                        }
                    }
                    self.pv[44] += i2 - i1;
                    self.pv[46] += 1;
                    if s != t {
                        self.pv[47] += 1;
                    }
                }
                if self.dbg_bsub != 0 {
                    self.cheap = true;
                    let f3 = self.open(body, v.b, x)?;
                    let c = self.infer(body, f3, false);
                    self.cheap = saved;
                    if let Ok(c) = c {
                        if c == s {
                            self.pv[40] += 1;
                        } else {
                            self.pv[41] += 1;
                            if self.pv[41] <= self.dbg_bsub as u64 {
                                eprintln!("BSUBDIFF x={}\n  T={}\n  s={}\n  c={}", self.show(x, 3), self.show(t, 6), self.show(s, 6), self.show(c, 6));
                            }
                        }
                    } else {
                        self.pv[42] += 1;
                    }
                }
                return Ok(s);
            }
            let f2 = self.open(body, v.b, x)?;
            return self.infer_at(body, f2, IO_BETA);
        }
        let mut t = self.vm[w as usize].w;
        if t == 0 {
            let f2 = self.open(body, v.b, xc)?;
            t = self.infer_at(body, f2, IO_BODY)?;
            self.vm[w as usize].w = t;
        }
        if x == xc || x == 0 {
            return Ok(t);
        }
        if self.sw_subst != 0 {
            // 2 (default): pure substitution, raw spines below the root (variant A)
            // 1: round-5 rule (reduces inside arguments; not provable; measurement only)
            return self.subst(t, xc, x);
        }
        // 0 (variant B): no substitution on values.  The type of the body with the argument bound
        // is inferred again (memo `tyt` on (frame, node)); nothing is reduced.
        cnt!(self, substs);
        let f2 = self.open(body, v.b, x)?;
        self.infer_at(body, f2, IO_BETA)
    }
    pub fn nat_type(&mut self) -> R<u32> {
        if !self.fe().nat_lit {
            return Err(inv(&M_NAT));
        }
        let c = self.p.nat;
        Ok(self.mk_const(c, 0))
    }
    pub fn str_type(&mut self) -> R<u32> {
        if self.str_lit_stored()? && self.str_table_ok()? {
            let c = self.p.string;
            Ok(self.mk_const(c, 0))
        } else {
            Err(CheckError::NotImplemented(code_points(&M_STR)))
        }
    }
    pub fn bytes_type(&mut self) -> R<u32> {
        if self.byte_lit_stored()? && self.byte_table_ok()? {
            let c = self.p.byte_array;
            Ok(self.mk_const(c, 0))
        } else {
            Err(CheckError::NotImplemented(code_points(&M_BYTES)))
        }
    }
    pub fn big_type(&mut self, i: u32) -> R<u32> {
        if !self.fe().nat_lit {
            return Err(inv(&M_NAT));
        }
        if nat::size_bytes_gt(&self.nats[i as usize], max_nat_size(self.st())) {
            return Err(inv(&M_NAT_NUMERAL_TOO_BIG));
        }
        self.nat_type()
    }
    pub fn const_type(&mut self, c: u32, ls: u32) -> R<u32> {
        if self.kind(c)? == K_NONE {
            return Err(if c == self.p.sorry_ax {
                CheckError::NotImplemented(code_points(&M_SORRY))
            } else {
                inv(&M_UNKNOWN_CONST)
            });
        }
        let (nlps, lps, ty) = {
            let ci = &self.cinfo[c as usize];
            (ci.nlps, ci.lps, ci.ty)
        };
        if self.ll_len(ls) != nlps {
            return Err(inv(&M_LEVELS));
        }
        let inst = self.inst_mk(lps, ls);
        let fr = self.fr_root(inst);
        self.eval(ty, fr)
    }
    pub fn is_eager_node(&self, a: u32) -> bool {
        let n = self.nd[a as usize];
        if n.tag != N_APP {
            return false;
        }
        let f = self.nd[n.a as usize];
        if f.tag != N_APP {
            return false;
        }
        let h = self.nd[f.a as usize];
        h.tag == N_CONST && h.a == self.p.eager_reduce
    }

    /// The type of node `n` under `env`; `full` also checks every subterm.
    pub fn infer(&mut self, n: u32, env: u32, full: bool) -> R<u32> {
        super::dep!(self, 1);
        let nd = self.nd[n as usize];
        match nd.tag {
            N_BVAR => {
                let v = self.fr_lookup(env, nd.a);
                if v == 0 {
                    return Err(internal("nm: loose bound variable (infer)"));
                }
                self.infer_val(v)
            }
            N_SORT => {
                let l = self.linst(nd.a, self.fw[env as usize]);
                let s = self.lv_succ(l);
                Ok(self.intern(V_SORT, s, 0, 0))
            }
            N_CONST => {
                let v = self.eval(n, env)?;
                self.infer_val(v)
            }
            N_NAT => self.nat_type(),
            N_BIG => self.big_type(nd.a),
            N_STR => self.str_type(),
            N_BYTES => self.bytes_type(),
            _ => {
                let f = self.fr_make(env, self.nmask.g(n as usize), nd.flags & NF_LP != 0, 0, 0)?;
                let key = ((f as u64) << 32) | n as u64;
                let r = self.tyt.get(key);
                if r != 0 && (r & 1 == 1 || !full) {
                    cnt!(self, ty_hit);
                    return Ok(r >> 1);
                }
                cnt!(self, ty_miss);
                if !full {
                    self.pv[PV_X_IONODE] += 1;
                }
                let t = match nd.tag {
                    N_APP | N_LET if !full && self.io_strict => {
                        let v = self.eval(n, f)?;
                        self.infer_val_io(v)?
                    }
                    N_LAM if !full && self.io_strict => {
                        self.pv[PV_IO_ERR] += 1;
                        return Err(inv(&M_FN));
                    }
                    N_APP => self.infer_app(n, f, full)?,
                    N_LAM => {
                        if full {
                            let dt = self.infer(nd.a, f, true)?;
                            self.ensure_sort(dt)?;
                            let d = self.eval(nd.a, f)?;
                            let x = self.fresh(self.fr_vd(f), d);
                            let f2 = self.open(nd.b, f, x)?;
                            cnt!(self, binders);
                            self.infer(nd.b, f2, true)?;
                        }
                        self.intern(V_LAMTY, n, f, 0)
                    }
                    N_PI => {
                        let dt = self.infer(nd.a, f, full)?;
                        let u1 = self.ensure_sort(dt)?;
                        let d = self.eval(nd.a, f)?;
                        let x = self.fresh(self.fr_vd(f), d);
                        let f2 = self.open(nd.b, f, x)?;
                        cnt!(self, binders);
                        let bt = self.infer(nd.b, f2, full)?;
                        let u2 = self.ensure_sort(bt)?;
                        let l = self.lv_mk(L_IMAX, u1, u2);
                        self.intern(V_SORT, l, 0, 0)
                    }
                    N_LET => {
                        if full {
                            let tt = self.infer(nd.a, f, true)?;
                            self.ensure_sort(tt)?;
                            let vt = self.infer(nd.b, f, true)?;
                            let ty = self.eval(nd.a, f)?;
                            let ok = if self.sw_proved && self.tag(vt) == V_LAMTY {
                                let sv = self.eval(nd.b, f)?;
                                self.check_lam(self.vd(sv), vt, ty)?
                            } else {
                                self.conv_ty(vt, ty)?
                            };
                            if !ok {
                                return Err(inv(&M_LET_VALUE));
                            }
                        }
                        let vv = self.eval(nd.b, f)?;
                        let f2 = self.open(nd.c, f, vv)?;
                        self.infer(nd.c, f2, full)?
                    }
                    N_PROJ => {
                        let tp = self.infer(nd.b, f, full)?;
                        let subj = self.eval(nd.b, f)?;
                        self.infer_proj(nd.a, nd.c, tp, subj)?
                    }
                    _ => return Err(internal("nm: bad node (infer)")),
                };
                self.tyt.put(key, (t << 1) | full as u32);
                Ok(t)
            }
        }
    }

    /// The application rule's argument check: `ta` (type of the argument node `a`) against the domain `d`.
    #[inline]
    pub fn check_arg(&mut self, a: u32, f: u32, ta: u32, d: u32) -> R<()> {
        if ta != d {
            let saved = self.eager;
            if self.is_eager_node(a) && (!self.sw_cp || self.sw_xr & super::cp::XR_EAGER != 0) {
                self.pv[PV_X_EAGER] += 1;
                self.eager = true;
            }
            let i0 = if self.conv_depth == 0 { super::hook::instr_now() } else { 0 };
            self.conv_depth += 1;
            let r = if self.sw_proved && self.tag(ta) == V_LAMTY {
                match self.eval(a, f) {
                    Ok(sv) => self.check_lam(self.vd(sv), ta, d),
                    Err(e) => Err(e),
                }
            } else {
                self.conv_ty(ta, d)
            };
            self.conv_depth -= 1;
            if self.conv_depth == 0 {
                let dt = super::hook::instr_now() - i0;
                self.c.i_conv += dt;
                cnt!(self, n_conv_top);
                if STATS {
                    let bk = (64 - dt.leading_zeros()) as usize;
                    self.c.hist_n[bk.min(31)] += 1;
                    self.c.hist_i[bk.min(31)] += dt;
                }
            }
            self.eager = saved;
            if !r? {
                return Err(inv(&M_APP_MISMATCH));
            }
        }
        Ok(())
    }
    /// `checkM`: an inferred type value `ta` of a subject whose depth is `svd`, against the type `d`.
    pub fn check_ty(&mut self, svd: u32, ta: u32, d: u32) -> R<bool> {
        if self.sw_proved && self.tag(ta) == V_LAMTY {
            self.check_lam(svd, ta, d)
        } else {
            self.conv_ty(ta, d)
        }
    }
    /// `checkLam`: the type `w` of a lambda closure (the subject has depth `svd`) against the
    /// type `a`: `a` reduces to a Pi, the domains convert, and the lambda's body under ONE fresh
    /// variable at level max(svd, vd a, vd w) is typed and checked against the codomain at it.
    pub fn check_lam(&mut self, svd: u32, w: u32, a: u32) -> R<bool> {
        ctx!("check_lam", w, a);
        let r = self.check_lam_x(svd, w, a);
        ctx_pop!();
        r
    }
    pub fn check_lam_x(&mut self, svd: u32, w: u32, a: u32) -> R<bool> {
        super::dep!(self, 1);
        self.pv[PV_CHK_LAM] += 1;
        let wa = if self.tag(a) == V_PI {
            a
        } else if self.tag(a) == V_LAMTY {
            // two lambda types: not a case of the proved rules (conversion's concern)
            self.pv[PV_LT_BOTH] += 1;
            return self.conv_pi(w, a);
        } else {
            self.whnf(a)?
        };
        if self.tag(wa) != V_PI {
            return Ok(false);
        }
        let d = self.pi_dom(w)?;
        let d2 = self.pi_dom(wa)?;
        if d != d2 && !self.conv_ty(d, d2)? {
            return Ok(false);
        }
        let wv = self.vals[w as usize];
        let lvl = if self.sw_chkp { self.vd(a).max(wv.vd) } else { svd.max(self.vd(a)).max(wv.vd) };
        if lvl != wv.vd {
            self.pv[PV_CHK_DEEP] += 1;
        }
        // as proved (16.6 (b), 17): key (closure, whnf A); under NM_CHKP the variable's level does
        // not depend on the subject and the entry holds no level
        let key = ((w as u64) << 32) | wa as u64;
        if self.sw_chkmemo {
            let r = self.chkm.get(key);
            if r != 0 && (self.sw_chkp || (r >> 1) <= lvl) {
                return Ok(r & 1 == 1);
            }
        }
        let x = self.fresh(lvl, d);
        let body = self.nd[wv.a as usize].b;
        let f2 = self.open(body, wv.b, x)?;
        cnt!(self, binders);
        let tb = self.infer_at(body, f2, IO_BODY)?;
        let cod = self.pi_cod(wa, x)?;
        let r = if tb == cod {
            true
        } else if self.tag(tb) == V_LAMTY {
            let bv = self.eval(body, f2)?;
            self.check_lam(self.vd(bv), tb, cod)?
        } else {
            self.conv_ty(tb, cod)?
        };
        if self.sw_chkmemo {
            self.chkm.put(key, ((lvl + if self.sw_chkp { 1 } else { 0 }) << 1) | r as u32);
        }
        Ok(r)
    }
    /// The record driver's check: the value node `vl` under the root frame `fr` against the type value `dt`.
    pub fn check_top(&mut self, vl: u32, fr: u32, dt: u32) -> R<bool> {
        self.cheap = false;
        let vt = self.infer(vl, fr, true)?;
        if self.sw_proved && self.tag(vt) == V_LAMTY {
            let sv = self.eval(vl, fr)?;
            self.check_lam(self.vd(sv), vt, dt)
        } else {
            self.conv_t(vt, dt, TYF)
        }
    }
    /// A lambda type met by conversion (a caller outside the proved inference rules).
    pub fn conv_lamty(&mut self, a: u32, b: u32) -> R<bool> {
        let (ta, tb) = (self.tag(a), self.tag(b));
        if ta == V_LAMTY && tb == V_LAMTY {
            self.pv[PV_LT_BOTH] += 1;
            return self.conv_pi(a, b);
        }
        self.pv[PV_LT_CONV] += 1;
        if ta == V_LAMTY {
            self.check_lam(0, a, b)
        } else {
            self.check_lam(0, b, a)
        }
    }
    /// One application step at a type VALUE `ft` (weak-head normalised to a Pi-like value).
    pub fn infer_app_step(&mut self, ft: u32, a: u32, f: u32, full: bool, og: &mut Og) -> R<u32> {
        let w = self.ensure_pi(ft)?;
        if full {
            let ta = self.infer(a, f, true)?;
            let d = self.pi_dom(w)?;
            self.check_arg(a, f, ta, d)?;
        }
        let wv = self.vals[w as usize];
        let body = self.nd[wv.a as usize].b;
        let va = if self.nmask.g(body as usize) & 1 == 0 && self.sw_trim { 0 } else { self.eval_s::<{ O_IARG }>(a, f)? };
        self.pi_cod_walk(w, va, og)
    }
    /// The type of the application spine `n` under `f`.  The function type is walked as a
    /// telescope `(Pi node, frame, pending arguments)`: no Pi closure is made per argument.
    pub fn infer_app(&mut self, n: u32, f: u32, full: bool) -> R<u32> {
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
        let mut t = self.infer(h, f, full)?;
        let mut pbuf = [0u32; 16];
        let mut pbig: Vec<u32> = Vec::new();
        let mut pk = 0usize; // pending arguments
        let mut tel = false;
        let (mut pn, mut pf) = (0u32, 0u32);
        let mut og = Og::default();
        let lsp0 = self.lsp.len();
        if self.tag(t) == V_LAMTY && self.sw_lsub == 5 && full && !self.cheap && self.sw_proved && self.nd[h as usize].tag == N_BVAR {
            // PROOF-ARCH 20.2: the walk starts from the origin stored with the head's type (key: the SUBJECT)
            let hv = self.fr_lookup(f, self.nd[h as usize].a);
            og = self.og_of_subject(hv, t);
        }
        for i in 0..cnt {
            let a = if cnt <= 16 { buf[cnt - 1 - i] } else { big[cnt - 1 - i] };
            if tel {
                let x = self.nd[pn as usize];
                if x.tag != N_PI || self.nmask.g(x.b as usize) & OVF != 0 || pk >= 16 {
                    cnt!(self, tel_mat);
                    t = if full { self.eval_ns::<{ O_COD }>(pn, pf, &pbuf[..pk])? } else { self.eval_n(pn, pf, &pbuf[..pk])? };
                    tel = false;
                }
            }
            if !tel {
                let mut w = 0u32;
                if self.sw_tel && self.sw_trim {
                    w = self.ensure_pi(t)?;
                    let wv = self.vals[w as usize];
                    if wv.tag == V_PI && self.nmask.g(wv.a as usize) & OVF == 0 && self.nmask.g(self.nd[wv.a as usize].b as usize) & OVF == 0 {
                        tel = true;
                        pn = wv.a;
                        pf = wv.b;
                        pk = 0;
                    }
                }
                if !tel {
                    t = self.infer_app_step(if w != 0 { w } else { t }, a, f, full, &mut og)?;
                    continue;
                }
            }
            cnt!(self, tel_steps);
            let x = self.nd[pn as usize];
            if full {
                let ta = self.infer(a, f, true)?;
                let d = self.eval_ns::<{ O_DOM }>(x.a, pf, &pbuf[..pk])?;
                self.check_arg(a, f, ta, d)?;
            }
            let va = if self.nmask.g(x.b as usize) & 1 == 0 { 0 } else { self.eval_s::<{ O_IARG }>(a, f)? };
            pbuf[pk] = va;
            pk += 1;
            pn = x.b;
        }
        if tel {
            t = if full { self.eval_ns::<{ O_COD }>(pn, pf, &pbuf[..pk])? } else { self.eval_n(pn, pf, &pbuf[..pk])? };
        }
        if self.sw_lsub >= 3 {
            if og.s != 0 && og.s == t && self.sw_lsub == 5 && full && !self.cheap && self.sw_proved {
                // ... and returns the origin it ends with: stored next to the type of (n, f)
                self.og_store(((f as u64) << 32) | n as u64, og, lsp0);
            } else {
                self.lsp.truncate(lsp0);
            }
        }
        Ok(t)
    }

    /// The `.proj` clause: `tp` is the subject's type.
    pub fn infer_proj(&mut self, sn: u32, i: u32, tp: u32, subj: u32) -> R<u32> {
        let te = self.whnf(tp)?;
        let h = self.head_of(te);
        let hv = self.vals[h as usize];
        if hv.tag != V_CONST {
            return Err(inv(&M_INVALID_PROJ));
        }
        let t = hv.a;
        let na = self.nargs(te);
        let has_table = self.tbl(t)?;
        let has_entry = has_table && (i as usize) < self.cinfo[t as usize].tbl.as_ref().unwrap().bodies.len();
        if !has_entry {
            let tn = NIdx::of_word(self.cinfo[t as usize].name);
            let snn = NIdx::of_word(self.cinfo[sn as usize].name);
            return Err(proj_miss_error(self.pers(), self.fe(), has_table, &tn, &snn, i as u64, na as u64));
        }
        let (np, tlps, body) = {
            let tb = self.cinfo[t as usize].tbl.as_ref().unwrap();
            (tb.np, tb.lps, tb.bodies[i as usize])
        };
        if t != sn {
            return Err(inv(&M_OTHER_STRUCT));
        }
        if na != np {
            return Err(inv(&M_PARAMS));
        }
        if self.ll_len(hv.b) != self.ll_len(tlps) {
            return Err(CheckError::NotImplemented(code_points(&M_NOENTRY)));
        }
        self.check_proj_guard(h, t, hv.b, i)?;
        let mut vs = self.args_of(te);
        vs.push(subj);
        let inst = self.inst_mk(tlps, hv.b);
        let fr = self.fr_build(inst, &vs, self.nmask.g(body as usize), self.lp(body))?;
        self.eval(body, fr)
    }

    pub fn check_proj_guard(&mut self, hval: u32, t: u32, us: u32, idx: u32) -> R<()> {
        let key = ((hval as u64) << 32) | (idx as u64 + 1);
        self.pv[PV_GUARD_ALL] += 1;
        let g0 = self.guard_ok.get(key);
        if g0 != 0 {
            if g0 == 2 {
                self.pv[PV_GUARD_USE] += 1;
            }
            return Ok(());
        }
        self.pv[PV_GUARD_EVAL0] += 1;
        if self.kind(t)? != K_IND {
            return Err(inv(&M_PROP));
        }
        let rs = self.cinfo[t as usize].res_sort;
        let gs: Option<u32> = if rs != NONE32 && self.sw_guardi {
            // the family's sort AT THESE LEVELS (a stored `Sort u` is a proposition at u := 0)
            let lps = self.cinfo[t as usize].lps;
            if self.ll_len(us) != self.cinfo[t as usize].nlps {
                return Err(inv(&M_PROP));
            }
            let inst = self.inst_mk(lps, us);
            let l = self.linst(rs, inst);
            if self.zeroness(l).is_none() {
                None
            } else {
                Some(l)
            }
        } else if rs != NONE32 {
            if self.lv_is_zero(rs) {
                Some(0)
            } else {
                None
            }
        } else {
            match self.former_sort_walk(t, us)? {
                Some(s) => {
                    if self.zeroness(s).is_none() {
                        None
                    } else {
                        Some(s)
                    }
                }
                None => return Err(inv(&M_PROJ_NO_SORT)),
            }
        };
        let may_prop = gs.is_some();
        if let Some(gs) = gs {
            self.pv[PV_GUARD_EVAL] += 1;
            self.pv[PV_GUARD_USE] += 1;
            if self.sw_cp && self.sw_xr & super::cp::XR_GUARD == 0 {
                // the proved machine shows no rows: a projection out of a structure that may be a Prop is an error
                return Err(inv(&M_PROP));
            }
            let (ctor, np) = {
                let tb = self.cinfo[t as usize].tbl.as_ref().unwrap();
                (tb.ctor, tb.np)
            };
            if self.kind(ctor)? == K_NONE {
                return Err(inv(&M_PROP));
            }
            let (clps, cty) = {
                let ci = &self.cinfo[ctor as usize];
                (ci.lps, ci.ty)
            };
            let inst = self.inst_mk(clps, us);
            let fr = self.fr_root(inst);
            let mut ct = self.eval(cty, fr)?;
            // PROOF-ARCH 13 (7): under NM_PROVED the walk opens at the counter level
            let mut lvl = 0u32;
            for _ in 0..np {
                if self.tag(ct) != V_PI {
                    return Err(inv(&M_PROP));
                }
                let d = self.pi_dom(ct)?;
                let x = self.fresh(if self.sw_proved { lvl } else { self.vd(ct) }, d);
                lvl += 1;
                ct = self.pi_cod(ct, x)?;
            }
            let mut rows: Vec<u32> = Vec::new();
            let mut k = idx;
            loop {
                if self.tag(ct) != V_PI {
                    return Err(inv(&M_PROP));
                }
                let d = self.pi_dom(ct)?;
                if k == 0 {
                    rows.push(d);
                    break;
                }
                let v = self.vals[ct as usize];
                let body = self.nd[v.a as usize].b;
                if self.nmask.g(body as usize) & 1 != 0 {
                    rows.push(d);
                }
                let x = self.fresh(if self.sw_proved { lvl } else { self.vd(ct) }, d);
                lvl += 1;
                ct = self.pi_cod(ct, x)?;
                k -= 1;
            }
            for d in rows {
                let td = self.infer_val_p(d)?;
                let w = self.whnf(td)?;
                if self.tag(w) != V_SORT {
                    return Err(inv(&M_SORT));
                }
                let u = self.vals[w as usize].a;
                if !self.zero_where_zero(gs, u) {
                    return Err(inv(&M_PROP));
                }
            }
        }
        self.guard_ok.put(key, if may_prop { 2 } else { 1 });
        Ok(())
    }

    // ------------------------------------------------------------ inference on values
    /// The type of a value (infer-only grade; the value's origin was checked).
    /// `t` := the type of a value of type `t` applied to the VALUES `args` (no argument is checked).
    pub fn tel_apply(&mut self, t: &mut u32, args: &[u32]) -> R<()> {
        let n = args.len();
        let mut i = 0usize;
        while i < n {
            let w = self.ensure_pi(*t)?;
            let wv = self.vals[w as usize];
            if self.sw_tel && self.sw_trim && wv.tag == V_PI && self.nmask.g(wv.a as usize) & OVF == 0 {
                // walk the Pi nodes while they last
                let mut pn = wv.a;
                let mut j = 0usize;
                loop {
                    let x = self.nd[pn as usize];
                    if x.tag != N_PI || i + j >= n || self.nmask.g(x.b as usize) & OVF != 0 {
                        break;
                    }
                    pn = x.b;
                    j += 1;
                }
                if j > 0 {
                    *t = self.eval_n(pn, wv.b, &args[i..i + j])?;
                    i += j;
                    continue;
                }
            }
            *t = self.pi_cod(w, args[i])?;
            i += 1;
        }
        Ok(())
    }
    /// `infer_val` at a site where the proved machine itself uses the cheap grade.
    #[inline]
    pub fn infer_val_p(&mut self, v: u32) -> R<u32> {
        if self.cheap {
            self.infer_val_io(v)
        } else if self.sw_io & (IO_VAL | IO_PRV) != 0 {
            self.cheap = true;
            let r = self.infer_val_io(v);
            self.cheap = false;
            r
        } else {
            self.infer_val_full(v)
        }
    }
    #[inline]
    pub fn infer_val(&mut self, v: u32) -> R<u32> {
        if self.cheap {
            self.infer_val_io(v)
        } else if self.sw_io & IO_VAL != 0 {
            self.cheap = true;
            let r = self.infer_val_io(v);
            self.cheap = false;
            r
        } else {
            self.infer_val_full(v)
        }
    }
    /// `infer` at a site where round 6 used the cheap grade: cheap if `NM_IOGRADE` has the
    /// site's bit or the caller is itself inside a cheap inference; full otherwise.
    #[inline]
    pub fn infer_at(&mut self, n: u32, env: u32, site: u8) -> R<u32> {
        if self.cheap {
            self.infer(n, env, false)
        } else if self.sw_io & site != 0 {
            self.cheap = true;
            let r = self.infer(n, env, false);
            self.cheap = false;
            r
        } else {
            self.infer(n, env, true)
        }
    }
    pub fn infer_val_io(&mut self, v: u32) -> R<u32> {
        super::dep!(self, 2);
        let m = self.vm[v as usize].ty;
        if m != 0 {
            cnt!(self, tyv_hit);
            return Ok(m);
        }
        cnt!(self, tyv_miss);
        self.pv[PV_X_IOVAL] += 1;
        let x = self.vals[v as usize];
        let t = match x.tag {
            V_SORT => {
                let s = self.lv_succ(x.a);
                self.intern(V_SORT, s, 0, 0)
            }
            V_NAT => self.nat_type()?,
            V_BIG => self.big_type(x.a)?,
            V_STR => self.str_type()?,
            V_BYTES => self.bytes_type()?,
            V_CONST => self.const_type(x.a, x.b)?,
            V_VAR => x.b,
            V_LAM if self.io_strict => {
                self.pv[PV_IO_ERR] += 1;
                if self.pv[PV_IO_ERR] <= 3 && self.sw_stats {
                    eprintln!("NMIOERR lambda value {} ; ctx: {}", self.show(v, 3), std::backtrace::Backtrace::force_capture().to_string().lines().filter(|l| l.contains("nm::")).take(14).map(|l| l.trim().rsplit("::").next().unwrap_or("").to_string()).collect::<Vec<_>>().join(" < "));
                }
                return Err(inv(&M_FN));
            }
            V_THUNK if self.io_strict => {
                // inferIOStep: the spine's head VALUE decides
                let mut h = x.a;
                while self.nd[h as usize].tag == N_APP {
                    h = self.nd[h as usize].a;
                }
                let red = if h == x.a {
                    self.nd[h as usize].tag == N_LET
                } else {
                    let hv = self.eval(h, x.b)?;
                    let hx = self.vals[hv as usize];
                    // F2 (bit 32, a repair proposed to the proof side): any thunk at the head is forced by the cheap whnf_core
                    hx.tag == V_LAM || (hx.tag == V_THUNK && (self.sw_io & 32 != 0 || self.nd[hx.a as usize].tag == N_LET))
                };
                if !red {
                    self.pv[PV_IO_ERR + 1] += 1;
                    if self.pv[PV_IO_ERR + 1] <= 3 && self.sw_stats {
                        eprintln!("NMIOERR thunk head {} ; ctx: {}", self.show(v, 3), std::backtrace::Backtrace::force_capture().to_string().lines().filter(|l| l.contains("nm::")).take(14).map(|l| l.trim().rsplit("::").next().unwrap_or("").to_string()).collect::<Vec<_>>().join(" < "));
                    }
                    return Err(inv(&M_FN));
                }
                let r = self.whnf_core(v, true)?;
                if r == v {
                    return Err(internal("nm: a redex that does not move"));
                }
                self.infer_val_io(r)?
            }
            V_LAM => self.intern(V_LAMTY, x.a, x.b, 0),
            V_PI | V_THUNK => self.infer(x.a, x.b, false)?,
            V_LAMTY => {
                let d = self.pi_dom(v)?;
                let dt = self.infer_val(d)?;
                let u1 = self.ensure_sort(dt)?;
                let xv = self.fresh(x.vd, d);
                let c = self.pi_cod(v, xv)?;
                let ct = self.infer_val(c)?;
                let u2 = self.ensure_sort(ct)?;
                let l = self.lv_mk(L_IMAX, u1, u2);
                self.intern(V_SORT, l, 0, 0)
            }
            V_APP => {
                let mut t = self.infer_val(x.head)?;
                let args = self.args_of(v);
                self.tel_apply(&mut t, &args)?;
                t
            }
            V_PROJ => {
                let tp = self.infer_val(x.b)?;
                self.infer_proj(x.a, x.head, tp, x.b)?
            }
            _ => return Err(internal("nm: bad value (infer)")),
        };
        self.vm[v as usize].ty = t;
        Ok(t)
    }

    /// Full-grade typing of a value (the iota certificates).
    pub fn infer_val_full(&mut self, v: u32) -> R<u32> {
        ctx!("infer_val_full", v, 0);
        let saved = self.cheap;
        self.cheap = false;
        let r = self.infer_val_full_x(v);
        self.cheap = saved;
        ctx_pop!();
        r
    }
    pub fn infer_val_full_x(&mut self, v: u32) -> R<u32> {
        super::dep!(self, 2);
        let x = self.vals[v as usize];
        if x.flags & VF_FULL != 0 {
            let m = self.vm[v as usize].ty;
            if m != 0 {
                return Ok(m);
            }
            return self.infer_val_io(v);
        }
        let t = match x.tag {
            V_THUNK | V_PI => self.infer(x.a, x.b, true)?,
            V_LAM => {
                self.infer(x.a, x.b, true)?;
                self.intern(V_LAMTY, x.a, x.b, 0)
            }
            V_APP if self.sw_orgty && self.org.get(v as usize).copied().unwrap_or(0) != 0 && self.ev.get(self.org[v as usize]) == v => {
                // NM_ORGTY (round 9, a memo link): `v` is `eval(n, f)`; its full type is what the
                // node-level walk of `n` under `f` computes (table `tyt`), the same function
                let o = self.org[v as usize];
                self.pv[53] += 1;
                self.infer(o as u32, (o >> 32) as u32, true)?
            }
            V_APP => {
                let mut t = self.infer_val_full(x.head)?;
                let args = self.args_of(v);
                let mut og = Og::default();
                let lsp0 = self.lsp.len();
                if self.tag(t) == V_LAMTY && self.sw_lsub == 5 && self.sw_proved {
                    og = self.og_of_subject(x.head, t);
                }
                for &a in args.iter() {
                    let w = self.ensure_pi(t)?;
                    let ta = self.infer_val_full(a)?;
                    let d = self.pi_dom(w)?;
                    if ta != d && !self.check_ty(self.vd(a), ta, d)? {
                        return Err(inv(&M_APP_MISMATCH));
                    }
                    t = self.pi_cod_walk(w, a, &mut og)?;
                }
                if self.sw_lsub >= 3 {
                    if og.s != 0 && og.s == t && self.sw_lsub == 5 && self.sw_proved {
                        self.og_store(((v as u64) << 32) | 0xffff_ffff, og, lsp0);
                    } else {
                        self.lsp.truncate(lsp0);
                    }
                }
                t
            }
            V_PROJ => {
                let tp = self.infer_val_full(x.b)?;
                if self.sw_proved {
                    self.infer_proj(x.a, x.head, tp, x.b)?
                } else {
                    self.infer_val_io(v)?
                }
            }
            V_LAMTY => {
                // the type of a lambda closure: the lambda itself is checked at the full grade
                self.pv[PV_LT_INFER] += 1;
                self.infer(x.a, x.b, true)?;
                self.infer_val_io(v)?
            }
            _ => self.infer_val_io(v)?,
        };
        self.vals[v as usize].flags |= VF_FULL;
        if self.sw_proved && self.vm[v as usize].ty == 0 {
            self.vm[v as usize].ty = t;
        }
        Ok(t)
    }

    // ---- stored-data readers (con-leche PropRead): 1 = a proof, 2 = not a proof, 0 = unknown
    pub fn zclass(&self, l: u32) -> u8 {
        match self.zeroness(l) {
            None => 2,
            Some(ps) => {
                if ps.is_empty() {
                    1
                } else if self.zstrict {
                    0 // a proposition at some level assignments only
                } else {
                    2
                }
            }
        }
    }
    /// The class of the members of `I.{ls} a_1 .. a_n` (a type former applied to n arguments).
    pub fn head_type_class(&mut self, i: u32, ls: u32, n: u32) -> R<u8> {
        if self.kind(i)? == K_NONE {
            return Ok(0);
        }
        let (ty, lps, nlps, ar, rs) = {
            let ci = &self.cinfo[i as usize];
            (ci.ty, ci.lps, ci.nlps, ci.pi_arity, ci.res_sort)
        };
        if self.ll_len(ls) != nlps || n > ar {
            return Ok(0);
        }
        let u = if n == ar {
            if rs == NONE32 {
                return Ok(0);
            }
            rs
        } else {
            let mut t = ty;
            for _ in 0..n {
                t = self.nd[t as usize].b;
            }
            if self.nd[t as usize].tag != N_SORT {
                return Ok(0);
            }
            self.nd[t as usize].a
        };
        let inst = self.inst_mk(lps, ls);
        let l = self.linst(u, inst);
        Ok(self.zclass(l))
    }
    /// The class of the members of the type `t` (a node under level instance `inst`);
    /// bound variables below `d` are the telescope `root`'s, the rest are read in `fr` (0: none).
    pub fn type_class_node(&mut self, root: u32, mut t: u32, inst: u32, fr: u32) -> R<u8> {
        let mut d = 0u32;
        while self.nd[t as usize].tag == N_PI {
            t = self.nd[t as usize].b;
            d += 1;
        }
        if self.nd[t as usize].tag == N_SORT {
            return Ok(2);
        }
        let mut n = 0u32;
        let mut h = t;
        while self.nd[h as usize].tag == N_APP {
            h = self.nd[h as usize].a;
            n += 1;
        }
        let hn = self.nd[h as usize];
        match hn.tag {
            N_CONST => {
                let ls = self.lsinst(hn.b, inst);
                self.head_type_class(hn.a, ls, n)
            }
            N_BVAR => {
                if hn.a < d {
                    // the binder's domain, n binders peeled, must end in a sort
                    let mut r = root;
                    for _ in 0..(d - 1 - hn.a) {
                        r = self.nd[r as usize].b;
                    }
                    let mut dm = self.nd[r as usize].a;
                    for _ in 0..n {
                        if self.nd[dm as usize].tag != N_PI {
                            return Ok(0);
                        }
                        dm = self.nd[dm as usize].b;
                    }
                    if self.nd[dm as usize].tag != N_SORT {
                        return Ok(0);
                    }
                    let l = self.linst(self.nd[dm as usize].a, inst);
                    Ok(self.zclass(l))
                } else if fr != 0 {
                    let v = self.fr_lookup(fr, hn.a - d);
                    if v == 0 {
                        return Ok(0);
                    }
                    self.applied_type_class(v, n)
                } else {
                    Ok(0)
                }
            }
            _ => Ok(0),
        }
    }
    /// The class of the members of `v a_1 .. a_n`, `v` a value that is a type former.
    pub fn applied_type_class(&mut self, v: u32, n: u32) -> R<u8> {
        let x = self.vals[v as usize];
        match x.tag {
            V_CONST => self.head_type_class(x.a, x.b, n),
            V_APP => {
                let h = self.vals[x.head as usize];
                match h.tag {
                    V_CONST => self.head_type_class(h.a, h.b, n + x.nargs as u32),
                    V_VAR => self.var_applied_class(h.b, n + x.nargs as u32),
                    _ => Ok(0),
                }
            }
            V_VAR => self.var_applied_class(x.b, n),
            V_SORT if n == 0 => Ok(2),
            V_PI if n == 0 => self.type_class_node(x.a, x.a, self.fw[x.b as usize], x.b),
            V_THUNK if n == 0 && self.nd[x.a as usize].tag == N_APP => {
                self.type_class_node(x.a, x.a, self.fw[x.b as usize], x.b)
            }
            _ => Ok(0),
        }
    }
    /// A variable of type `ty` applied to n arguments is a type; the class of its members.
    pub fn var_applied_class(&mut self, ty: u32, n: u32) -> R<u8> {
        let x = self.vals[ty as usize];
        if x.tag == V_SORT && n == 0 {
            return Ok(self.zclass_sort_members(x.a));
        }
        if x.tag != V_PI {
            return Ok(0);
        }
        let mut t = x.a;
        for _ in 0..n {
            if self.nd[t as usize].tag != N_PI {
                return Ok(0);
            }
            t = self.nd[t as usize].b;
        }
        if self.nd[t as usize].tag != N_SORT {
            return Ok(0);
        }
        let l = self.linst(self.nd[t as usize].a, self.fw[x.b as usize]);
        Ok(self.zclass(l))
    }
    #[inline]
    pub fn zclass_sort_members(&self, l: u32) -> u8 {
        // a variable `A : Sort l`: its members are proofs iff l is zero
        self.zclass(l)
    }
    /// The class of a term whose syntactic head is in node `n` under `fr`.
    pub fn term_class_node(&mut self, mut n: u32, fr: u32) -> R<u8> {
        let mut d = 0u32;
        loop {
            let nd = self.nd[n as usize];
            match nd.tag {
                N_APP => n = nd.a,
                N_LAM => {
                    n = nd.b;
                    d += 1;
                }
                N_LET => {
                    n = nd.c;
                    d += 1;
                }
                N_CONST => {
                    let ls = self.lsinst(nd.b, self.fw[fr as usize]);
                    return self.const_class(nd.a, ls);
                }
                N_BVAR => {
                    if nd.a < d {
                        return Ok(0);
                    }
                    let v = self.fr_lookup(fr, nd.a - d);
                    if v == 0 {
                        return Ok(0);
                    }
                    return self.fast_class(v);
                }
                N_SORT | N_PI | N_NAT | N_BIG | N_STR | N_BYTES => return Ok(2),
                N_PROJ => return self.proj_class(nd.a, nd.c),
                _ => return Ok(0),
            }
        }
    }
    pub fn proj_class(&mut self, s: u32, i: u32) -> R<u8> {
        if !self.tbl(s)? {
            return Ok(0);
        }
        let (nf, body) = {
            let tb = self.cinfo[s as usize].tbl.as_ref().unwrap();
            (tb.nf, tb.bodies.get(i as usize).copied().unwrap_or(0))
        };
        if i >= nf || body == 0 {
            return Ok(0);
        }
        // only the level-independent "never a proposition" answer
        let mut t = body;
        while self.nd[t as usize].tag == N_PI {
            t = self.nd[t as usize].b;
        }
        if self.nd[t as usize].tag == N_SORT {
            return Ok(2);
        }
        let mut n = 0u32;
        let mut h = t;
        while self.nd[h as usize].tag == N_APP {
            h = self.nd[h as usize].a;
            n += 1;
        }
        let hn = self.nd[h as usize];
        if hn.tag == N_CONST && self.kind(hn.a)? != K_NONE {
            let ci = &self.cinfo[hn.a as usize];
            if n == ci.pi_arity && ci.res_sort != NONE32 && self.lv_never_zero(ci.res_sort) {
                return Ok(2);
            }
        }
        Ok(0)
    }
    /// The class of `c.{us} args` at any arity, from `c`'s stored type.
    pub fn const_class(&mut self, c: u32, us: u32) -> R<u8> {
        if self.kind(c)? == K_NONE {
            return Ok(0);
        }
        let (ty, lps, nlps) = {
            let ci = &self.cinfo[c as usize];
            (ci.ty, ci.lps, ci.nlps)
        };
        if self.ll_len(us) != nlps {
            return Ok(0);
        }
        if nlps == 0 {
            let st = self.cinfo[c as usize].pd_state;
            if st != 0 {
                return Ok(st - 1);
            }
        }
        let inst = self.inst_mk(lps, us);
        let r = self.type_class_node(ty, ty, inst, 0)?;
        if nlps == 0 {
            self.cinfo[c as usize].pd_state = r + 1;
        }
        Ok(r)
    }
    pub fn fast_class(&mut self, v: u32) -> R<u8> {
        let x = self.vals[v as usize];
        let c = x.flags & VF_CLASS;
        if c != 0 && (c == 1 || !self.zstrict || x.flags & VF_NEVER != 0) {
            return Ok(c);
        }
        let r = match x.tag {
            V_SORT | V_PI | V_LAMTY | V_NAT | V_BIG | V_STR | V_BYTES => 2,
            _ if !self.sw_pifast => 0,
            V_CONST => self.const_class(x.a, x.b)?,
            V_APP => self.fast_class(x.head)?,
            V_VAR => self.applied_type_class(x.b, 0)?,
            V_PROJ => self.proj_class(x.a, x.head)?,
            V_THUNK | V_LAM => self.term_class_node(x.a, x.b)?,
            _ => 0,
        };
        if r != 0 {
            self.vals[v as usize].flags |= r;
            if r == 2 && self.zstrict {
                self.vals[v as usize].flags |= VF_NEVER;
            }
        }
        Ok(r)
    }
    /// 1: a proof at every level assignment; 2: at none; 0: unknown or at some only.
    pub fn strict_class(&mut self, v: u32) -> R<u8> {
        let fl = self.vals[v as usize].flags;
        if fl & VF_CLASS == 1 {
            return Ok(1);
        }
        if fl & VF_NEVER != 0 {
            return Ok(2);
        }
        if fl & VF_CLASS == 0 && !self.sw_pifast {
            // without the readers: only the tags that are never proofs
        }
        let saved = self.zstrict;
        self.zstrict = true;
        let r = self.fast_class(v);
        self.zstrict = saved;
        r
    }
    /// `propTypeM`: by the FULL type of `t`.
    pub fn is_prop_type_full(&mut self, t: u32) -> R<bool> {
        let tt = self.infer_val_full(t)?;
        if self.tag(tt) == V_LAMTY {
            return Ok(false);
        }
        let w = self.whnf(tt)?;
        if self.tag(w) != V_SORT {
            return Ok(false);
        }
        let l = self.vals[w as usize].a;
        Ok(self.lv_eq(l, 0))
    }
    pub fn is_prop_type(&mut self, t: u32) -> R<bool> {
        let tt = self.infer_val(t)?;
        let w = self.whnf(tt)?;
        if self.tag(w) != V_SORT {
            return Ok(false);
        }
        let l = self.vals[w as usize].a;
        Ok(self.lv_eq(l, 0))
    }
    /// `isProofM`: by full rows of the subject and of its type; `false` at a lambda type.
    pub fn is_proof_full(&mut self, v: u32) -> R<bool> {
        let fl = self.vals[v as usize].flags;
        if fl & VF_PRF != 0 {
            return Ok(fl & VF_PRFT != 0);
        }
        if self.sw_xr & super::cp::XR_PFILTER != 0 && self.sw_io != 0 {
            // the cheap grade as a filter: "not a proof" carries no claim; a "proof" is then backed by the full rows
            if self.io_strict && self.tag(v) == V_LAM {
                self.vals[v as usize].flags |= VF_PRF;
                return Ok(false);
            }
            // F1 (NM_IOGRADE bit 32, a repair proposed to the proof side): the filter looks at
            // the cheap whnf_core of the subject, so a beta-redex that is a lambda answers "no"
            let v0 = v;
            let v = if self.sw_io & 32 != 0 { self.whnf_core(v, true)? } else { v };
            if self.sw_io & 32 != 0 && self.tag(v) == V_LAM {
                self.vals[v0 as usize].flags |= VF_PRF;
                return Ok(false);
            }
            let saved = self.cheap;
            self.cheap = true;
            let r = match self.infer_val_io(v) {
                Ok(t) if self.tag(t) == V_LAMTY => Ok(false),
                Ok(t) => self.is_prop_type(t),
                Err(e) => Err(e),
            };
            self.cheap = saved;
            let v = v0;
            if !r? {
                self.vals[v as usize].flags |= VF_PRF;
                return Ok(false);
            }
            self.pv[PV_PROOF_TRUE] += 1;
        }
        self.pv[PV_ISPROOF_FULL] += 1;
        let i0 = if self.pi_depth == 0 { super::hook::instr_now() } else { 0 };
        self.pi_depth += 1;
        let r = self.is_proof_full0(v);
        self.pi_depth -= 1;
        if self.pi_depth == 0 {
            self.c.i_isproof += super::hook::instr_now() - i0;
        }
        let r = r?;
        self.vals[v as usize].flags |= if r { VF_PRF | VF_PRFT } else { VF_PRF };
        Ok(r)
    }
    pub fn is_proof_full0(&mut self, v: u32) -> R<bool> {
        ctx!("is_proof_full0", v, 0);
        let r = self.is_proof_full0_x(v);
        ctx_pop!();
        r
    }
    pub fn is_proof_full0_x(&mut self, v: u32) -> R<bool> {
        let t = self.infer_val_full(v)?;
        if self.tag(t) == V_LAMTY {
            self.pv[PV_PROOF_LT] += 1;
            return Ok(false);
        }
        let tt = self.infer_val_full(t)?;
        if self.tag(tt) == V_LAMTY {
            self.pv[PV_PROOF_LT] += 1;
            return Ok(false);
        }
        let w = self.whnf(tt)?;
        if self.tag(w) != V_SORT {
            return Ok(false);
        }
        let l = self.vals[w as usize].a;
        Ok(self.lv_eq(l, 0))
    }
    /// `readProof` exactly as proved (PROOF-ARCH 18.2, `NM/Reader.lean`): 1 = a proof, 2 = not a
    /// proof, 0 = unknown.  Only the HEAD VALUE of a spine is read; no descent through a lambda
    /// or a `let`, no Pi-typed variable, a bound head (a spine or a thunk at the head) at most
    /// `k` times.
    pub fn read_proof(&mut self, v: u32, k: u32) -> R<u8> {
        if k == 0 {
            return Ok(0);
        }
        let x = self.vals[v as usize];
        let h = match x.tag {
            V_APP => x.head,
            V_THUNK => {
                let mut hn = x.a;
                if self.nd[hn as usize].tag != N_APP {
                    return Ok(0);
                }
                while self.nd[hn as usize].tag == N_APP {
                    hn = self.nd[hn as usize].a;
                }
                match self.nd[hn as usize].tag {
                    N_LAM | N_LET => return Ok(0),
                    _ => self.eval(hn, x.b)?,
                }
            }
            _ => v,
        };
        let y = self.vals[h as usize];
        Ok(match y.tag {
            V_CONST => self.const_class(y.a, y.b)?,
            V_VAR => {
                let t = self.vals[y.b as usize];
                match t.tag {
                    V_SORT => 2,
                    V_VAR => {
                        let tt = self.vals[t.b as usize];
                        if tt.tag == V_SORT {
                            self.zclass(tt.a)
                        } else {
                            0
                        }
                    }
                    V_CONST => self.head_type_class(t.a, t.b, 0)?,
                    V_APP => {
                        let th = self.vals[t.head as usize];
                        if th.tag == V_CONST {
                            self.head_type_class(th.a, th.b, t.nargs as u32)?
                        } else {
                            0
                        }
                    }
                    _ => 0,
                }
            }
            V_PROJ => self.proj_class(y.a, y.head)?,
            V_SORT | V_PI | V_NAT | V_BIG | V_STR | V_BYTES => 2,
            V_APP | V_THUNK if h != v => self.read_proof(h, k - 1)?,
            _ => 0,
        })
    }
    pub fn is_proof(&mut self, v: u32) -> R<bool> {
        super::dep!(self, 6);
        if self.sw_proved && self.sw_pfull {
            if self.sw_pclass == 3 {
                // the proved reader, before the memo, the filter and the full rows; its answer
                // for `v` at the bound 8 is kept in the value's class bits
                let c = self.vals[v as usize].flags & VF_CLASS;
                let r = if c != 0 {
                    c
                } else {
                    let r = self.read_proof(v, 8)?;
                    self.vals[v as usize].flags |= r;
                    r
                };
                match r {
                    1 => return Ok(true),
                    2 => return Ok(false),
                    _ => return self.is_proof_full(v),
                }
            }
            if self.sw_pclass == 6 {
                // measurement: the head reader against round 6's readers
                let r = self.read_proof(v, 8)?;
                let saved = self.vals[v as usize].flags;
                let fc = self.fast_class(v)?;
                self.vals[v as usize].flags = saved;
                if r != 0 {
                    if fc == r {
                        self.pv[36] += 1;
                    } else if fc == 0 {
                        self.pv[37] += 1;
                    } else {
                        self.pv[38] += 1;
                    }
                } else if fc != 0 {
                    self.pv[39] += 1;
                } else {
                    self.pv[35] += 1;
                }
                let r = if r != 0 { r } else { fc };
                match r {
                    1 => return Ok(true),
                    2 => return Ok(false),
                    _ => return self.is_proof_full(v),
                }
            }
            if self.sw_pclass == 5 {
                // NM_PCLASS=5 (round 10; PROOF-ARCH 20.3 `readProof2`): the head reader, and where
                // it does not know, the reader on the readback (`proofPW(rb v)`), computed here by
                // round 6's node/value readers (`fast_class`; the equation is an L2 obligation)
                let c = self.vals[v as usize].flags & VF_CLASS;
                let mut r = c;
                if r == 0 {
                    r = self.read_proof(v, 8)?;
                    if r != 0 {
                        self.vals[v as usize].flags |= r;
                    } else {
                        r = self.fast_class(v)?;
                    }
                }
                match r {
                    1 => return Ok(true),
                    2 => return Ok(false),
                    _ => return self.is_proof_full(v),
                }
            }
            if self.sw_pclass == 4 {
                // NM_PCLASS=4 (round 9): the proved reader, then round 6's readers as a FILTER
                // that may only answer "not a proof" (no claim), then the memo, the cheap filter
                // and the full rows
                // (bit 128: the proved reader said "proof"; class bits 2: "not a proof" by
                // either; class bits 1 may be round 6's unproved "proof" and is not an answer)
                let fl = self.vals[v as usize].flags;
                if fl & 128 != 0 {
                    return Ok(true);
                }
                if fl & VF_CLASS == 2 {
                    return Ok(false);
                }
                let r = self.read_proof(v, 8)?;
                if r == 1 {
                    self.vals[v as usize].flags |= 128;
                    return Ok(true);
                }
                if r == 2 {
                    let f = &mut self.vals[v as usize].flags;
                    *f = (*f & !VF_CLASS) | 2;
                    return Ok(false);
                }
                if self.fast_class(v)? == 2 {
                    return Ok(false);
                }
                return self.is_proof_full(v);
            }
            if self.sw_pclass != 0 {
                match self.fast_class(v)? {
                    1 if self.sw_pclass == 2 => return Ok(true),
                    2 => return Ok(false),
                    _ => {}
                }
            }
            return self.is_proof_full(v);
        }
        match self.fast_class(v)? {
            1 => return Ok(true),
            2 => return Ok(false),
            _ => {}
        }
        cnt!(self, is_proof_slow);
        let i0 = if self.pi_depth == 0 { super::hook::instr_now() } else { 0 };
        self.pi_depth += 1;
        let t = self.infer_val(v);
        self.pi_depth -= 1;
        if self.pi_depth == 0 {
            self.c.i_isproof += super::hook::instr_now() - i0;
        }
        let t = t?;
        let r = self.is_prop_type(t)?;
        self.vals[v as usize].flags |= if r { 1 } else { 2 };
        Ok(r)
    }
    pub fn proof_irrel(&mut self, a: u32, b: u32) -> R<bool> {
        if !self.is_proof(a)? {
            return Ok(false);
        }
        let ta = self.infer_val(a)?;
        let tb = self.infer_val(b)?;
        self.conv_ty(ta, tb)
    }

    // ------------------------------------------------------------ conversion
    #[inline]
    pub fn conv(&mut self, a: u32, b: u32) -> R<bool> {
        self.conv_t(a, b, 0)
    }
    #[inline]
    pub fn conv_ty(&mut self, a: u32, b: u32) -> R<bool> {
        self.conv_t(a, b, TYF)
    }
    #[inline]
    pub fn uf_eq(&mut self, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        if self.sw_uf == 0 {
            return false;
        }
        self.find(a) == self.find(b)
    }

    pub fn conv_t(&mut self, a: u32, b: u32, fl: u8) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        if self.sw_cp {
            return self.cv(a, b, 0);
        }
        cnt!(self, conv_calls);
        if self.sw_uf != 0 && self.find(a) == self.find(b) {
            cnt!(self, conv_uf);
            self.pv[PV_X_UF] += 1;
            return Ok(true);
        }
        let key = if a < b { ((a as u64) << 32) | b as u64 } else { ((b as u64) << 32) | a as u64 };
        let p = self.pos.get(key);
        if p == 2 || (p == 1 && fl & ST != 0) {
            if p == 1 {
                self.pv[PV_X_ST] += 1;
            }
            cnt!(self, conv_pos);
            return Ok(true);
        }
        if self.sw_neg && !self.eager {
            let n = self.neg.get(key);
            if n == 1 || (n == 2 && fl & ST == 0) {
                cnt!(self, conv_neg);
                return Ok(false);
            }
        }
        if self.syn_limit != 0 && self.syn_eq(a, b) {
            if p != 2 {
                self.pos.put(key, 2);
            }
            if self.sw_uf != 0 {
                self.union(a, b);
            }
            return Ok(true);
        }
        if self.sw_trace > 0 {
            eprintln!("NMT{:w$}conv fl={} {}  =?=  {}", "", fl, self.show(a, self.sw_trace), self.show(b, self.sw_trace), w = self.tdepth);
            self.tdepth += 1;
        }
        let r = self.conv_main(a, b, fl);
        if self.sw_trace > 0 {
            self.tdepth -= 1;
            eprintln!("NMT{:w$}-> {:?}", "", r.as_ref().ok(), w = self.tdepth);
        }
        let r = r?;
        // round 6: a lambda's type is a "type value" only: it never enters the union-find
        // (NM_LTX=1); with NM_LTX=2 it is no key of the pair caches either
        let lt = self.sw_ltx != 0 && (self.tag(a) == V_LAMTY || self.tag(b) == V_LAMTY);
        if lt && self.sw_ltx == 2 {
            return Ok(r);
        }
        if r {
            cnt!(self, conv_true);
            if p != 2 {
                self.pos.put(key, if fl & ST != 0 && p != 2 { 1 } else { 2 });
            }
            let closed = self.vals[a as usize].vd == 0 && self.vals[b as usize].vd == 0;
            if fl & UP != 0 {
                if closed {
                    cnt!(self, pos_up_closed);
                } else {
                    cnt!(self, pos_up_open);
                }
            } else {
                cnt!(self, pos_noup);
            }
            if !lt && (self.sw_uf == 2 || (self.sw_uf == 1 && fl & UP != 0 && closed)) {
                self.union(a, b);
            }
        } else {
            cnt!(self, conv_false);
            if !self.eager {
                self.neg.put(key, if fl & ST != 0 { 1 } else { 2 });
            }
        }
        Ok(r)
    }

    /// Same code under frames whose entries are convertible.
    pub fn same_closure(&mut self, a: u32, b: u32) -> R<bool> {
        let x = self.vals[a as usize];
        let y = self.vals[b as usize];
        if x.tag != y.tag {
            return Ok(false);
        }
        let (fa, fb);
        if x.tag == V_LAMTY && !self.sw_samelt {
            // a lambda's TYPE is not a function of the frame entries' values (it depends on their
            // types): no congruence from entry equality; Pi congruence decides
            return Ok(false);
        }
        if x.tag == V_THUNK || x.tag == V_LAM || x.tag == V_PI || x.tag == V_LAMTY {
            if x.a != y.a {
                return Ok(false);
            }
            fa = x.b as usize;
            fb = y.b as usize;
        } else if x.tag == V_APP && self.sw_strict != 0 && (!self.sw_samep || self.sw_samepa) {
            let oa = self.org.get(a as usize).copied().unwrap_or(0);
            let ob = self.org.get(b as usize).copied().unwrap_or(0);
            if oa == 0 || ob == 0 || oa as u32 != ob as u32 {
                return Ok(false);
            }
            fa = (oa >> 32) as usize;
            fb = (ob >> 32) as usize;
            if self.sw_samep {
                // sameOrg as proved (18.5): the origin is a hint; the rule re-evaluates (here a
                // read of the `ev` memo, which is where the origin was written) and the recorded
                // frame must be in scope where the value is (`OrgOk` by the vd test)
                if self.ev.get(oa) != a || self.ev.get(ob) != b || self.fw[fa + 1] > x.vd || self.fw[fb + 1] > y.vd {
                    return Ok(false);
                }
            }
        } else {
            return Ok(false);
        }
        if self.fw[fa] != self.fw[fb]
            || self.fw[fa + 2] != self.fw[fb + 2]
            || self.fw[fa + 3] != self.fw[fb + 3]
            || self.fw[fa + 4] != self.fw[fb + 4]
            || self.fw[fa + 5] != self.fw[fb + 5]
        {
            return Ok(false);
        }
        let n = self.fw[fa + 5] as usize;
        let mut pend: Vec<(u32, u32)> = Vec::new();
        for k in 0..n {
            let (p, q) = (self.fw[fa + FH + k], self.fw[fb + FH + k]);
            if !self.uf_eq(p, q) {
                if !self.sw_same {
                    return Ok(false);
                }
                pend.push((p, q));
            }
        }
        if pend.is_empty() {
            return Ok(true);
        }
        if self.sw_samep && self.sw_samek != 0 && pend.len() > self.sw_samek as usize {
            // NM_SAMEK (round 9, a gate without a claim): the congruence is not tried when
            // more than k entries differ
            return Ok(false);
        }
        self.pv[54] += 1;
        self.pv[55] += pend.len() as u64;
        cnt!(self, same_try);
        if self.sw_sip {
            // NM_SIP (round 10; a gate without a claim): an attempt on a pair whose attempt is in
            // progress does not apply.  Without it `(g x, h x)` with origins `(f y, [g, x])`,
            // `(f y, [h, x])` asks for `(g, h)`, whose typed lambda rule at the fresh variable
            // `x` asks for `(g x, h x)` again (cslib, origins written at beta only)
            for k in 0..self.sip.len() {
                if self.sip[k] == (a, b) {
                    self.pv[61] += 1;
                    return Ok(false);
                }
            }
            let l = self.sip.len();
            self.sip.push((a, b));
            let r = self.same_entries(pend);
            self.sip.truncate(l);
            return r;
        }
        self.same_entries(pend)
    }
    fn same_entries(&mut self, pend: Vec<(u32, u32)>) -> R<bool> {
        for (p, q) in pend {
            if self.sw_samep {
                // provable form: both entries typed at the full grade, then the unconditional comparison
                // (counters: entries typed / of which a type-memo hit, PROOF-ARCH 20.5 item 1)
                self.pv[33] += 2;
                self.pv[34] += (self.vals[p as usize].flags & VF_FULL != 0) as u64 + (self.vals[q as usize].flags & VF_FULL != 0) as u64;
                self.infer_val_full(p)?;
                self.infer_val_full(q)?;
                if self.is_proof(p)? && self.is_proof(q)? {
                    continue;
                }
                let saved = self.cu_full;
                self.cu_full = true;
                let r = self.conv_u(p, q);
                self.cu_full = saved;
                if !r? {
                    return Ok(false);
                }
                continue;
            }
            if !self.sw_sameh {
                if !self.conv_t(p, q, 0)? {
                    return Ok(false);
                }
                continue;
            }
            // the entries must be EQUAL (not merely "equal unless one is a proof"): both proofs
            // at every level assignment, or both never proofs and convertible, or members of
            // one type and convertible
            let cp = self.strict_class(p)?;
            let cq = self.strict_class(q)?;
            if cp == 1 && cq == 1 {
                cnt!(self, same_pp);
                continue;
            }
            if cp == 2 && cq == 2 {
                cnt!(self, same_nn);
                if !self.conv_t(p, q, 0)? {
                    return Ok(false);
                }
                continue;
            }
            cnt!(self, same_ty);
            if self.sw_cp {
                // untyped; a lambda on either side goes through the unconditional comparison
                if !self.cv(p, q, 0)? {
                    return Ok(false);
                }
                continue;
            }
            let r = self.infer_val(p);
            let tp = match self.soft(r)? {
                Some(t) => t,
                None => return Ok(false),
            };
            let r = self.infer_val(q);
            let tq = match self.soft(r)? {
                Some(t) => t,
                None => return Ok(false),
            };
            if !self.conv_ty(tp, tq)? {
                return Ok(false);
            }
            if !(if self.sw_cp { self.cv(p, q, tp)? } else { self.conv_t(p, q, ST)? }) {
                return Ok(false);
            }
        }
        cnt!(self, same_ok);
        self.pv[PV_X_SAME] += 1;
        Ok(true)
    }

    pub fn conv_main(&mut self, a: u32, b: u32, fl: u8) -> R<bool> {
        ctx!("conv_main", a, b);
        let r = self.conv_main_x(a, b, fl);
        ctx_pop!();
        r
    }
    pub fn conv_main_x(&mut self, a: u32, b: u32, fl: u8) -> R<bool> {
        if self.sw_proved && (self.tag(a) == V_LAMTY || self.tag(b) == V_LAMTY) {
            return self.conv_lamty(a, b);
        }
        if self.same_closure(a, b)? {
            cnt!(self, conv_quick);
            return Ok(true);
        }
        // proof irrelevance, on the unreduced sides (types are never proofs)
        let pr = if fl & TY == 0 {
            let r = self.is_proof(a);
            self.soft(r)? == Some(true)
        } else {
            self.pv[PV_X_TY] += 1;
            false
        };
        if pr {
            if self.sw_pi1 {
                return Ok(true);
            }
            let ta = self.infer_val(a)?;
            let tb = self.infer_val(b)?;
            return self.conv_ty(ta, tb);
        }
        let a1 = self.whnf_core(a, true)?;
        let b1 = self.whnf_core(b, true)?;
        if (a1 != a || b1 != b) && self.uf_eq(a1, b1) {
            cnt!(self, conv_quick);
            return Ok(true);
        }
        self.lazy_delta(a1, b1, fl)
    }

    #[inline]
    pub fn is_lit_tag(t: u8) -> bool {
        t == V_NAT || t == V_BIG
    }
    pub fn nat_zero_like(&self, v: u32) -> bool {
        let x = &self.vals[v as usize];
        (x.tag == V_NAT && x.a == 0) || (x.tag == V_CONST && x.a == self.p.nat_zero && x.b == 0)
    }
    pub fn nat_pred_of(&mut self, v: u32) -> Option<u32> {
        let x = self.vals[v as usize];
        match x.tag {
            V_NAT if x.a > 0 => Some(self.intern(V_NAT, x.a - 1, 0, 0)),
            V_BIG => {
                let n = nat::pred(&self.nats[x.a as usize]);
                Some(self.mk_nat(n))
            }
            V_APP if x.nargs == 1 => {
                let h = self.vals[x.head as usize];
                if h.tag == V_CONST && h.a == self.p.nat_succ && h.b == 0 {
                    Some(x.b)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub fn arg_flags(&mut self, a: u32, fl: u8) -> R<u8> {
        let h = self.vals[self.head_of(a) as usize];
        let st = match h.tag {
            V_VAR => true,
            V_CONST => self.kind(h.a)? != K_REC,
            _ => false,
        };
        if !st {
            return Ok(0);
        }
        let mut r = ST;
        if fl & UP != 0 && (fl & TY != 0 || (if self.sw_upstrict { self.strict_class(a)? } else { self.fast_class(a)? }) == 2) {
            r |= UP;
        }
        Ok(r)
    }
    /// Pairwise comparison of two spines' arguments (same count).
    pub fn args_conv(&mut self, a: u32, b: u32, fl: u8, rev: bool) -> R<bool> {
        if self.nargs(a) != self.nargs(b) {
            return Ok(false);
        }
        let af = self.arg_flags(a, fl)?;
        if rev {
            let n = self.nargs(a) as usize;
            let (oa, ob) = (self.vals[a as usize].a as usize, self.vals[b as usize].a as usize);
            for k in (0..n).rev() {
                let (p, q) = (self.sp[oa + k], self.sp[ob + k]);
                if p != q && !self.conv_t(p, q, af)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        self.args_conv_fwd(a, b, af)
    }
    /// Same-head congruence under a step budget; running out of budget means "undecided" (false).
    pub fn args_conv_probe(&mut self, a: u32, b: u32, fl: u8) -> R<bool> {
        if self.fuel != u64::MAX {
            return self.args_conv(a, b, fl, self.sw_prev);
        }
        self.fuel = self.sw_abbrev;
        let r = self.args_conv(a, b, fl, self.sw_prev);
        self.fuel = u64::MAX;
        match r {
            Err(_) if self.probe_out => {
                self.probe_out = false;
                cnt!(self, probe_out);
                Ok(false)
            }
            r => r,
        }
    }
    pub fn args_conv_fwd(&mut self, x: u32, y: u32, af: u8) -> R<bool> {
        if x == y {
            return Ok(true);
        }
        let n = self.nargs(x) as usize;
        let (oa, ob) = (self.vals[x as usize].a as usize, self.vals[y as usize].a as usize);
        for k in 0..n {
            let (p, q) = (self.sp[oa + k], self.sp[ob + k]);
            if p != q && !self.conv_t(p, q, af)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The stuck side of a one-sided delta step: a String literal against `String.ofList _`
    /// expands; a projection-headed term gets the full whnf-core.
    pub fn one_sided(&mut self, s: u32, u: u32) -> R<Option<u32>> {
        let xs = self.vals[s as usize];
        if xs.tag == V_STR {
            let xu = self.vals[u as usize];
            let p = self.p.clone();
            if xu.tag == V_APP
                && xu.nargs == 1
                && self.fe().str_lit
                && self.str_table_ok()?
                && self.kind(p.string_of_list)? == K_DEFN
                && self.kind(p.char_of_nat)? == K_DEFN
                && self.kind(p.char_)? != K_NONE
            {
                let h = self.vals[xu.head as usize];
                if h.tag == V_CONST && h.a == self.p.string_of_list && h.b == 0 {
                    return Ok(Some(self.str_lit_of_list(xs.a)?));
                }
            }
            return Ok(None);
        }
        if self.tag(self.head_of(s)) == V_PROJ {
            let s2 = self.whnf_core(s, false)?;
            if s2 != s {
                return Ok(Some(s2));
            }
        }
        Ok(None)
    }

    pub fn lazy_delta(&mut self, mut a: u32, mut b: u32, fl: u8) -> R<bool> {
        loop {
            cnt!(self, conv_lazy_steps);
            let (ta, tb) = (self.tag(a), self.tag(b));
            if ta == V_SORT && tb == V_SORT {
                let (x, y) = (self.vals[a as usize].a, self.vals[b as usize].a);
                return Ok(self.lv_eq(x, y));
            }
            if self.is_pi_like(a) && self.is_pi_like(b) {
                return self.conv_pi(a, b);
            }
            if ta == V_LAM && tb == V_LAM {
                return self.conv_lam(a, b, fl);
            }
            if (Self::is_lit_tag(ta) && Self::is_lit_tag(tb)) || (ta == V_STR && tb == V_STR) || (ta == V_BYTES && tb == V_BYTES) {
                return Ok(false);
            }
            // Nat offsets
            if self.fe().nat_lit && (Self::is_lit_tag(ta) || Self::is_lit_tag(tb)) {
                if self.nat_zero_like(a) && self.nat_zero_like(b) {
                    return Ok(true);
                }
                if let Some(pa) = self.nat_pred_of(a) {
                    if let Some(pb) = self.nat_pred_of(b) {
                        return self.conv_t(pa, pb, 0);
                    }
                }
            }
            if self.eager || (self.vals[a as usize].vd == 0 && self.vals[b as usize].vd == 0) {
                if let Some(a2) = self.reduce_nat(a)? {
                    a = self.whnf_core(a2, true)?;
                    if self.uf_eq(a, b) {
                        return Ok(true);
                    }
                    continue;
                }
                if let Some(b2) = self.reduce_nat(b)? {
                    b = self.whnf_core(b2, true)?;
                    if self.uf_eq(a, b) {
                        return Ok(true);
                    }
                    continue;
                }
            } else if self.sw_natopen != 0 {
                // one side open: a closed side is computed as usual; an open side is read under a step budget,
                // and only against a numeral
                let (ca, cb) = (self.vals[a as usize].vd == 0, self.vals[b as usize].vd == 0);
                let ra = if ca {
                    self.reduce_nat(a)?
                } else if Self::is_lit_tag(tb) {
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
                    if self.uf_eq(a, b) {
                        return Ok(true);
                    }
                    continue;
                }
                let rb = if cb {
                    self.reduce_nat(b)?
                } else if Self::is_lit_tag(ta) {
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
                    if self.uf_eq(a, b) {
                        return Ok(true);
                    }
                    continue;
                }
            }
            let ua = self.unfoldable(a)?;
            let ub = self.unfoldable(b)?;
            if unsafe { super::hook::WATCH } {
                if let Ok(w) = std::env::var("NM_WCONST") {
                    let ha = self.vals[self.head_of(a) as usize];
                    let hb = self.vals[self.head_of(b) as usize];
                    let na = if ha.tag == V_CONST { self.cname(ha.a) } else { format!("tag{}", ha.tag) };
                    let nb = if hb.tag == V_CONST { self.cname(hb.a) } else { format!("tag{}", hb.tag) };
                    if na == w || nb == w {
                        eprintln!("NWL {} {} | {:?} {:?} | {}  =?=  {}", na, nb, ua, ub, self.show(a, 5), self.show(b, 5));
                    }
                }
            }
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
                        if ca == cb && (reg || self.sw_abbrev != 0) && ta == V_APP && tb == V_APP && self.nargs(a) == self.nargs(b) {
                            let key = if a < b { ((a as u64) << 32) | b as u64 } else { ((b as u64) << 32) | a as u64 };
                            if self.spf.get(key) == 0 {
                                cnt!(self, conv_spine);
                                let (la, lb) = (self.vals[self.head_of(a) as usize].b, self.vals[self.head_of(b) as usize].b);
                                if self.lvs_eq(la, lb) && (if reg { self.args_conv(a, b, fl, self.sw_rrev)? } else { self.args_conv_probe(a, b, fl)? }) {
                                    if !reg {
                                        self.pv[PV_X_ABBREV] += 1;
                                    }
                                    cnt!(self, conv_spine_ok);
                                    return Ok(true);
                                }
                                self.spf.put(key, 1);
                                if unsafe { super::hook::WATCH } && std::env::var("NM_WARGS").is_ok() {
                                    let (xa, xb) = (self.args_of(a), self.args_of(b));
                                    for i in 0..xa.len() {
                                        let r = xa[i] == xb[i] || self.conv_t(xa[i], xb[i], 0)?;
                                        if !r {
                                            eprintln!("NWA {} arg{} FAIL {}  =/=  {}", self.cname(ca), i, self.show(xa[i], 7), self.show(xb[i], 7));
                                        }
                                    }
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
            if self.uf_eq(a, b) {
                return Ok(true);
            }
        }
        cnt!(self, conv_stuck);
        let (xa, xb) = (self.vals[a as usize], self.vals[b as usize]);
        if xa.tag == V_CONST && xb.tag == V_CONST && xa.a == xb.a && self.lvs_eq(xa.b, xb.b) {
            return Ok(true);
        }
        if xa.tag == V_PROJ && xb.tag == V_PROJ && xa.head == xb.head && xa.a == xb.a && self.conv_t(xa.b, xb.b, 0)? {
            return Ok(true);
        }
        let a2 = self.whnf_core(a, false)?;
        let b2 = self.whnf_core(b, false)?;
        if a2 != a || b2 != b {
            return self.conv_t(a2, b2, fl);
        }
        if xa.tag == V_APP && xb.tag == V_APP && xa.nargs == xb.nargs {
            let (ha, hb) = (xa.head, xb.head);
            let hok = if ha == hb {
                true
            } else {
                let (va, vb) = (self.vals[ha as usize], self.vals[hb as usize]);
                if va.tag == V_CONST && vb.tag == V_CONST {
                    va.a == vb.a && self.lvs_eq(va.b, vb.b)
                } else if va.tag == V_PROJ && vb.tag == V_PROJ {
                    self.conv_t(ha, hb, 0)?
                } else {
                    false
                }
            };
            if hok && self.args_conv(a, b, fl, false)? {
                return Ok(true);
            }
        }
        // eta
        if xa.tag == V_LAM && xb.tag != V_LAM {
            let r = self.try_eta(a, b, fl);
            if self.soft(r)? == Some(true) {
                return Ok(true);
            }
        } else if xb.tag == V_LAM && xa.tag != V_LAM {
            let r = self.try_eta(b, a, fl);
            if self.soft(r)? == Some(true) {
                return Ok(true);
            }
        }
        let r = self.try_receta(a, b, fl);
        if self.soft(r)? == Some(true) {
            self.pv[PV_X_RECETA] += 1;
            return Ok(true);
        }
        let r = self.try_receta(b, a, fl);
        if self.soft(r)? == Some(true) {
            self.pv[PV_X_RECETA] += 1;
            return Ok(true);
        }
        // structure eta
        let r = self.try_seta(a, b);
        if self.soft(r)? == Some(true) {
            cnt!(self, conv_seta);
            return Ok(true);
        }
        let r = self.try_seta(b, a);
        if self.soft(r)? == Some(true) {
            cnt!(self, conv_seta);
            return Ok(true);
        }
        if fl & TY == 0 {
            let r = self.try_unit(a, b);
            if self.soft(r)? == Some(true) {
                cnt!(self, conv_unit);
                self.pv[PV_X_UNIT] += 1;
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub fn conv_pi(&mut self, a: u32, b: u32) -> R<bool> {
        let da = self.pi_dom(a)?;
        let db = self.pi_dom(b)?;
        if !self.conv_t(da, db, TYF)? {
            return Ok(false);
        }
        cnt!(self, binders);
        let x = self.fresh(self.vd(a).max(self.vd(b)), db);
        let ca = self.pi_cod(a, x)?;
        let cb = self.pi_cod(b, x)?;
        self.conv_t(ca, cb, TYF)
    }

    pub fn conv_lam(&mut self, a: u32, b: u32, fl: u8) -> R<bool> {
        let (xa, xb) = (self.vals[a as usize], self.vals[b as usize]);
        let (na, nb) = (self.nd[xa.a as usize], self.nd[xb.a as usize]);
        let da = self.eval(na.a, xa.b)?;
        let db = self.eval(nb.a, xb.b)?;
        if !self.conv_t(da, db, TYF)? {
            return Ok(false);
        }
        cnt!(self, binders);
        let x = self.fresh(xa.vd.max(xb.vd), db);
        let fa = self.open(na.b, xa.b, x)?;
        let fb = self.open(nb.b, xb.b, x)?;
        let mut bf = fl & (ST | UP);
        if self.sw_lamty != 0 && (fl & ST == 0 || self.sw_lamty == 2) {
            cnt!(self, lam_infer);
            let ta = self.infer_at(na.b, fa, IO_BODY)?;
            let tb = self.infer_at(nb.b, fb, IO_BODY)?;
            if !self.conv_ty(ta, tb)? {
                return Ok(false);
            }
            bf = ST | UP;
        } else if fl & ST != 0 {
            cnt!(self, lam_typed);
        }
        let ba = self.eval(na.b, fa)?;
        let bb = self.eval(nb.b, fb)?;
        self.conv_t(ba, bb, bf)
    }

    /// `lam` is a lambda, `o` a weak-head normal non-lambda.
    pub fn try_eta(&mut self, lam: u32, o: u32, fl: u8) -> R<bool> {
        let xl = self.vals[lam as usize];
        let nl = self.nd[xl.a as usize];
        let ot = self.tag(o);
        if !(ot == V_APP || ot == V_CONST || ot == V_VAR || ot == V_PROJ) {
            return Ok(false);
        }
        cnt!(self, conv_eta);
        let d = self.eval(nl.a, xl.b)?;
        let x = self.fresh(xl.vd.max(self.vd(o)), d);
        let f2 = self.open(nl.b, xl.b, x)?;
        let mut bf = fl & (ST | UP);
        if fl & ST == 0 || self.sw_lamty == 2 {
            let to = self.infer_val(o)?;
            let w = self.whnf(to)?;
            if !self.is_pi_like(w) {
                return Ok(false);
            }
            if self.sw_lamty != 0 {
                cnt!(self, eta_infer);
                let dw = self.pi_dom(w)?;
                if !self.conv_ty(d, dw)? {
                    return Ok(false);
                }
                let tb = self.infer_at(nl.b, f2, IO_BODY)?;
                let tc = self.pi_cod(w, x)?;
                if !self.conv_ty(tb, tc)? {
                    return Ok(false);
                }
                bf = ST | UP;
            }
        } else {
            cnt!(self, eta_typed);
        }
        let body = self.eval(nl.b, f2)?;
        let ox = self.mk_app(o, &[x]);
        self.conv_t(body, ox, bf)
    }

    /// Structure eta (`structEtaCert`): `a` is a constructor application of an eta family.
    pub fn try_seta(&mut self, a: u32, b: u32) -> R<bool> {
        let xa = self.vals[a as usize];
        let h = self.vals[self.head_of(a) as usize];
        if h.tag != V_CONST || self.kind(h.a)? != K_CTOR {
            return Ok(false);
        }
        let (cnp, cnf, ind) = {
            let ci = &self.cinfo[h.a as usize];
            (ci.cnp, ci.cnf, ci.induct)
        };
        if self.kind(ind)? != K_IND || !self.cinfo[ind as usize].eta {
            return Ok(false);
        }
        let na = self.nargs(a);
        if na == cnp + cnf {
            let tb = self.infer_val(b)?;
            let wtb = self.whnf(tb)?;
            return self.seta_with(a, b, wtb);
        }
        if na > cnp + cnf || self.tag(b) == V_LAM {
            return Ok(false);
        }
        let mut ta = self.infer_val(a)?;
        let tb = self.infer_val(b)?;
        if !self.conv_ty(tb, ta)? {
            return Ok(false);
        }
        let (mut a, mut b) = (a, b);
        for _ in 0..(cnp + cnf - na) {
            if self.tag(ta) != V_PI {
                return Ok(false);
            }
            let d = self.pi_dom(ta)?;
            let x = self.fresh(self.vd(a).max(self.vd(b)).max(self.vd(ta)), d);
            a = self.mk_app(a, &[x]);
            b = self.apply(b, x)?;
            ta = self.pi_cod(ta, x)?;
        }
        let tb = self.infer_val(b)?;
        let wtb = self.whnf(tb)?;
        let r = self.seta_with(a, b, wtb)?;
        if r && !self.sw_cp {
            self.pv[PV_X_PSETA] += 1;
        }
        Ok(r)
    }
    pub fn seta_with(&mut self, a: u32, b: u32, wtb: u32) -> R<bool> {
        let h = self.vals[self.head_of(a) as usize];
        let th = self.vals[self.head_of(wtb) as usize];
        if th.tag != V_CONST || self.kind(th.a)? != K_IND || !self.tbl(th.a)? {
            return Ok(false);
        }
        let t = th.a;
        let (tc, np, nf) = {
            let tb = self.cinfo[t as usize].tbl.as_ref().unwrap();
            (tb.ctor, tb.np, tb.nf)
        };
        let (teta, tnlps, tlps) = {
            let ci = &self.cinfo[t as usize];
            (ci.eta, ci.nlps, ci.lps)
        };
        if !teta || tc != h.a || self.nargs(wtb) != np || self.ll_len(th.b) != tnlps || self.cinfo[h.a as usize].lps != tlps {
            return Ok(false);
        }
        if !self.lvs_eq(h.b, th.b) {
            return Ok(false);
        }
        let sargs = self.args_of(a);
        let targs = self.args_of(wtb);
        if sargs.len() != (np + nf) as usize {
            return Ok(false);
        }
        for k in 0..np as usize {
            if !self.conv_t(sargs[k], targs[k], ST)? {
                return Ok(false);
            }
        }
        for j in 0..nf {
            let pj = self.intern(V_PROJ, t, b, j);
            if !self.conv_t(sargs[(np + j) as usize], pj, ST)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `is_unit_like`: a Pi into a unit-like type, or an eta family all of whose fields are
    /// propositions or unit-like.
    pub fn unit_like(&mut self, t: u32, fuel: u32) -> R<bool> {
        if fuel == 0 {
            return Ok(false);
        }
        let w = self.whnf(t)?;
        if self.is_pi_like(w) {
            let d = self.pi_dom(w)?;
            let x = self.fresh(self.vd(w), d);
            let c = self.pi_cod(w, x)?;
            return self.unit_like(c, fuel - 1);
        }
        let th = self.vals[self.head_of(w) as usize];
        if th.tag != V_CONST || self.kind(th.a)? != K_IND {
            return Ok(false);
        }
        let s = th.a;
        if !self.cinfo[s as usize].eta || self.ll_len(th.b) != self.cinfo[s as usize].nlps || !self.tbl(s)? {
            return Ok(false);
        }
        let (tc, np, nf) = {
            let tb = self.cinfo[s as usize].tbl.as_ref().unwrap();
            (tb.ctor, tb.np, tb.nf)
        };
        if self.nargs(w) != np || self.kind(tc)? != K_CTOR {
            return Ok(false);
        }
        let (clps, cty) = {
            let ci = &self.cinfo[tc as usize];
            (ci.lps, ci.ty)
        };
        let inst = self.inst_mk(clps, th.b);
        let fr = self.fr_root(inst);
        let mut tele = self.eval(cty, fr)?;
        let targs = self.args_of(w);
        for &p in targs.iter() {
            if self.tag(tele) != V_PI {
                return Ok(false);
            }
            tele = self.pi_cod(tele, p)?;
        }
        for _ in 0..nf {
            if self.tag(tele) != V_PI {
                return Ok(false);
            }
            let d = self.pi_dom(tele)?;
            let pt = if self.sw_cp && self.sw_xr & super::cp::XR_OLDETA == 0 { self.is_prop_type_full(d)? } else { self.is_prop_type(d)? };
            if !(pt || self.unit_like(d, fuel - 1)?) {
                return Ok(false);
            }
            let x = self.fresh(self.vd(tele), d);
            tele = self.pi_cod(tele, x)?;
        }
        Ok(true)
    }

    /// `unitRule` (S8 as proved): with a type, `unit_like` of it; without, the full type of
    /// `a`, `unit_like`, and `b` CHECKED against it.
    pub fn unit_rule(&mut self, a: u32, b: u32, ty: u32) -> R<bool> {
        if ty != 0 {
            return self.unit_like(ty, 64);
        }
        if self.sw_xr & super::cp::XR_UPRE != 0 {
            // 18.4: the cheap pre-test (no claim): `a` neutral by tag, its cheap type not unit-like -> false
            let x = self.vals[a as usize];
            let neut = match x.tag {
                V_LAM | V_THUNK | V_LAMTY => false,
                V_APP => {
                    let ht = self.tag(x.head);
                    ht != V_LAM && ht != V_THUNK
                }
                _ => true,
            };
            if neut {
                let saved = self.cheap;
                self.cheap = true;
                let t = self.infer_val_io(a);
                self.cheap = saved;
                let t = t?;
                if self.tag(t) == V_LAMTY || !self.unit_like(t, 64)? {
                    return Ok(false);
                }
            }
        }
        let ta = self.infer_val_full(a)?;
        if self.tag(ta) == V_LAMTY || !self.unit_like(ta, 64)? {
            return Ok(false);
        }
        let tb = self.infer_val_full(b)?;
        self.check_ty(self.vd(b), tb, ta)
    }
    pub fn try_unit(&mut self, a: u32, b: u32) -> R<bool> {
        let ta = self.infer_val(a)?;
        let wta = self.whnf(ta)?;
        if self.is_pi_like(wta) && self.tag(a) == V_LAM {
            return Ok(false);
        }
        if !self.unit_like(wta, 64)? {
            return Ok(false);
        }
        let tb = self.infer_val(b)?;
        let wtb = self.whnf(tb)?;
        if self.is_pi_like(wtb) && self.tag(b) == V_LAM {
            return Ok(false);
        }
        self.conv_ty(wta, wtb)
    }

    /// Recursor eta (`recEtaCert`): `b` is a partially applied recursor (K, or major over an eta family).
    pub fn try_receta(&mut self, a: u32, b: u32, fl: u8) -> R<bool> {
        if self.tag(a) == V_LAM {
            return Ok(false);
        }
        let h = self.vals[self.head_of(b) as usize];
        if h.tag != V_CONST || self.kind(h.a)? != K_REC {
            return Ok(false);
        }
        let (mi, isk, nrules) = {
            let ci = &self.cinfo[h.a as usize];
            (ci.mi, ci.isk, ci.rules.len())
        };
        let nb = self.nargs(b);
        if nb > mi {
            return Ok(false);
        }
        if !isk {
            if nrules != 1 {
                return Ok(false);
            }
            let c = self.cinfo[h.a as usize].rules[0].ctor;
            if self.kind(c)? != K_CTOR {
                return Ok(false);
            }
            let t = self.cinfo[c as usize].induct;
            if self.kind(t)? != K_IND || !self.cinfo[t as usize].eta {
                return Ok(false);
            }
        }
        let k = mi + 1 - nb;
        let mut f = b;
        let mut tf = self.infer_val(b)?;
        let mut g = a;
        let mut tg = if fl & ST == 0 { self.infer_val(a)? } else { 0 };
        for _ in 0..k {
            let w = self.whnf(tf)?;
            if !self.is_pi_like(w) {
                return Ok(false);
            }
            let d = self.pi_dom(w)?;
            let x = self.fresh(self.vd(a).max(self.vd(f)).max(self.vd(w)), d);
            f = self.mk_app(f, &[x]);
            tf = self.pi_cod(w, x)?;
            if fl & ST == 0 {
                let wg = self.whnf(tg)?;
                if !self.is_pi_like(wg) {
                    return Ok(false);
                }
                let dg = self.pi_dom(wg)?;
                if !self.conv_ty(dg, d)? {
                    return Ok(false);
                }
                tg = self.pi_cod(wg, x)?;
            }
            g = self.apply(g, x)?;
        }
        let e = match self.iota(f)? {
            Some(e) => e,
            None => return Ok(false),
        };
        if self.sw_iota {
            let te = self.infer_val_full(e)?;
            if !self.conv_ty(te, tf)? {
                return Ok(false);
            }
        }
        if fl & ST == 0 && !self.conv_ty(tg, tf)? {
            return Ok(false);
        }
        if self.sw_cp {
            return self.cv(g, e, tf);
        }
        self.conv_t(g, e, ST | (fl & UP))
    }
}
