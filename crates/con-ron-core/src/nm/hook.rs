//! nm entry points called from con-ron's declaration checks.
use super::tc::TYF;
use super::*;
use crate::arena::decl_check::{M_THM_NOT_PROP, M_TYPE_MISMATCH_DEFN, M_TYPE_MISMATCH_THM};
use crate::arena::pins::*;

pub static mut DECL_KIND: u8 = 0; // set by the declaration arms: 1 = definition, 2 = theorem
pub static mut NM_NS: u64 = 0;

pub fn set_kind(k: u8) {
    unsafe { DECL_KIND = k }
}

impl Nm {
    fn load_pins(&mut self) -> R<()> {
        if self.pins_ok {
            return Ok(());
        }
        let st = self.st();
        macro_rules! pin {
            ($f:ident) => {{
                let w = $f(st)?.word;
                self.cid_of(w)
            }};
        }
        let p = super::Pins {
            nat: pin!(pin_nat),
            nat_zero: pin!(pin_nat_zero),
            nat_succ: pin!(pin_nat_succ),
            ops: [
                pin!(pin_nat_add),
                pin!(pin_nat_sub),
                pin!(pin_nat_mul),
                pin!(pin_nat_pow),
                pin!(pin_nat_beq),
                pin!(pin_nat_ble),
                pin!(pin_nat_div),
                pin!(pin_nat_mod),
                pin!(pin_nat_gcd),
                pin!(pin_nat_land),
                pin!(pin_nat_lor),
                pin!(pin_nat_xor),
                pin!(pin_nat_shift_left),
                pin!(pin_nat_shift_right),
            ],
            bool_true: pin!(pin_bool_true),
            bool_false: pin!(pin_bool_false),
            string: pin!(pin_string),
            string_of_byte_array: pin!(pin_string_of_byte_array),
            string_of_list: pin!(pin_string_of_list),
            byte_array: pin!(pin_byte_array),
            byte_array_mk: pin!(pin_byte_array_mk),
            array: pin!(pin_array),
            array_mk: pin!(pin_array_mk),
            uint8: pin!(pin_uint8),
            uint8_of_nat: pin!(pin_uint8_of_nat),
            list: pin!(pin_list),
            list_nil: pin!(pin_list_nil),
            list_cons: pin!(pin_list_cons),
            char_: pin!(pin_char),
            char_of_nat: pin!(pin_char_of_nat),
            byte_array_size: pin!(pin_byte_array_size),
            byte_array_get: pin!(pin_byte_array_get_as_nat),
            eager_reduce: pin!(pin_eager_reduce),
            sorry_ax: pin!(pin_sorry_ax),
        };
        self.p = p;
        self.pins_ok = true;
        Ok(())
    }

    pub fn enter(&mut self, pers: &PersTier, st: &mut AState, fe: &IFEnv) -> R<()> {
        self.pers = pers as *const PersTier;
        self.st = st as *mut AState;
        self.fe = fe as *const IFEnv;
        self.eager = false;
        self.load_pins()
    }

    pub fn boundary(&mut self) {
        self.c.decls += 1;
        self.note_peaks();
        if !self.sw_retain || self.vals.len() > self.flush_limit || self.fw.len() > 8 * self.flush_limit {
            self.flush();
        }
    }

    fn do_type(&mut self, cv: &IConstantVal) -> R<u32> {
        let ty = self.cv_node(&cv.ty)?;
        let fr = self.fr_root(0);
        let t = self.infer(ty, fr, true)?;
        self.ensure_sort(t)
    }

    fn do_value(&mut self, cv: &IConstantVal, value: &EIdx, thm: bool) -> R<()> {
        let ty = self.cv_node(&cv.ty)?;
        let val = self.cv_node(value)?;
        let fr = self.fr_root(0);
        let dt = self.eval(ty, fr)?;
        let ok = self.check_top(val, fr, dt)?;
        if self.poison {
            return Err(internal("nm: a packed field overflowed"));
        }
        if ok {
            Ok(())
        } else if thm {
            Err(CheckError::Invalid(code_points(&M_TYPE_MISMATCH_THM)))
        } else {
            Err(CheckError::Invalid(code_points(&M_TYPE_MISMATCH_DEFN)))
        }
    }
}

fn handled(st: &mut AState, cv: &IConstantVal) -> bool {
    let k = unsafe { DECL_KIND };
    if k == 0 || !nm().on {
        return false;
    }
    !matches!(crate::arena::core::nat_op_name(st, &cv.name), Ok(true) | Err(_))
}

/// vals, frames, beta, delta, conv calls, node inferences, top-level argument conversions
pub fn xsnap() -> [u64; 3] {
    let c = &nm().c;
    unsafe { [NM_I, c.i_natbig, c.n_natbig] }
}
pub fn ev_snap() -> [u64; 7] {
    let c = &nm().c;
    [c.vals_new, c.fr_new, c.beta, c.delta, c.conv_calls, c.ty_miss, c.n_conv_top]
}

pub static mut WATCH: bool = false;
pub fn watch_on() -> bool {
    static W: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *W.get_or_init(|| std::env::var_os("NM_WATCH").is_some())
}
pub fn watch_begin(name: &str) {
    if std::env::var("NM_WATCH").map(|w| w == name).unwrap_or(false) {
        unsafe { WATCH = true };
        nm().whist.clear();
        nm().sw_trace = std::env::var("NM_WTRACE").ok().and_then(|v| v.parse::<u32>().ok()).unwrap_or(0);
    }
}
pub fn watch_end() {
    unsafe {
        if !WATCH {
            return;
        }
        WATCH = false;
    }
    let m = nm();
    m.sw_trace = 0;
    let mut h: Vec<((u8, u32), u64)> = m.whist.iter().map(|(k, v)| (*k, *v)).collect();
    h.sort_by(|a, b| b.1.cmp(&a.1));
    for (k, n) in h.iter().take(40) {
        eprintln!("NW {} {} {}", if k.0 == 0 { "unfold" } else { "iota" }, n, m.cname(k.1));
    }
}

/// MEASUREMENT ONLY (`NM_SKIPOLD=1`): skip the old code's whole-term walks
/// (level parameters declared, constants resolve) for records the module handles.
pub fn skip_old(st: &mut AState, cv: &IConstantVal) -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("NM_SKIPOLD").map(|v| v == "1").unwrap_or(false)) && handled(st, cv)
}

/// The declared type is a type (replaces infer + ensure-sort in `check_constant_val`).
pub fn check_type(pers: &PersTier, st: &mut AState, fe: &IFEnv, cv: &IConstantVal) -> Option<R<()>> {
    if !handled(st, cv) {
        return None;
    }
    let t0 = std::time::Instant::now();
    let i0 = instr_now();
    let m = nm();
    m.boundary();
    let r = match m.enter(pers, st, fe) {
        Err(e) => Err(e),
        Ok(()) => m.do_type(cv).map(|_| ()),
    };
    unsafe {
        NM_NS += t0.elapsed().as_nanos() as u64;
        NM_I += instr_now() - i0;
    }
    Some(r)
}

/// The value against the declared type; for a theorem, first that the statement is a proposition.
pub fn check_value(pers: &PersTier, st: &mut AState, fe: &IFEnv, cv: &IConstantVal, value: &EIdx, thm: bool) -> Option<R<()>> {
    if !handled(st, cv) {
        return None;
    }
    let t0 = std::time::Instant::now();
    let i0 = instr_now();
    let m = nm();
    let r = match m.enter(pers, st, fe) {
        Err(e) => Err(e),
        Ok(()) => m.do_value(cv, value, thm),
    };
    unsafe {
        NM_NS += t0.elapsed().as_nanos() as u64;
        NM_I += instr_now() - i0;
    }
    Some(r)
}

pub fn thm_is_prop(pers: &PersTier, st: &mut AState, fe: &IFEnv, cv: &IConstantVal) -> Option<R<()>> {
    if !handled(st, cv) {
        return None;
    }
    let m = nm();
    let r = match m.enter(pers, st, fe) {
        Err(e) => Err(e),
        Ok(()) => match m.do_type(cv) {
            Err(e) => Err(e),
            Ok(u) => {
                if m.lv_eq(u, 0) {
                    Ok(())
                } else {
                    Err(CheckError::Invalid(code_points(&M_THM_NOT_PROP)))
                }
            }
        },
    };
    Some(r)
}

pub fn report() {
    kind_report();
    let m = nm();
    if m.sw_check {
        m.check_region();
        eprintln!("NMCHK lamty: frame={} far={} spine_head={} spine_arg={} var_type={} proj_subject={} union_find={} | raw_spines={}", m.chk[0], m.chk[1], m.chk[2], m.chk[3], m.chk[4], m.chk[5], m.chk[6], m.chk[7]);
    }
    if !m.sw_stats {
        return;
    }
    m.note_peaks();
    let c = &m.c;
    let e = |s: &str, v: u64| eprintln!("NM {:<18} {}", s, v);
    eprintln!(
        "NM switches on={} lamty={} iota={} kty={} pi1={} pifast={} uf={} retain={} trim={} neg={} flush={}",
        m.on, m.sw_lamty, m.sw_iota, m.sw_kty, m.sw_pi1, m.sw_pifast, m.sw_uf, m.sw_retain, m.sw_trim, m.sw_neg, m.flush_limit
    );
    eprintln!("NM proved={} cp={} xr={} iograde={} pclass={} uf={} blet={} subst={} ltx={}", m.sw_proved, m.sw_cp, m.sw_xr, m.sw_io, m.sw_pclass, m.sw_uf, m.sw_blet, m.sw_subst, m.sw_ltx);
    for (i, nm) in ["guard_prop_eval", "guard_prop_use", "proj_typed", "lamty_both", "lamty_conv", "chk_lam", "chk_lam_deep", "lamty_applied", "lamty_infer", "proof_lamty", "rescue_lamty", "blet", "is_proof_full", "guard_eval", "conv_u", "ext_rule", "spine_walks", "spine_steps", "x_unit_eta", "x_rec_eta", "x_partial_seta", "x_nat_probe", "x_abbrev_spine", "x_same_closure", "x_uf_hit", "x_ty_flag", "x_io_val", "x_io_node", "x_eager", "x_st_pos", "proof_filter_true", "io_err_lam", "io_err_head"].iter().enumerate() {
        eprintln!("NMPV {:<18} {}", nm, m.pv[i]);
    }
    for i in 34..64 {
        if m.pv[i] != 0 {
            eprintln!("NMPV pv{} {}", i, m.pv[i]);
        }
    }
    e("ns_in_nm", unsafe { NM_NS });
    e("decls", c.decls);
    e("flushes", c.flushes);
    e("nodes", m.nd.len() as u64);
    e("node_bytes", (m.nd.len() * 24) as u64);
    e("levels", m.lv.len() as u64);
    e("level_insts", m.insts.len() as u64);
    e("consts", m.cinfo.len() as u64);
    e("vals_new", c.vals_new);
    e("vals_found", c.vals_found);
    e("frames_new", c.fr_new);
    e("frames_found", c.fr_found);
    e("fr_calls", c.fr_calls);
    e("fr_same", c.fr_same);
    e("peak_vals", c.peak_vals);
    e("peak_val_bytes", c.peak_vals * 40);
    e("peak_frame_words", c.peak_fw);
    e("peak_frame_bytes", c.peak_fw * 4);
    e("peak_ty_entries", c.peak_ty);
    e("thunks", c.eval_calls);
    e("force", c.force);
    e("ty_hit", c.ty_hit);
    e("ty_miss", c.ty_miss);
    e("tyv_hit", c.tyv_hit);
    e("tyv_miss", c.tyv_miss);
    e("beta", c.beta);
    e("beta_skip", c.beta_skip);
    e("zeta", c.zeta);
    e("delta", c.delta);
    e("iota", c.iota);
    e("iota_k", c.iota_k);
    e("iota_eta", c.iota_eta);
    e("iota_cert", c.iota_cert);
    e("proj", c.proj);
    e("natop", c.natop);
    e("whnf_calls", c.whnf_calls);
    e("whnf_hit", c.whnf_hit);
    e("wcc_calls", c.wcc_calls);
    e("wcc_hit", c.wcc_hit);
    e("conv_calls", c.conv_calls);
    e("conv_uf", c.conv_uf);
    e("conv_pos", c.conv_pos);
    e("conv_neg", c.conv_neg);
    e("conv_quick", c.conv_quick);
    e("conv_true", c.conv_true);
    e("conv_false", c.conv_false);
    eprintln!("NM depth max [eval/apply, infer(node)+check_lam, infer_val, whnf_core+iota, whnf, cv, is_proof, all]: {:?} native stack bytes {}", m.dpm, m.sp_max);
    #[allow(static_mut_refs)]
    unsafe {
        let p = super::PCS;
        e("pc_lookup", p[0]);
        e("pc_above", p[1]);
        e("pc_below", p[2]);
        eprintln!("NM pc_hist index 0..14,15+ {:?}", &p[4..20]);
        eprintln!("NM pc_hist frame size 0..14,15+ {:?}", &p[20..36]);
    }
    e("pc_copy", c.pc_copy);
    e("pc_copy_all", c.pc_copy_all);
    e("pc_skip", c.pc_skip);
    e("conv_lazy_steps", c.conv_lazy_steps);
    e("conv_spine", c.conv_spine);
    e("conv_spine_ok", c.conv_spine_ok);
    e("conv_stuck", c.conv_stuck);
    e("conv_eta", c.conv_eta);
    e("conv_seta", c.conv_seta);
    e("conv_unit", c.conv_unit);
    e("lam_typed", c.lam_typed);
    e("lam_infer", c.lam_infer);
    e("eta_typed", c.eta_typed);
    e("eta_infer", c.eta_infer);
    e("binders", c.binders);
    e("unions", c.unions);
    e("fr_words", c.fr_words);
    e("fr_probe", c.fr_probe);
    e("v_probe", c.v_probe);
    e("i_conv_top", c.i_conv);
    e("n_conv_top", c.n_conv_top);
    e("i_isproof", c.i_isproof);
    e("i_natbig", c.i_natbig);
    e("n_natbig", c.n_natbig);
    for k in 0..16 {
        if c.n_natopk[k] != 0 {
            eprintln!("NM natop{:<2} n={} instr={} maxlimbs={}", k, c.n_natopk[k], c.i_natopk[k], c.l_natopk[k]);
        }
    }
    e("syn_try", c.syn_try);
    e("syn_ok", c.syn_ok);
    e("syn_giveup", c.syn_giveup);
    for k in 0..32 {
        if c.hist_n[k] != 0 {
            eprintln!("NMH 2^{} n={} instr={}", k, c.hist_n[k], c.hist_i[k]);
        }
    }
    e("delta_hit", c.delta_hit);
    e("frc_hit", c.frc_hit);
    let tn = ["-", "sort", "nat", "big", "str", "bytes", "const", "var", "lam", "pi", "lamty", "app", "proj", "thunk", "-", "-"];
    for k in 1..14 {
        eprintln!("NM new_{:<14} {}", tn[k], c.new_tag[k]);
        eprintln!("NM found_{:<12} {}", tn[k], c.found_tag[k]);
    }
    e("ev_hit", c.ev_hit);
    e("ev_miss", c.ev_miss);
    e("substs", c.substs);
    e("subst_nodes", c.subst_nodes);
    e("same_try", c.same_try);
    e("same_ok", c.same_ok);
    e("same_pp", c.same_pp);
    e("same_nn", c.same_nn);
    e("same_ty", c.same_ty);
    e("soft", c.soft);
    e("far_cells", (m.fc.len() / 5) as u64);
    e("pos_up_closed", c.pos_up_closed);
    e("pos_up_open", c.pos_up_open);
    e("pos_noup", c.pos_noup);
    e("is_proof_slow", c.is_proof_slow);
    e("lv_eq_slow", c.lv_eq_slow);
}

impl Nm {
    pub fn cname(&self, c: u32) -> String {
        let n = NIdx::of_word(self.cinfo[c as usize].name);
        match crate::arena::monad::read_name(self.pers(), self.st(), &n) {
            Ok(nm) => crate::kernel::name::render(&nm).iter().filter_map(|&c| char::from_u32(c)).collect(),
            Err(_) => format!("?{}", c),
        }
    }
    pub fn show_node(&self, n: u32, d: u32) -> String {
        let nd = self.nd[n as usize];
        if d == 0 {
            return "..".into();
        }
        match nd.tag {
            N_BVAR => format!("#{}", nd.a),
            N_SORT => format!("Sort{}", nd.a),
            N_CONST => self.cname(nd.a),
            N_APP => format!("({} {})", self.show_node(nd.a, d), self.show_node(nd.b, d - 1)),
            N_LAM => format!("(fun {} => {})", self.show_node(nd.a, d - 1), self.show_node(nd.b, d - 1)),
            N_PI => format!("(Pi {}, {})", self.show_node(nd.a, d - 1), self.show_node(nd.b, d - 1)),
            N_LET => format!("(let {}; {})", self.show_node(nd.b, d - 1), self.show_node(nd.c, d - 1)),
            N_NAT => format!("{}", nd.a),
            N_PROJ => format!("{}.{}", self.show_node(nd.b, d - 1), nd.c),
            _ => "lit".into(),
        }
    }
    pub fn show_fr(&self, f: u32, d: u32) -> String {
        let n = self.fw[f as usize + 5] as usize;
        let mut s = format!("[m{:x}", self.fr_mask(f));
        for k in 0..n {
            s += &format!(" {}", self.show(self.fw[f as usize + FH + k], d));
        }
        s + "]"
    }
    pub fn show(&self, v: u32, d: u32) -> String {
        let x = self.vals[v as usize];
        if d == 0 {
            return format!("@{}", v);
        }
        match x.tag {
            V_SORT => format!("Sort{}", x.a),
            V_NAT => format!("{}", x.a),
            V_BIG => format!("big{}", x.a),
            V_STR => "str".into(),
            V_BYTES => "bytes".into(),
            V_CONST => self.cname(x.a),
            V_VAR => format!("x{}:@{}", x.a, x.b),
            V_LAM => format!("LAM@{}<{}>{}", v, self.show_node(x.a, d), self.show_fr(x.b, d - 1)),
            V_PI => format!("PI@{}<{}>{}", v, self.show_node(x.a, d), self.show_fr(x.b, d - 1)),
            V_LAMTY => format!("LAMTY@{}<{}>{}", v, self.show_node(x.a, d), self.show_fr(x.b, d - 1)),
            V_THUNK => format!("TH@{}<{}>{}", v, self.show_node(x.a, d), self.show_fr(x.b, d - 1)),
            V_APP => {
                let mut o = format!("({}", self.show(x.head, d));
                for &a in self.app_args(v) {
                    o.push(' ');
                    o.push_str(&self.show(a, d - 1));
                }
                o.push(')');
                o
            }
            V_PROJ => format!("{}.{}", self.show(x.b, d - 1), x.head),
            _ => "?".into(),
        }
    }
}

// ---------------------------------------------------------------- per-kind instruction accounting
pub static mut KIND_ON: u8 = 0; // 0 unknown, 1 off, 2 on
pub static mut KIND_FD: i64 = -1;
pub static mut KIND_I: [u64; 8] = [0; 8];
pub static mut KIND_N: [u64; 8] = [0; 8];
pub static mut NM_I: u64 = 0;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
unsafe fn sys3(n: i64, a: i64, b: i64, c: i64, d: i64, e: i64) -> i64 {
    let r: i64;
    std::arch::asm!("syscall", inlateout("rax") n => r, in("rdi") a, in("rsi") b, in("rdx") c, in("r10") d, in("r8") e,
        lateout("rcx") _, lateout("r11") _, options(nostack));
    r
}
pub fn instr_now() -> u64 {
    unsafe {
        if KIND_ON == 0 {
            KIND_ON = if std::env::var("NM_KINDSTAT").map(|v| v != "0").unwrap_or(false) { 2 } else { 1 };
        }
        if KIND_ON != 2 {
            return 0;
        }
        if KIND_FD < 0 {
            let mut attr = [0u8; 64];
            attr[4] = 64; // size
            attr[8] = 1; // config = instructions (type 0 = hardware)
            attr[40] = (1 << 5) | (1 << 6); // exclude kernel, hv
            KIND_FD = sys3(298, attr.as_ptr() as i64, 0, -1, -1, 0);
            if KIND_FD < 0 {
                KIND_ON = 1;
                return 0;
            }
        }
        let mut v = 0u64;
        sys3(0, KIND_FD, &mut v as *mut u64 as i64, 8, 0, 0);
        v
    }
}
pub fn kind_begin() -> u64 {
    instr_now()
}
pub fn kind_end(k: usize, t0: u64) -> u64 {
    unsafe {
        if KIND_ON == 2 {
            let d = instr_now() - t0;
            KIND_I[k] += d;
            KIND_N[k] += 1;
            return d;
        }
    }
    0
}
pub static mut BIG_T: u64 = 0;
pub fn big_threshold() -> u64 {
    unsafe {
        if BIG_T == 0 {
            BIG_T = std::env::var("NM_BIG").ok().and_then(|v| v.parse::<u64>().ok()).unwrap_or(u64::MAX);
        }
        BIG_T
    }
}
pub fn kind_report() {
    unsafe {
        if KIND_ON != 2 {
            return;
        }
        let names = ["defn", "defn-pinned", "thm", "opaque", "axiom", "inductive", "quot"];
        for k in 0..7 {
            eprintln!("NMK {:<12} n={} instr={}", names[k], KIND_N[k], KIND_I[k]);
        }
        eprintln!("NMK in_nm instr={}", NM_I);
        eprintln!("NMK total_thread instr={}", instr_now());
    }
}
