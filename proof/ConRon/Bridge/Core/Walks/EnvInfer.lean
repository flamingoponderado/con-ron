/-
# `ConRon.Bridge.Core.Walks.EnvInfer` — inference under an environment carries

`inferEnvA_spec`: the twin's `inferEnvA` (con-panqueque `DESIGN-ENVSUBST.md`) answers, at the knot,
a type of the SUBSTITUTED term that con-leche's chained `inferTypeCore` reproduces at some fuel —
the same answer relation (`SimE`) as the knot's own `infer` slot on that term.  The per-call cache
carries its invariant (`CallOK`) through a ghost map from environment ids to the environments
they stand for; the open-depth choice and the spine-head test steer the walk and need nothing.
-/
module

public import ConRon.Arena.Core
public import ConRon.Bridge.Core.Walks.EnvExpr
public import ConRon.Bridge.Core.Knot
import ConRon.Bridge.Core.Memo
import ConRon.Bridge.Core.Walks.InferSpine
import ConRon.Bridge.Core.Walks.Proj
import ConRon.Bridge.Core.Walks.Spine
import ConRon.Bridge.ExprOps.Owed
import ConRon.Bridge.Core.Walks.FvarB
import ConRon.Bridge.Specs
public import ConRon.Bridge.ExprOps.Subst
import ConRon.Bridge.GrindAttr

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true
set_option maxHeartbeats 1000000

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

theorem spineNoBVar_sound {st : EStore} (hwf : StoreWF st) :
    ∀ (n : Nat) (h : EIdx) (x : Expr), spineNoBVar st n h = true →
      denoteE st h = some x → headNotBVar x = true := by
  intro n
  induction n with
  | zero => intro h x hs; simp [spineNoBVar] at hs
  | succ n ih =>
    intro h x hs hx
    obtain ⟨v, hv⟩ := denoteE_view hx
    have he := hx
    rw [denoteE_view_eq hwf hv] at he
    unfold spineNoBVar at hs
    rw [hv] at hs
    cases v with
    | app g a =>
      obtain ⟨ef, ea, rfl, hg, -⟩ := denote_app_inv hwf hv hx
      simp only [headNotBVar]
      exact ih g ef hs hg
    | bvar i => simp at hs
    | fvar k ty =>
      simp [denoteEView] at he
      obtain ⟨_, _, rfl⟩ := he
      rfl
    | sort u =>
      simp [denoteEView] at he
      obtain ⟨_, _, rfl⟩ := he
      rfl
    | const c us =>
      simp [denoteEView, opt2_eq_some_iff] at he
      obtain ⟨_, _, _, _, rfl⟩ := he
      rfl
    | lam ty b =>
      simp [denoteEView, opt2_eq_some_iff] at he
      obtain ⟨_, _, _, _, rfl⟩ := he
      rfl
    | forallE ty b =>
      simp [denoteEView, opt2_eq_some_iff] at he
      obtain ⟨_, _, _, _, rfl⟩ := he
      rfl
    | letE ty w b =>
      cases x <;> simp only [headNotBVar] <;> simp [denoteEView, opt2, Option.bind_eq_some_iff] at he <;>
        (repeat' split at he) <;> simp_all
    | lit l =>
      simp [denoteEView] at he
      subst he
      rfl
    | proj n i e =>
      cases x <;> simp only [headNotBVar] <;> simp [denoteEView, opt2, Option.bind_eq_some_iff] at he <;>
        (repeat' split at he) <;> simp_all

variable {eager : Bool} {env : Env} {fe : IFEnv}

/-- The per-call cache's invariant: every entry `(t, i) ↦ x` is a typing of
`t`'s denotation under the environment `(E i).1`, at its depth `(E i).2`; ids in use are below
`next`. -/
@[expose] def CallOK (eager : Bool) (env : Env) (st : EStore) (c : IEnvCall)
    (E : Nat → List Expr × Nat) : Prop :=
  ∀ t i x, c.cache[(t, i)]? = some x → i < c.next ∧
    ∃ tx, denoteE st t = some tx ∧
      SimE (ConLeche.inferTypeCore .verified eager env) (E i).2 (tx.instantiateList (E i).1) st x

/-- The walk's answer. -/
@[expose] def EnvPost (eager : Bool) (env : Env) (fe : IFEnv) (s₀ : AState) (c : IEnvCall)
    (E : Nat → List Expr × Nat) (d : Nat) (X : Expr) (r : EIdx × IEnvCall) (s' : AState) : Prop :=
  CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧ s'.pins = s₀.pins ∧ c.next ≤ r.2.next ∧
  ∃ E', (∀ i, i < c.next → E' i = E i) ∧ CallOK eager env s'.store r.2 E' ∧
    SimE (ConLeche.inferTypeCore .verified eager env) d X s'.store r.1

theorem CallOK.ext {st st' : EStore} {c : IEnvCall} {E : Nat → List Expr × Nat}
    (h : CallOK eager env st c E) (hx : Ext st st') : CallOK eager env st' c E := by
  intro t i x hc
  obtain ⟨hi, tx, ht, X, hX, hw, F, hF⟩ := h t i x hc
  exact ⟨hi, tx, denote_ext ht hx, X, denote_ext hX hx, hw, F, hF⟩

/-- `E` with slot `k` set to `w`. -/
@[expose] def updE (E : Nat → List Expr × Nat) (k : Nat) (w : List Expr × Nat) :
    Nat → List Expr × Nat :=
  fun i => if i = k then w else E i

theorem updE_ne {E : Nat → List Expr × Nat} {k i : Nat} {w : List Expr × Nat} (h : i ≠ k) :
    updE E k w i = E i := by simp [updE, h]

theorem updE_eq {E : Nat → List Expr × Nat} {k : Nat} {w : List Expr × Nat} : updE E k w k = w := by
  simp [updE]

theorem CallOK.empty (st : EStore) (E : Nat → List Expr × Nat) :
    CallOK eager env st ({} : IEnvCall) E := by
  intro t i x hc
  simp at hc

theorem CallOK.bump {st : EStore} {c : IEnvCall} {E : Nat → List Expr × Nat} (w : List Expr × Nat)
    (h : CallOK eager env st c E) :
    CallOK eager env st { c with next := c.next + 1 } (updE E c.next w) := by
  intro t i x hc
  obtain ⟨hi, rest⟩ := h t i x hc
  refine ⟨by simp only at hi ⊢; omega, ?_⟩
  rw [updE_ne (by omega)]
  exact rest

theorem CallOK.depth {st : EStore} {c : IEnvCall} {E : Nat → List Expr × Nat}
    (m : Std.HashMap EIdx Nat) (h : CallOK eager env st c E) :
    CallOK eager env st { c with depth := m } E := h

theorem get_triple (s₀ : AState) :
    ⦃fun s => s = s₀⦄ (get : AM AState) ⦃fun r s => r = s₀ ∧ s = s₀; ⊤⦄ := by
  vcgen

/-- A state that differs from `s₀` at most in the open-depth memo. -/
@[expose] def OdOnly (s₀ s : AState) : Prop := ∃ m, s = { s₀ with memos := { s₀.memos with odC := m } }

theorem OdOnly.refl (s : AState) : OdOnly s s := ⟨s.memos.odC, rfl⟩

theorem OdOnly.trans {a b c : AState} (h1 : OdOnly a b) (h2 : OdOnly b c) : OdOnly a c := by
  obtain ⟨m1, rfl⟩ := h1
  obtain ⟨m2, rfl⟩ := h2
  exact ⟨m2, rfl⟩

theorem odGet_triple (s₀ : AState) (k : EIdx) :
    ⦃fun s => s = s₀⦄ odGet k ⦃fun r s => s = s₀ ∧ r = s₀.memos.odC[k]?; ⊤⦄ := by
  vcgen [odGet] with finish

theorem odSet_triple (s₀ : AState) (k : EIdx) (r : Nat) :
    ⦃fun s => s = s₀⦄ odSet k r ⦃fun _ s => OdOnly s₀ s; ⊤⦄ := by
  unfold odSet
  vcgen
  subst_vars
  exact ⟨_, rfl⟩

/-- The open-depth walk reads the store and writes only the open-depth memo. -/
theorem ienvOdGo_triple : ∀ (fuel : Nat) (t : EIdx) (s₀ : AState),
    ⦃fun s => s = s₀⦄ ienvOdGo fuel t ⦃fun _ s => OdOnly s₀ s; ⊤⦄
  | 0, t, s₀ => by rw [ienvOdGo_zero]; exact triple_pure_post (OdOnly.refl s₀)
  | fuel + 1, t, s₀ => by
    have ih := ienvOdGo_triple fuel
    have h2 : ∀ x y s₀, ⦃fun s => s = s₀⦄ ienvOdArm2 fuel x y ⦃fun _ s => OdOnly s₀ s; ⊤⦄ := by
      intro x y s₀
      unfold ienvOdArm2
      refine triple_seq (ih x s₀) ?_
      rintro k1 s1 hs1
      split
      · exact triple_pure_post hs1
      · refine triple_seq (ih y s1) ?_
        rintro k2 s2 hs2
        exact triple_pure_post (hs1.trans hs2)
    have h3 : ∀ x y z s₀, ⦃fun s => s = s₀⦄ ienvOdArm3 fuel x y z ⦃fun _ s => OdOnly s₀ s; ⊤⦄ := by
      intro x y z s₀
      unfold ienvOdArm3
      refine triple_seq (ih x s₀) ?_
      rintro k1 s1 hs1
      split
      · exact triple_pure_post hs1
      · refine triple_seq (ih y s1) ?_
        rintro k2 s2 hs2
        dsimp only
        split
        · exact triple_pure_post (hs1.trans hs2)
        · refine triple_seq (ih z s2) ?_
          rintro k3 s3 hs3
          exact triple_pure_post ((hs1.trans hs2).trans hs3)
    have hfin : ∀ (m : AM Nat) (s₁ : AState), (⦃fun s => s = s₁⦄ m ⦃fun _ s => OdOnly s₁ s; ⊤⦄) →
        ⦃fun s => s = s₁⦄ (do
          let k ← m
          let r := min (k + 1) (ienvDepthMax + 1)
          odSet t r
          pure r) ⦃fun _ s => OdOnly s₁ s; ⊤⦄ := by
      intro m s₁ hm
      refine triple_seq hm ?_
      rintro k s2 hs2
      refine triple_seq (odSet_triple s2 t _) ?_
      rintro u s3 hs3
      exact triple_pure_post (hs2.trans hs3)
    rw [ienvOdGo_succ]
    refine triple_seq (instListCutoff_spec s₀ t 0) ?_
    rintro cut s1 ⟨hs1, -⟩
    subst s1
    split
    · exact triple_pure_post (OdOnly.refl s₀)
    · refine triple_seq (odGet_triple s₀ t) ?_
      rintro o s1 ⟨hs1, -⟩
      subst s1
      split
      · exact triple_pure_post (OdOnly.refl s₀)
      · refine triple_seq (view_spec s₀ t) ?_
        rintro v s2 ⟨hs2, -⟩
        subst s2
        dsimp only
        split
        · exact hfin _ s₀ (h2 _ _ s₀)
        · exact hfin _ s₀ (h2 _ _ s₀)
        · exact hfin _ s₀ (h2 _ _ s₀)
        · exact hfin _ s₀ (h3 _ _ _ s₀)
        · exact hfin _ s₀ (ih _ s₀)
        · exact hfin _ s₀ (triple_pure_post (OdOnly.refl s₀))

/-- `inferLamResult` (as `Arms/InferIO.lean`'s `inferLamResult_spec`, which this module cannot
import: `Arms/Infer.lean` imports this one). -/
theorem inferLamResult_specE (s₀ : AState) (ty bt : EIdx) (d : Nat)
    (et vbt : Expr) (hok : CheckOK eager env fe s₀)
    (hdt : denoteE s₀.store ty = some et) (hdb : denoteE s₀.store bt = some vbt) :
    ⦃fun s => s = s₀⦄ inferLamResult ty bt d
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteE s'.store r = some (.forallE et (vbt.abstract1 d)); ⊤⦄ := by
  unfold inferLamResult
  refine triple_seq (ExprOps.abstract1Fast_spec fvarBSpec coreWalkFuel s₀ bt d 0
    hok.state (by rw [hdb]; rfl)) ?_
  rintro ab s1 ⟨hso1, hx1, hc1, hp1, _, hrel⟩
  have hok1 := hok.mono hso1 hx1 hc1 hp1
  have hdab : denoteE s1.store ab = some (vbt.abstract1 d 0) := hrel vbt hdb
  have hdt1 := denote_ext hdt hx1
  refine triple_mono (internForallEE_spec s1 ty ab hok1.state.wf
    (by rw [hdt1]; rfl) (by rw [hdab]; rfl)) ?_
  rintro r s2 ⟨hwf2, hx2, _, _, _, hc2, hp2, _, hd2⟩
  refine ⟨hok1.mono ⟨hwf2⟩ hx2 hc2 hp2, hx1.trans hx2, hp2.trans hp1, ?_⟩
  rw [hd2]
  simp [denoteEView, denote_ext hdt1 hx2, denote_ext hdab hx2]

/-- A `sort`-tagged handle denotes a sort (`BinderLoop.lean`'s `denote_sort_of_tag`, which this
module cannot import: `BinderLoop.lean` imports this one). -/
theorem denote_sort_of_tagE {st : EStore} (hwf : StoreWF st) {w : EIdx}
    {wx : Expr} (hd : denoteE st w = some wx)
    (ht : (w.tag == ETag.sort) = true) : ∃ l, wx = .sort l := by
  obtain ⟨v, hv⟩ := denoteE_view hd
  have htg := EStore.tagOf_of_view hv
  have ht' : w.tag = ETag.sort := by simpa using ht
  cases v
  case sort u =>
    obtain ⟨l, rfl, _⟩ := denote_sort_inv hwf hv hd
    exact ⟨l, rfl⟩
  all_goals
    exfalso
    rw [ht'] at htg
    simp [ENodeView.tagOf, ETag.proj, ETag.app, ETag.bvar, ETag.fvar,
      ETag.sort, ETag.const, ETag.lam, ETag.forallE, ETag.letE,
      ETag.lit] at htg

/-- Opening a binder's body at the next free variable keeps it scoped one level deeper
(`BinderLoop.lean`'s `wscoped_open_cons`). -/
theorem wscoped_open_consE {D : Nat} {ty body : Expr} {ws : List Expr}
    (hty : Expr.WScoped D (ty.instantiateList ws))
    (hbody : Expr.WScoped D (body.instantiateList ws 1)) :
    Expr.WScoped (D + 1)
      (body.instantiateList (Expr.fvar D (ty.instantiateList ws) :: ws)) := by
  rw [ConLeche.Expr.instantiateList_cons]
  exact Expr.WScoped.instantiate1 hty 0 hbody

/-- The recursive call's contract. -/
@[expose] def RecSpec (eager : Bool) (env : Env) (fe : IFEnv)
    (rec : Nat → EIdx → Array EIdx → Nat → IEnvCall → AM (EIdx × IEnvCall)) : Prop :=
  ∀ (s₀ : AState) (d : Nat) (t : EIdx) (vs : Array EIdx) (eid : Nat)
    (c : IEnvCall) (tx : Expr) (ws : List Expr) (E : Nat → List Expr × Nat),
    CheckOK eager env fe s₀ → denoteE s₀.store t = some tx →
    ExprOps.InstLVec s₀.store vs ws → E eid = (ws, d) → eid < c.next →
    CallOK eager env s₀.store c E → Expr.WScoped d (tx.instantiateList ws) →
    ⦃fun s => s = s₀⦄ rec d t vs eid c
    ⦃fun r s' => EnvPost eager env fe s₀ c E d (tx.instantiateList ws) r s'; ⊤⦄

/-- Substitute and infer through the knot: the walk's leaf. -/
theorem envLeaf_spec {fuel : Nat} (hsim : KnotSpec eager env fe fuel)
    (s₀ : AState) (d : Nat) (t : EIdx) (vs : Array EIdx) (c : IEnvCall) (tx : Expr)
    (ws : List Expr) (E : Nat → List Expr × Nat)
    (hok : CheckOK eager env fe s₀) (ht : denoteE s₀.store t = some tx)
    (hvec : ExprOps.InstLVec s₀.store vs ws) (hcall : CallOK eager env s₀.store c E)
    (hw : Expr.WScoped d (tx.instantiateList ws)) :
    ⦃fun s => s = s₀⦄
      (do
        let ct ← instantiateListFast coreWalkFuel t vs 0
        let res ← (coreKnot .verified eager fe id fuel).infer d ct
        pure (res, c) : AM (EIdx × IEnvCall))
    ⦃fun r s' => EnvPost eager env fe s₀ c E d (tx.instantiateList ws) r s'; ⊤⦄ := by
  refine triple_seq (ExprOps.instantiateListFast_spec coreWalkFuel s₀ t vs 0 ws hok.state hvec
    (by rw [ht]; rfl)) ?_
  rintro ct s1 ⟨hst1, hx1, hc1, hp1, -, hrel1⟩
  have hok1 := hok.mono hst1 hx1 hc1 hp1
  refine triple_seq (hsim.infer s1 d ct _ hok1 (hrel1 _ ht) hw) ?_
  rintro res s2 ⟨hok2, hx2, hp2, hsimE⟩
  refine triple_pure_post ⟨hok2, hx1.trans hx2, hp2.trans hp1, Nat.le_refl _, E,
    fun _ _ => rfl, (hcall.ext hx1).ext hx2, hsimE⟩

theorem inferEnvStep_spec {fuel : Nat}
    (hsim : KnotSpec eager env fe fuel)
    (rec : Nat → EIdx → Array EIdx → Nat → IEnvCall → AM (EIdx × IEnvCall))
    (hrec : RecSpec eager env fe rec)
    (s₀ : AState) (d : Nat) (t : EIdx) (vs : Array EIdx) (eid : Nat)
    (c : IEnvCall) (tx : Expr) (ws : List Expr) (E : Nat → List Expr × Nat)
    (hok : CheckOK eager env fe s₀) (ht : denoteE s₀.store t = some tx)
    (hvec : ExprOps.InstLVec s₀.store vs ws) (hE : E eid = (ws, d)) (hlt : eid < c.next)
    (hcall : CallOK eager env s₀.store c E) (hw : Expr.WScoped d (tx.instantiateList ws)) :
    ⦃fun s => s = s₀⦄ inferEnvStep (coreKnot .verified eager fe id fuel) rec d t vs eid c
    ⦃fun r s' => EnvPost eager env fe s₀ c E d (tx.instantiateList ws) r s'; ⊤⦄ := by
  have hwf := hok.state.wf
  unfold inferEnvStep
  refine triple_seq (view_spec s₀ t) ?_
  rintro v s1 ⟨hs1, hv⟩
  subst s1
  split
  · -- let
    rename_i ty v b
    obtain ⟨tyx, vx, bx, rfl, hty, hvx, hbx⟩ := denote_letE_inv hwf hv ht
    have hwl := hw
    simp only [Expr.instantiateList, Expr.WScoped] at hwl
    refine triple_seq (ExprOps.instantiateListFast_spec coreWalkFuel s₀ ty vs 0 ws hok.state hvec
      (by rw [hty]; rfl)) ?_
    rintro ty2 s1 ⟨hst1, hx1, hc1, hp1, -, hrel1⟩
    have hok1 := hok.mono hst1 hx1 hc1 hp1
    have hty2 : denoteE s1.store ty2 = some (tyx.instantiateList ws) := hrel1 _ hty
    refine triple_seq (hsim.infer s1 d ty2 _ hok1 hty2 hwl.1) ?_
    rintro tty s2 ⟨hok2, hx2, hp2, ttyx, httyx, hwttyx, F1, hF1⟩
    refine triple_seq (hsim.whnf s2 d tty ttyx hok2 httyx hwttyx) ?_
    rintro wsrt s3 ⟨hok3, hx3, hp3, wsx, hwsx, -, F2, hF2⟩
    split
    · rename_i hsort
      obtain ⟨l, rfl⟩ := denote_sort_of_tagE hok3.state.wf hwsx hsort
      have hx03 : Ext s₀.store s3.store := hx1.trans (hx2.trans hx3)
      refine triple_seq (hrec s3 d v vs eid c vx ws E hok3 (denote_ext hvx hx03) (hvec.ext hx03)
        hE hlt (hcall.ext hx03) hwl.2.1) ?_
      rintro ⟨tv, c4⟩ s4 ⟨hok4, hx4, hp4, hnext4, E4, hE4, hcall4, tvx, htvx, hwtvx, F3, hF3⟩
      have hty4 := denote_ext hty2 (hx2.trans (hx3.trans hx4))
      refine triple_seq (hsim.defeq s4 d tv ty2 tvx _ hok4 htvx hty4 hwtvx hwl.1) ?_
      rintro ok s5 ⟨hok5, hx5, hp5, F4, hF4⟩
      split
      · exact triple_fail
      · rename_i hb
        have hb' : ok = true := by simpa using hb
        subst hb'
        have hx05 : Ext s₀.store s5.store := hx03.trans (hx4.trans hx5)
        refine triple_seq (ExprOps.instantiateListFast_spec coreWalkFuel s5 v vs 0 ws hok5.state
          (hvec.ext hx05) (by rw [denote_ext hvx hx05]; rfl)) ?_
        rintro v2 s6 ⟨hst6, hx6, hc6, hp6, -, hrel6⟩
        have hok6 := hok5.mono hst6 hx6 hc6 hp6
        have hv2 : denoteE s6.store v2 = some (vx.instantiateList ws) := hrel6 _ (denote_ext hvx hx05)
        have hx06 : Ext s₀.store s6.store := hx05.trans hx6
        have hwb : Expr.WScoped d (bx.instantiateList (vx.instantiateList ws :: ws)) := by
          rw [ConLeche.Expr.instantiateList_cons]
          exact Expr.WScoped.instantiate1_gen hwl.2.1 0 hwl.2.2
        have hE4' : E4 eid = (ws, d) := by rw [hE4 eid hlt, hE]
        refine triple_mono (hrec s6 d b (vs.push v2) c4.next { c4 with next := c4.next + 1 } bx
          _ (updE E4 c4.next (vx.instantiateList ws :: ws, d)) hok6 (denote_ext hbx hx06)
          (InstLVec.push (hvec.ext hx06) hv2) updE_eq (by simp) ((hcall4.ext (hx5.trans hx6)).bump _)
          hwb) ?_
        rintro ⟨r7, c7⟩ s7 ⟨hok7, hx7, hp7, hnext7, E7, hE7, hcall7, X, hX, hwX, F5, hF5⟩
        dsimp only at hnext4 hnext7 hE7
        have hT := infEnv_letE' (mode := .verified) (eager := eager) (F := max F1 (max F2 F4))
          (ConLeche.inferTypeCore_mono (by omega) hF1)
          (ConLeche.whnf_mono (by omega) hF2) hF3
          (ConLeche.isDefEqCore_mono (by omega) hF4) hF5
        obtain ⟨G, hG⟩ := hT
        refine ⟨hok7, hx06.trans hx7, by rw [hp7, hp6, hp5, hp4, hp3, hp2, hp1],
          by dsimp only; omega, E7, ?_, hcall7, X, hX, hwX, G, hG⟩
        intro i hi
        rw [hE7 i (by omega), updE_ne (by omega), hE4 i hi]
    · exact triple_fail
  · -- λ
    rename_i ty body
    obtain ⟨tyx, bodyx, rfl, hty, hbody⟩ := denote_lam_inv hwf hv ht
    have hwl := hw
    simp only [ConLeche.instList_lam, Expr.WScoped] at hwl
    refine triple_seq (ExprOps.instantiateListFast_spec coreWalkFuel s₀ ty vs 0 ws hok.state hvec
      (by rw [hty]; rfl)) ?_
    rintro ty2 s1 ⟨hst1, hx1, hc1, hp1, -, hrel1⟩
    have hok1 := hok.mono hst1 hx1 hc1 hp1
    have hty2 : denoteE s1.store ty2 = some (tyx.instantiateList ws) := hrel1 _ hty
    refine triple_seq (hsim.infer s1 d ty2 _ hok1 hty2 hwl.1) ?_
    rintro tty s2 ⟨hok2, hx2, hp2, ttyx, httyx, hwttyx, F1, hF1⟩
    refine triple_seq (hsim.whnf s2 d tty ttyx hok2 httyx hwttyx) ?_
    rintro w s3 ⟨hok3, hx3, hp3, wx, hwx, -, F2, hF2⟩
    split
    · rename_i hsort
      obtain ⟨u, rfl⟩ := denote_sort_of_tagE hok3.state.wf hwx hsort
      have hx13 := hx2.trans hx3
      have hty3 := denote_ext hty2 hx13
      refine triple_seq (internFVarE_spec s3 d ty2 hok3.state.wf (by rw [hty3]; rfl)) ?_
      rintro fv s4 ⟨hwf4, hx4, -, -, -, hc4, hp4, -, hd4⟩
      have hok4 := hok3.mono ⟨hwf4⟩ hx4 hc4 hp4
      have hfv : denoteE s4.store fv = some (.fvar d (tyx.instantiateList ws)) := by
        rw [hd4]; simp [denoteEView, denote_ext hty3 hx4]
      have hx04 : Ext s₀.store s4.store := (hx1.trans hx13).trans hx4
      have hvec4 : ExprOps.InstLVec s4.store (vs.push fv)
          (Expr.fvar d (tyx.instantiateList ws) :: ws) := InstLVec.push (hvec.ext hx04) hfv
      have hwopen := wscoped_open_consE hwl.1 hwl.2
      refine triple_seq (hrec s4 (d + 1) body (vs.push fv) c.next { c with next := c.next + 1 }
        bodyx _ (updE E c.next (Expr.fvar d (tyx.instantiateList ws) :: ws, d + 1)) hok4
        (denote_ext hbody hx04) hvec4 updE_eq (by simp) ((hcall.ext hx04).bump _) hwopen) ?_
      rintro ⟨bt, c5⟩ s5 ⟨hok5, hx5, hp5, hnext5, E5, hE5, hcall5, btx, hbtx, hwbtx, F3, hF3⟩
      refine triple_seq (inferLamResult_specE s5 ty2 bt d _ btx hok5
        (denote_ext hty2 (hx13.trans (hx4.trans hx5))) hbtx) ?_
      rintro res s6 ⟨hok6, hx6, hp6, hres⟩
      obtain ⟨G, hG⟩ := infEnv_lam (mode := .verified) (eager := eager) (F := max F1 F2)
        (ConLeche.inferTypeCore_mono (Nat.le_max_left _ _) hF1)
        (ConLeche.whnf_mono (Nat.le_max_right _ _) hF2) hF3
      refine triple_pure_post ⟨hok6, hx04.trans (hx5.trans hx6),
        by rw [hp6, hp5, hp4, hp3, hp2, hp1], by simp only at hnext5 ⊢; omega, E5, ?_,
        hcall5.ext hx6, _, hres, by unfold Expr.WScoped; exact ⟨hwl.1, ConLeche.WScoped.abstract1 0 hwbtx⟩, G, hG⟩
      intro i hi
      rw [hE5 i (by simp only; omega), updE_ne (by omega)]
    · exact triple_fail
  · -- application
    rename_i f a
    obtain ⟨fx, ax, rfl, hfx, hax⟩ := denote_app_inv hwf hv ht
    have hwa := hw
    simp only [Expr.instantiateList, Expr.WScoped] at hwa
    refine triple_seq (hrec s₀ d f vs eid c fx ws E hok hfx hvec hE hlt hcall hwa.1) ?_
    rintro ⟨tf, c1⟩ s1 ⟨hok1, hx1, hp1, hnext1, E1, hE1, hcall1, tfx, htfx, hwtfx, F1, hF1⟩
    dsimp only at hnext1 hE1 ⊢
    refine triple_seq (hsim.whnf s1 d tf tfx hok1 htfx hwtfx) ?_
    rintro w s2 ⟨hok2, hx2, hp2, wx, hwx, hwwx, F2, hF2⟩
    split
    · rename_i htw
      refine triple_seq (viewBind_spec s2 w) ?_
      rintro ob s2' ⟨hs2, hob⟩
      subst s2'; subst hob
      split
      · exact triple_failDanglingE
      · rename_i dom body hvb
        have hvw := view_of_viewBind_forallE (by simpa using htw) hvb
        obtain ⟨domx, bodyx, rfl, hdom, hbodyx⟩ := denote_forallE_inv hok2.state.wf hvw hwx
        have hwdb : Expr.WScoped d domx ∧ Expr.WScoped d bodyx := by
          simpa only [Expr.WScoped] using hwwx
        have hx02 : Ext s₀.store s2.store := hx1.trans hx2
        have hE1' : E1 eid = (ws, d) := by rw [hE1 eid hlt, hE]
        refine triple_seq (hrec s2 d a vs eid c1 ax ws E1 hok2 (denote_ext hax hx02)
          (hvec.ext hx02) hE1' (by omega) (hcall1.ext hx2) hwa.2) ?_
        rintro ⟨ta, c3⟩ s3 ⟨hok3, hx3, hp3, hnext3, E3, hE3, hcall3, tax, htax, hwtax, F3, hF3⟩
        dsimp only at hnext3 hE3 ⊢
        have hx03 : Ext s₀.store s3.store := hx02.trans hx3
        -- the argument the mode test reads
        refine triple_seq (Q := fun aChk s => CheckOK eager env fe s ∧ Ext s3.store s.store ∧
            s.pins = s3.pins ∧ ∃ x, denoteE s.store aChk = some x ∧
              argEager eager x = argEager eager (ax.instantiateList ws)) ?_ ?_
        · unfold envArgChk
          refine triple_seq (get_triple s3) ?_
          rintro g s3' ⟨hg, hs3'⟩
          subst s3'
          subst g
          split
          · rename_i hnb
            refine triple_pure_post ⟨hok3, Ext.refl _, rfl, ax, denote_ext hax hx03, ?_⟩
            exact (argEager_instantiateList eager ax ws
              (spineNoBVar_sound hok3.state.wf _ a ax hnb (denote_ext hax hx03))).symm
          · refine triple_mono (ExprOps.instantiateListFast_spec coreWalkFuel s3 a vs 0 ws
              hok3.state (hvec.ext hx03) (by rw [denote_ext hax hx03]; rfl)) ?_
            rintro ac s4 ⟨hst4, hx4, hc4, hp4, -, hrel4⟩
            exact ⟨hok3.mono hst4 hx4 hc4 hp4, hx4, hp4, _, hrel4 _ (denote_ext hax hx03), rfl⟩
        · rintro aChk s4 ⟨hok4, hx4, hp4, xa, hxa, hmode⟩
          have hx34 := hx4
          refine triple_seq (defeqArg_spec hsim s4 d aChk ta dom xa tax domx hok4 hxa
            (denote_ext htax hx4) (denote_ext hdom (hx3.trans hx4)) hwtax hwdb.1) ?_
          rintro ok s5 ⟨hok5, hx5, hp5, F4, hF4⟩
          rw [hmode] at hF4
          have hx05 : Ext s₀.store s5.store := hx03.trans (hx4.trans hx5)
          have hT := infEnv_app' (mode := .verified) (eager := eager) (F := max F2 F4)
            (vs := ws) (f := fx) (a := ax) hF1
            (ConLeche.whnf_mono (Nat.le_max_left _ _) hF2) hF3
          split
          · exact triple_fail
          · rename_i hb
            have hb' : ok = true := by simpa using hb
            subst hb'
            obtain ⟨G, hG⟩ := hT (ConLeche.isDefEqCore_mono (Nat.le_max_right _ _) hF4)
            have hwG : Expr.WScoped d (bodyx.instantiate1 (ax.instantiateList ws)) :=
              Expr.WScoped.instantiate1_gen hwa.2 0 hwdb.2
            have hagree : ∀ i, i < c.next → E3 i = E i := by
              intro i hi; rw [hE3 i (by omega), hE1 i hi]
            refine triple_seq (instListCutoff_spec s5 body 0) ?_
            rintro cut s5' ⟨hs5, hcut⟩
            subst s5'
            split
            · rename_i hct
              obtain ⟨hlt5, hle5⟩ := hcut hct
              have hb5 := denote_ext hbodyx (hx3.trans (hx4.trans hx5))
              have hbb := (ExprOps.derivedBound hok5.state.wf body)
              rw [hb5] at hbb
              have hbound : bodyx.bvarBound ≤ 0 := by rw [ExprOps.DerivedBound.some hbb hlt5]; exact hle5
              rw [ExprOps.instantiate1_of_bvarBound_le bodyx 0 hbound] at hG hwG
              refine triple_pure_post ⟨hok5, hx05, by rw [hp5, hp4, hp3, hp2, hp1],
                by dsimp only; omega, E3, hagree, hcall3.ext (hx4.trans hx5), bodyx, hb5, hwG, G, hG⟩
            · refine triple_seq (ExprOps.instantiateListFast_spec coreWalkFuel s5 a vs 0 ws
                hok5.state (hvec.ext hx05) (by rw [denote_ext hax hx05]; rfl)) ?_
              rintro ac s6 ⟨hst6, hx6, hc6, hp6, -, hrel6⟩
              have hok6 := hok5.mono hst6 hx6 hc6 hp6
              have hac : denoteE s6.store ac = some (ax.instantiateList ws) :=
                hrel6 _ (denote_ext hax hx05)
              have hb6 := denote_ext hbodyx (hx3.trans (hx4.trans (hx5.trans hx6)))
              refine triple_seq (instantiate1Fast_specE coreWalkFuel s6 body ac 0 hok6.state
                (by rw [hac]; rfl) (by rw [hb6]; rfl)) ?_
              rintro res s7 ⟨hst7, hx7, hc7, hp7, -, hrel7⟩
              have hok7 := hok6.mono hst7 hx7 hc7 hp7
              refine triple_pure_post ⟨hok7, hx05.trans (hx6.trans hx7),
                by rw [hp7, hp6, hp5, hp4, hp3, hp2, hp1], by dsimp only; omega, E3, hagree,
                hcall3.ext (hx4.trans (hx5.trans (hx6.trans hx7))), _, hrel7 _ hac _ hb6, hwG, G, hG⟩
    · exact triple_fail
  · exact envLeaf_spec hsim s₀ d t vs c tx ws E hok ht hvec hcall hw

theorem inferEnvA_spec {fuel : Nat}
    (hsim : KnotSpec eager env fe fuel) :
    ∀ (n : Nat) (s₀ : AState) (d : Nat) (t : EIdx) (vs : Array EIdx) (eid : Nat)
      (c : IEnvCall) (tx : Expr) (ws : List Expr) (E : Nat → List Expr × Nat),
      CheckOK eager env fe s₀ → denoteE s₀.store t = some tx →
      ExprOps.InstLVec s₀.store vs ws → E eid = (ws, d) → eid < c.next →
      CallOK eager env s₀.store c E → Expr.WScoped d (tx.instantiateList ws) →
      ⦃fun s => s = s₀⦄
        inferEnvA (coreKnot .verified eager fe id fuel) n d t vs eid c
      ⦃fun r s' => EnvPost eager env fe s₀ c E d (tx.instantiateList ws) r s'; ⊤⦄ := by
  intro n
  induction n with
  | zero => intro s₀ d t vs eid c tx ws E _ _ _ _ _ _ _; exact triple_fail
  | succ n ih =>
    intro s₀ d t vs eid c tx ws E hok ht hvec hE hlt hcall hw
    unfold inferEnvA
    split
    · rename_i h0
      have hs : vs.size = 0 := by simpa using h0
      have hws : ws = [] := List.eq_nil_of_length_eq_zero (by rw [hvec.length]; exact hs)
      subst hws
      rw [ConLeche.Expr.instantiateList_nil] at hw ⊢
      refine triple_seq (hsim.infer s₀ d t tx hok ht hw) ?_
      rintro res s1 ⟨hok1, hx1, hp1, hsimE⟩
      exact triple_pure_post ⟨hok1, hx1, hp1, Nat.le_refl _, E, fun _ _ => rfl, hcall.ext hx1,
        hsimE⟩
    · refine triple_seq (instListCutoff_spec s₀ t 0) ?_
      rintro cut s1 ⟨hs1, hcut⟩
      subst s1
      split
      · rename_i hct
        obtain ⟨h1, h2⟩ := hcut hct
        have hbb := ExprOps.derivedBound hok.state.wf t
        rw [ht] at hbb
        have hbound : tx.bvarBound ≤ 0 := by rw [ExprOps.DerivedBound.some hbb h1]; exact h2
        rw [ExprOps.instantiateList_of_bvarBound_le tx 0 hbound] at hw ⊢
        refine triple_seq (hsim.infer s₀ d t tx hok ht hw) ?_
        rintro res s1 ⟨hok1, hx1, hp1, hsimE⟩
        exact triple_pure_post ⟨hok1, hx1, hp1, Nat.le_refl _, E, fun _ _ => rfl, hcall.ext hx1,
          hsimE⟩
      · refine triple_seq (ienvOdGo_triple coreWalkFuel t s₀) ?_
        rintro od s1 ⟨m, rfl⟩
        have hok1 : CheckOK eager env fe { s₀ with memos := { s₀.memos with odC := m } } :=
          hok.mono ⟨hok.state.wf⟩ (Ext.refl _) rfl rfl
        refine triple_mono (Q := fun r s' => EnvPost eager env fe
          { s₀ with memos := { s₀.memos with odC := m } } c E d (tx.instantiateList ws) r s') ?_
          (fun r s' h => h)
        generalize hs1 : ({ s₀ with memos := { s₀.memos with odC := m } } : AState) = s1 at hok1
        have hst : s1.store = s₀.store := by rw [← hs1]
        rw [← hst] at ht hvec hcall
        clear hok
        split
        · exact envLeaf_spec hsim s1 d t vs _ tx ws E hok1 ht hvec hcall hw
        · split
          · rename_i x hx
            obtain ⟨-, tx', ht', hsimE⟩ := hcall t eid x hx
            rw [ht] at ht'
            cases ht'
            rw [hE] at hsimE
            exact triple_pure_post ⟨hok1, Ext.refl _, rfl, Nat.le_refl _, E, fun _ _ => rfl,
              hcall, hsimE⟩
          · refine triple_seq (inferEnvStep_spec hsim _ ih s1 d t vs eid _ tx ws E hok1 ht hvec
              hE hlt hcall hw) ?_
            rintro ⟨x, c2⟩ s2 ⟨hok2, hx2, hp2, hnext2, E2, hE2, hcall2, hsimE⟩
            refine triple_pure_post ⟨hok2, hx2, hp2, hnext2, E2, hE2, ?_, hsimE⟩
            intro t' i' x' hc'
            rw [Std.HashMap.getElem?_insert] at hc'
            split at hc'
            · rename_i hkey
              cases hc'
              have hk : (t, eid) = (t', i') := by simpa using hkey
              cases hk
              refine ⟨by dsimp only at hnext2 ⊢; omega, tx, denote_ext ht hx2, ?_⟩
              rw [hE2 eid hlt, hE]
              exact hsimE
            · exact hcall2 t' i' x' hc'

end ConRon.Bridge.Core

