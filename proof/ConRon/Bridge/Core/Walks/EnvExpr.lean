module

public import ConLeche.Verify.BinderLoop
public import ConLeche.Verify.Mono

public section

/-!
# Inference under an environment: the `Expr`-level mirror and its soundness

`inferEnv r env d t vs` infers the type of `t.instantiateList vs` without building it: `let`,
`λ` and application nodes are walked with the substitution carried in `vs` (innermost first, as
`instantiateList` takes it); every other node is closed and inferred as before.

`inferEnv_sound`: a successful run at the pure knot is reproduced by the chained inference of the
closed term at some fuel.
-/

namespace ConLeche

variable {mode : CheckMode} {eager : Bool}

/-- The mirror. -/
@[expose] def inferEnv (r : CoreFns CheckM) (env : Env) : Nat → Expr → List Expr → CheckM Expr
  | d, .lam ty body, vs => do
    let tyo := ty.instantiateList vs
    match ← r.whnf d (← r.infer d tyo) with
    | .sort _ => do
      let bt ← inferEnv r env (d + 1) body (.fvar d tyo :: vs)
      pure (Expr.forallE tyo (bt.abstract1 d))
    | _ => throw (.invalid "expected a sort")
  | d, .letE ty v b, vs => do
    let tyo := ty.instantiateList vs
    let _ ← ensureSort r env d (← r.infer d tyo)
    unless ← r.defeq d (← inferEnv r env d v vs) tyo do
      throw (.invalid "let value type mismatch")
    inferEnv r env d b (v.instantiateList vs :: vs)
  | d, .app f a, vs => do
    let tf ← inferEnv r env d f vs
    match ← r.whnf d tf with
    | .forallE ty body => do
      let ta ← inferEnv r env d a vs
      unless ← defeqArg r d (a.instantiateList vs) ta ty do
        throw (.invalid "application type mismatch")
      pure (body.instantiate1 (a.instantiateList vs))
    | _ => throw (.invalid "function expected")
  | d, t, vs => r.infer d (t.instantiateList vs)

/-! ## Shape equations of the fueled body -/

theorem inferTypeCore_app_eq (env : Env) (F d : Nat) (f a : Expr) :
    inferTypeCore mode eager env (F + 1) d (.app f a)
      = (inferTypeCore mode eager env F d f >>= fun tf =>
         whnf mode eager env F d tf >>= fun w =>
         match w with
         | .forallE ty body =>
           inferTypeCore mode eager env F d a >>= fun ta =>
           defeqArg (pureFns mode eager env F) d a ta ty >>= fun ok =>
           if ok then pure (body.instantiate1 a)
           else throw (.invalid "application type mismatch")
         | _ => throw (.invalid "function expected")) := by
  rfl

theorem inferTypeCore_letE_eq (env : Env) (F d : Nat) (ty v b : Expr) :
    inferTypeCore mode eager env (F + 1) d (.letE ty v b)
      = (inferTypeCore mode eager env F d ty >>= fun tty =>
         ensureSort (pureFns mode eager env F) env d tty >>= fun _ =>
         inferTypeCore mode eager env F d v >>= fun tv =>
         isDefEqCore mode eager env F d tv ty >>= fun ok =>
         if ok then inferTypeCore mode eager env F d (b.instantiate1 v)
         else throw (.invalid "let value type mismatch")) := by
  rfl

/-! ## Soundness -/

theorem inferEnv_sound (env : Env) (F : Nat) :
    ∀ (t : Expr) (d : Nat) (vs : List Expr) (T : Expr),
      inferEnv (pureFns mode eager env F) env d t vs = .ok T →
      ∃ G, inferTypeCore mode eager env G d (t.instantiateList vs) = .ok T := by
  intro t
  induction t with
  | lam ty body _ ihb =>
    intro d vs T hrun
    simp only [inferEnv] at hrun
    obtain ⟨tty, htty, hrun⟩ := bind_okB hrun
    obtain ⟨w, hw, hrun⟩ := bind_okB hrun
    rw [infer_def] at htty
    rw [whnf_def] at hw
    cases w with
    | sort u =>
      dsimp only at hrun
      obtain ⟨bt, hbt, hrun⟩ := bind_okB hrun
      obtain ⟨G1, hG1⟩ := ihb _ _ _ hbt
      refine ⟨max F G1 + 1, ?_⟩
      have hL : (Expr.lam ty body).instantiateList vs
          = Expr.lam (ty.instantiateList vs) (body.instantiateList vs 1) := by
        simp [Expr.instantiateList]
      rw [hL, inferTypeCore_lam_eq, inferTypeCore_mono (Nat.le_max_left F G1) htty, okB_bind,
        whnf_mono (Nat.le_max_left F G1) hw, okB_bind]
      dsimp only
      rw [show (body.instantiateList vs 1).instantiate1 (.fvar d (ty.instantiateList vs))
          = body.instantiateList (Expr.fvar d (ty.instantiateList vs) :: vs) from
        (Expr.instantiateList_cons ..).symm]
      rw [inferTypeCore_mono (Nat.le_max_right F G1) hG1, okB_bind]
      exact hrun
    | _ => exact nomatch hrun
  | app f a ihf iha =>
    intro d vs T hrun
    simp only [inferEnv] at hrun
    obtain ⟨tf, htf, hrun⟩ := bind_okB hrun
    obtain ⟨G1, hG1⟩ := ihf _ _ _ htf
    obtain ⟨w, hw, hrun⟩ := bind_okB hrun
    rw [whnf_def] at hw
    cases w with
    | forallE ty body =>
      dsimp only at hrun
      obtain ⟨ta, hta, hrun⟩ := bind_okB hrun
      obtain ⟨G2, hG2⟩ := iha _ _ _ hta
      obtain ⟨ok, hok, hrun⟩ := bind_okB hrun
      cases ok with
      | false => exact nomatch hrun
      | true =>
        have hT : body.instantiate1 (a.instantiateList vs) = T := by
          simp only [ite_true] at hrun
          exact Except.ok.inj hrun
        let G := max F (max G1 G2)
        have h1 : F ≤ G := Nat.le_max_left _ _
        have h2 : G1 ≤ G := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have h3 : G2 ≤ G := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        refine ⟨G + 1, ?_⟩
        have hA : (Expr.app f a).instantiateList vs
            = Expr.app (f.instantiateList vs) (a.instantiateList vs) := by
          simp [Expr.instantiateList]
        rw [hA, inferTypeCore_app_eq, inferTypeCore_mono h2 hG1, okB_bind, whnf_mono h1 hw, okB_bind]
        dsimp only
        rw [inferTypeCore_mono h3 hG2, okB_bind, defeqArg_mono h1 hok, okB_bind]
        simp [hT]
        rfl
    | _ => exact nomatch hrun
  | letE ty v b _ ihv ihb =>
    intro d vs T hrun
    simp only [inferEnv] at hrun
    obtain ⟨tty, htty, hrun⟩ := bind_okB hrun
    rw [infer_def] at htty
    obtain ⟨u, hu, hrun⟩ := bind_okB hrun
    obtain ⟨tv, htv, hrun⟩ := bind_okB hrun
    obtain ⟨G1, hG1⟩ := ihv _ _ _ htv
    obtain ⟨ok, hok, hrun⟩ := bind_okB hrun
    rw [defeq_def] at hok
    cases ok with
    | false => exact nomatch hrun
    | true =>
      simp only [ite_true] at hrun
      obtain ⟨G2, hG2⟩ := ihb _ _ _ hrun
      let G := max F (max G1 G2)
      have h1 : F ≤ G := Nat.le_max_left _ _
      have h2 : G1 ≤ G := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have h3 : G2 ≤ G := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      have hu' : ensureSort (pureFns mode eager env G) env d tty = .ok u := by
        unfold ensureSort at hu ⊢
        obtain ⟨w, hw, hu⟩ := bind_okB hu
        rw [whnf_def] at hw
        rw [whnf_def, whnf_mono h1 hw, okB_bind]
        exact hu
      refine ⟨G + 1, ?_⟩
      have hLe : (Expr.letE ty v b).instantiateList vs
          = Expr.letE (ty.instantiateList vs) (v.instantiateList vs) (b.instantiateList vs 1) := by
        simp [Expr.instantiateList]
      rw [hLe, inferTypeCore_letE_eq, inferTypeCore_mono h1 htty, okB_bind, hu', okB_bind,
        inferTypeCore_mono h2 hG1, okB_bind, isDefEqCore_mono h1 hok, okB_bind]
      simp only [ite_true]
      rw [← Expr.instantiateList_cons]
      exact inferTypeCore_mono h3 hG2
  | bvar _ | fvar _ _ | sort _ | const _ _ | forallE _ _ _ _ | lit _ | proj _ _ _ _ =>
    intro d vs T hrun
    simp only [inferEnv] at hrun
    exact ⟨F, hrun⟩

/-! ## Per-case lemmas (for the twin's own recursion)

Each concludes the chained inference of the substituted node from the facts the twin establishes
for its parts; the twin's run-time choices (close a shallow term, hit the cache) need no mirror. -/

theorem infEnv_lam {env : Env} {d F G1 : Nat} {ty body tty bt : Expr} {u : Level} {vs : List Expr}
    (htty : inferTypeCore mode eager env F d (ty.instantiateList vs) = .ok tty)
    (hw : whnf mode eager env F d tty = .ok (.sort u))
    (hbt : inferTypeCore mode eager env G1 (d + 1)
      (body.instantiateList (Expr.fvar d (ty.instantiateList vs) :: vs)) = .ok bt) :
    ∃ G, inferTypeCore mode eager env G d ((Expr.lam ty body).instantiateList vs)
      = .ok (.forallE (ty.instantiateList vs) (bt.abstract1 d)) := by
  refine ⟨max F G1 + 1, ?_⟩
  have hL : (Expr.lam ty body).instantiateList vs
      = Expr.lam (ty.instantiateList vs) (body.instantiateList vs 1) := by
    simp [Expr.instantiateList]
  rw [hL, inferTypeCore_lam_eq, inferTypeCore_mono (Nat.le_max_left F G1) htty, okB_bind,
    whnf_mono (Nat.le_max_left F G1) hw, okB_bind]
  dsimp only
  rw [show (body.instantiateList vs 1).instantiate1 (.fvar d (ty.instantiateList vs))
      = body.instantiateList (Expr.fvar d (ty.instantiateList vs) :: vs) from
    (Expr.instantiateList_cons ..).symm]
  rw [inferTypeCore_mono (Nat.le_max_right F G1) hbt, okB_bind]
  rfl

theorem infEnv_app {env : Env} {d F G1 G2 : Nat} {f a tf ty body ta : Expr} {vs : List Expr}
    (hf : inferTypeCore mode eager env G1 d (f.instantiateList vs) = .ok tf)
    (hw : whnf mode eager env F d tf = .ok (.forallE ty body))
    (ha : inferTypeCore mode eager env G2 d (a.instantiateList vs) = .ok ta)
    (hok : defeqArg (pureFns mode eager env F) d (a.instantiateList vs) ta ty = .ok true) :
    ∃ G, inferTypeCore mode eager env G d ((Expr.app f a).instantiateList vs)
      = .ok (body.instantiate1 (a.instantiateList vs)) := by
  let G := max F (max G1 G2)
  have h1 : F ≤ G := Nat.le_max_left _ _
  have h2 : G1 ≤ G := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have h3 : G2 ≤ G := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  refine ⟨G + 1, ?_⟩
  have hA : (Expr.app f a).instantiateList vs
      = Expr.app (f.instantiateList vs) (a.instantiateList vs) := by
    simp [Expr.instantiateList]
  rw [hA, inferTypeCore_app_eq, inferTypeCore_mono h2 hf, okB_bind, whnf_mono h1 hw, okB_bind]
  dsimp only
  rw [inferTypeCore_mono h3 ha, okB_bind, defeqArg_mono h1 hok, okB_bind]
  rfl

theorem infEnv_letE {env : Env} {d F G1 G2 : Nat} {ty v b tty tv T : Expr} {u : Level}
    {vs : List Expr}
    (htty : inferTypeCore mode eager env F d (ty.instantiateList vs) = .ok tty)
    (hu : ensureSort (pureFns mode eager env F) env d tty = .ok u)
    (hv : inferTypeCore mode eager env G1 d (v.instantiateList vs) = .ok tv)
    (hok : isDefEqCore mode eager env F d tv (ty.instantiateList vs) = .ok true)
    (hb : inferTypeCore mode eager env G2 d
      (b.instantiateList (v.instantiateList vs :: vs)) = .ok T) :
    ∃ G, inferTypeCore mode eager env G d ((Expr.letE ty v b).instantiateList vs) = .ok T := by
  let G := max F (max G1 G2)
  have h1 : F ≤ G := Nat.le_max_left _ _
  have h2 : G1 ≤ G := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have h3 : G2 ≤ G := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hu' : ensureSort (pureFns mode eager env G) env d tty = .ok u := by
    unfold ensureSort at hu ⊢
    obtain ⟨w, hw, hu⟩ := bind_okB hu
    rw [whnf_def] at hw
    rw [whnf_def, whnf_mono h1 hw, okB_bind]
    exact hu
  refine ⟨G + 1, ?_⟩
  have hLe : (Expr.letE ty v b).instantiateList vs
      = Expr.letE (ty.instantiateList vs) (v.instantiateList vs) (b.instantiateList vs 1) := by
    simp [Expr.instantiateList]
  rw [hLe, inferTypeCore_letE_eq, inferTypeCore_mono h1 htty, okB_bind, hu', okB_bind,
    inferTypeCore_mono h2 hv, okB_bind, isDefEqCore_mono h1 hok, okB_bind]
  simp only [ite_true]
  rw [← Expr.instantiateList_cons]
  exact inferTypeCore_mono h3 hb

/-! ## The argument's mode under substitution -/

/-- Not a bound variable at the head of the application spine. -/
@[expose] def headNotBVar : Expr → Bool
  | .app f _ => headNotBVar f
  | .bvar _ => false
  | _ => true

theorem isEagerReduce_instantiateList (x : Expr) (ws : List Expr) (d : Nat)
    (h : headNotBVar x = true) :
    (x.instantiateList ws d).isEagerReduce = x.isEagerReduce := by
  match x, h with
  | .app (.app (.const c us) a) b, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .app (.app (.app g a) b) c, h =>
    simp [Expr.instantiateList, Expr.isEagerReduce]
  | .app (.app (.fvar i t) a) b, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .app (.app (.sort u) a) b, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .app (.app (.lam t u) a) b, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .app (.app (.forallE t u) a) b, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .app (.app (.letE t u v) a) b, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .app (.app (.lit l) a) b, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .app (.app (.proj n i e) a) b, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .app (.app (.bvar j) a) b, h => simp [headNotBVar] at h
  | .app (.bvar j) a, h => simp [headNotBVar] at h
  | .app (.fvar i t) a, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .app (.sort u) a, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .app (.const c us) a, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .app (.lam t u) a, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .app (.forallE t u) a, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .app (.letE t u v) a, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .app (.lit l) a, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .app (.proj n i e) a, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .bvar j, h => simp [headNotBVar] at h
  | .fvar i t, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .sort u, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .const c us, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .lam t u, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .forallE t u, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .letE t u v, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .lit l, _ => simp [Expr.instantiateList, Expr.isEagerReduce]
  | .proj n i e, _ => simp [Expr.instantiateList, Expr.isEagerReduce]

theorem argEager_instantiateList (eager : Bool) (x : Expr) (ws : List Expr)
    (h : headNotBVar x = true) :
    argEager eager (x.instantiateList ws) = argEager eager x := by
  unfold argEager
  rw [isEagerReduce_instantiateList x ws 0 h]

/-! ## The per-case lemmas in the forms the twin's slots answer -/

theorem infEnv_app' {env : Env} {d F G1 G2 : Nat} {f a tf ty body ta : Expr} {vs : List Expr}
    (hf : inferTypeCore mode eager env G1 d (f.instantiateList vs) = .ok tf)
    (hw : whnf mode eager env F d tf = .ok (.forallE ty body))
    (ha : inferTypeCore mode eager env G2 d (a.instantiateList vs) = .ok ta)
    (hok : isDefEqCore mode (argEager eager (a.instantiateList vs)) env F d ta ty = .ok true) :
    ∃ G, inferTypeCore mode eager env G d ((Expr.app f a).instantiateList vs)
      = .ok (body.instantiate1 (a.instantiateList vs)) :=
  infEnv_app hf hw ha (by rw [defeqArg_def]; exact hok)

theorem infEnv_letE' {env : Env} {d F G1 G2 : Nat} {ty v b tty tv T : Expr} {u : Level}
    {vs : List Expr}
    (htty : inferTypeCore mode eager env F d (ty.instantiateList vs) = .ok tty)
    (hw : whnf mode eager env F d tty = .ok (.sort u))
    (hv : inferTypeCore mode eager env G1 d (v.instantiateList vs) = .ok tv)
    (hok : isDefEqCore mode eager env F d tv (ty.instantiateList vs) = .ok true)
    (hb : inferTypeCore mode eager env G2 d
      (b.instantiateList (v.instantiateList vs :: vs)) = .ok T) :
    ∃ G, inferTypeCore mode eager env G d ((Expr.letE ty v b).instantiateList vs) = .ok T := by
  refine infEnv_letE (u := u) htty ?_ hv hok hb
  unfold ensureSort
  rw [whnf_def, hw]
  rfl

/-! ## Reduction under an environment -/

/-- The reduction mirror: the head redexes of `t` (λ applied to pending arguments, `let`, and the
function part of an application) are walked with the substitution carried in `vs`; the term the
head-normalization loop continues with is built once. `pend` holds the pending arguments, already
substituted, first one first. -/
@[expose] def betaEnv : Expr → List Expr → List Expr → Expr
  | .lam _ body, vs, a :: pend => betaEnv body (a :: vs) pend
  | .letE _ v b, vs, pend => betaEnv b (v.instantiateList vs :: vs) pend
  | .app f a, vs, pend => betaEnv f vs (a.instantiateList vs :: pend)
  | t, vs, pend => Expr.mkAppN (t.instantiateList vs) pend

section BetaEnv

variable {env : Env} {c : Bool} {d : Nat}

/-- `whnfCore` refinement: whatever `B` head-normalizes to (at some fuel), `A` does too. -/
@[expose] def WR (mode : CheckMode) (eager : Bool) (env : Env) (c : Bool) (d : Nat) (A B : Expr) : Prop :=
  ∀ F w, whnfCore mode eager env F d B c = .ok w → ∃ F', whnfCore mode eager env F' d A c = .ok w

theorem WR.refl (A : Expr) : WR mode eager env c d A A := fun F _ h => ⟨F, h⟩

theorem WR.trans {A B C : Expr} (h1 : WR mode eager env c d A B) (h2 : WR mode eager env c d B C) :
    WR mode eager env c d A C := fun F w h => by
  obtain ⟨F1, h1'⟩ := h2 F w h
  exact h1 F1 w h1'

/-- Refinement of the function part lifts through one argument (the spec's app clause). -/
theorem WR.app {A B : Expr} (z : Expr) (h : WR mode eager env c d A B) :
    WR mode eager env c d (.app A z) (.app B z) := fun F w H => by
  obtain ⟨G, w1, _, hw1, hstep⟩ := whnfCore_app_split H
  obtain ⟨F1, hA⟩ := h G w1 hw1
  refine ⟨max G F1 + 1, ?_⟩
  rw [whnfCore_succ, whnfCoreBody_app, whnfCore_def, whnfCore_mono (Nat.le_max_right G F1) hA,
    okB_bind]
  exact appStep_mono ((fueledFns mode eager env).whnfCore c d) _ _ (fun _ => rfl)
    (fun _ => rfl) (Nat.le_max_left G F1) hstep

theorem WR.mkAppN : ∀ (rest : List Expr) {A B : Expr}, WR mode eager env c d A B →
    WR mode eager env c d (Expr.mkAppN A rest) (Expr.mkAppN B rest)
  | [], _, _, h => h
  | z :: rest, _, _, h => WR.mkAppN rest (h.app z)

/-- One β step at the head. -/
theorem WR.beta (ty body a : Expr) :
    WR mode eager env c d (.app (.lam ty body) a) (body.instantiate1 a) := fun F w H => by
  have hh : whnfCore mode eager env 1 d (.lam ty body) c = .ok (.lam ty body) := whnfCore_lam 0 d ty body
  have H' : whnfApp mode (pureFns mode eager env F) env d (fun x => whnfCore mode eager env F d x c)
      (.lam ty body) [a] = .ok w := by
    rw [whnfApp_lam, whnfAppLam, betaPeel_nil, instList_single]
    exact H
  exact whnfApp_sound [a] (.lam ty body) (.lam ty body) w 1 F hh H'

/-- One ζ step. -/
theorem WR.zeta (ty v b : Expr) :
    WR mode eager env c d (.letE ty v b) (b.instantiate1 v) := fun F _ H => ⟨F + 1, H⟩

/-- **Soundness of the reduction mirror**: whatever the continuation head-normalizes to, the
substituted original does too. -/
theorem betaEnv_sound :
    ∀ (t : Expr) (vs pend : List Expr),
      WR mode eager env c d (Expr.mkAppN (t.instantiateList vs) pend) (betaEnv t vs pend) := by
  intro t
  induction t with
  | lam ty body _ ihb =>
    intro vs pend
    cases pend with
    | nil => simp only [betaEnv]; exact WR.refl _
    | cons a pend =>
      simp only [betaEnv]
      refine WR.trans ?_ (ihb (a :: vs) pend)
      rw [instList_lam, Expr.mkAppN, Expr.instantiateList_cons vs body a 0]
      exact WR.mkAppN pend (WR.beta _ _ _)
  | letE ty v b _ _ ihb =>
    intro vs pend
    simp only [betaEnv]
    refine WR.trans ?_ (ihb _ pend)
    have hLe : (Expr.letE ty v b).instantiateList vs
        = Expr.letE (ty.instantiateList vs) (v.instantiateList vs) (b.instantiateList vs 1) := by
      simp [Expr.instantiateList]
    rw [hLe, Expr.instantiateList_cons vs b _ 0]
    exact WR.mkAppN pend (WR.zeta _ _ _)
  | app f a ihf _ =>
    intro vs pend
    simp only [betaEnv]
    refine WR.trans ?_ (ihf vs _)
    have hA : (Expr.app f a).instantiateList vs
        = Expr.app (f.instantiateList vs) (a.instantiateList vs) := by
      simp [Expr.instantiateList]
    rw [hA]
    exact WR.refl _
  | bvar _ | fvar _ _ | sort _ | const _ _ | forallE _ _ _ _ | lit _ | proj _ _ _ _ =>
    intro vs pend
    simp only [betaEnv]
    exact WR.refl _

end BetaEnv

end ConLeche
