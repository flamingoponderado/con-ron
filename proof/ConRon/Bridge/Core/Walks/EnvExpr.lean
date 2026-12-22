module

public import ConLeche.Verify.BinderLoop
public import ConLeche.Verify.Knot

public section

/-!
# Inference and reduction under an environment: the `Expr`-level lemmas

The twin infers the type of `t.instantiateList vs` without building it: `let`, `λ` and application
nodes are walked with the substitution carried in `vs` (innermost first, as `instantiateList` takes
it).  Each `infEnv_*` lemma concludes con-leche's inference of the substituted node from the facts
the twin establishes for its parts; the twin's run-time choices (close a shallow term, hit the
cache) need no mirror.  `WR` is the matching relation for head reduction.
-/

namespace ConLeche

variable {mode : CheckMode} {eager : Bool}

theorem infEnv_lam {env : Env} {d : Nat} {ty body tty bt : Expr} {u : Level} {vs : List Expr}
    (htty : inferTypeCore mode eager env d (ty.instantiateList vs) = .ok tty)
    (hw : whnf mode eager env d tty = .ok (.sort u))
    (hbt : inferTypeCore mode eager env (d + 1)
      (body.instantiateList (Expr.fvar d (ty.instantiateList vs) :: vs)) = .ok bt) :
    inferTypeCore mode eager env d ((Expr.lam ty body).instantiateList vs)
      = .ok (.forallE (ty.instantiateList vs) (bt.abstract1 d)) := by
  rw [instList_lam, inferTypeCore_lam_eq, htty, okB_bind, hw, okB_bind]
  dsimp only
  rw [← instList_cons0, hbt, okB_bind]
  rfl

theorem infEnv_app' {env : Env} {d : Nat} {f a tf ty body ta : Expr} {vs : List Expr}
    (hf : inferTypeCore mode eager env d (f.instantiateList vs) = .ok tf)
    (hw : whnf mode eager env d tf = .ok (.forallE ty body))
    (ha : inferTypeCore mode eager env d (a.instantiateList vs) = .ok ta)
    (hok : isDefEqCore mode (argEager eager (a.instantiateList vs)) env d ta ty = .ok true) :
    inferTypeCore mode eager env d ((Expr.app f a).instantiateList vs)
      = .ok (body.instantiate1 (a.instantiateList vs)) := by
  have hA : (Expr.app f a).instantiateList vs
      = Expr.app (f.instantiateList vs) (a.instantiateList vs) := by
    simp [Expr.instantiateList]
  have hq : inferTypeCore mode eager env d (.app (f.instantiateList vs) (a.instantiateList vs))
      = (inferTypeCore mode eager env d (f.instantiateList vs) >>= fun tf =>
         whnf mode eager env d tf >>= fun w =>
         match w with
         | .forallE ty body =>
           inferTypeCore mode eager env d (a.instantiateList vs) >>= fun ta =>
           defeqArg (pureFns mode eager env) d (a.instantiateList vs) ta ty >>= fun ok =>
           if ok then pure (body.instantiate1 (a.instantiateList vs))
           else throw (.invalid "application type mismatch")
         | _ => throw (.invalid "function expected")) := by
    rw [inferTypeCore_unfold]; rfl
  rw [hA, hq, hf, okB_bind, hw, okB_bind]
  dsimp only
  rw [ha, okB_bind, defeqArg_def, hok, okB_bind]
  rfl

theorem infEnv_letE' {env : Env} {d : Nat} {ty v b tty tv T : Expr} {u : Level}
    {vs : List Expr}
    (htty : inferTypeCore mode eager env d (ty.instantiateList vs) = .ok tty)
    (hw : whnf mode eager env d tty = .ok (.sort u))
    (hv : inferTypeCore mode eager env d (v.instantiateList vs) = .ok tv)
    (hok : isDefEqCore mode eager env d tv (ty.instantiateList vs) = .ok true)
    (hb : inferTypeCore mode eager env d
      (b.instantiateList (v.instantiateList vs :: vs)) = .ok T) :
    inferTypeCore mode eager env d ((Expr.letE ty v b).instantiateList vs) = .ok T := by
  have hLe : (Expr.letE ty v b).instantiateList vs
      = Expr.letE (ty.instantiateList vs) (v.instantiateList vs) (b.instantiateList vs 1) := by
    simp [Expr.instantiateList]
  have hq : ∀ ty v b, inferTypeCore mode eager env d (.letE ty v b)
      = (inferTypeCore mode eager env d ty >>= fun tty =>
         ensureSortCore mode eager env d tty >>= fun _ =>
         inferTypeCore mode eager env d v >>= fun tv =>
         isDefEqCore mode eager env d tv ty >>= fun ok =>
         if ok then inferTypeCore mode eager env d (b.instantiate1 v)
         else throw (.invalid "let value type mismatch")) := by
    intro ty v b
    rw [inferTypeCore_unfold]; rfl
  rw [hLe, hq, htty, okB_bind, ensureSortCore_eq, hw, okB_bind]
  dsimp only
  rw [show (pure u : CheckM Level) = .ok u from rfl, okB_bind, hv, okB_bind, hok, okB_bind]
  simp only [ite_true]
  rw [← instList_cons0]
  exact hb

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

/-! ## Reduction under an environment -/

section Reduce

variable {env : Env} {c : Bool} {d : Nat}

/-- `whnfCore` refinement: whatever `B` head-normalizes to, `A` does too. -/
@[expose] def WR (mode : CheckMode) (eager : Bool) (env : Env) (c : Bool) (d : Nat) (A B : Expr) : Prop :=
  ∀ w, whnfCore mode eager env d B c = .ok w → whnfCore mode eager env d A c = .ok w

theorem WR.refl (A : Expr) : WR mode eager env c d A A := fun _ h => h

theorem WR.trans {A B C : Expr} (h1 : WR mode eager env c d A B) (h2 : WR mode eager env c d B C) :
    WR mode eager env c d A C := fun w h => h1 w (h2 w h)

/-- Refinement of the function part lifts through one argument (the spec's app clause). -/
theorem WR.app {A B : Expr} (z : Expr) (h : WR mode eager env c d A B) :
    WR mode eager env c d (.app A z) (.app B z) := fun w H => by
  obtain ⟨w1, hw1, hstep⟩ := whnfCore_app_split H
  rw [whnfCore_unfold, whnfCoreBody_app, whnfCore_def, h w1 hw1, okB_bind]
  exact hstep

theorem WR.mkAppN : ∀ (rest : List Expr) {A B : Expr}, WR mode eager env c d A B →
    WR mode eager env c d (Expr.mkAppN A rest) (Expr.mkAppN B rest)
  | [], _, _, h => h
  | z :: rest, _, _, h => WR.mkAppN rest (h.app z)

/-- One β step at the head. -/
theorem WR.beta (ty body a : Expr) :
    WR mode eager env c d (.app (.lam ty body) a) (body.instantiate1 a) := fun w H => by
  have H' : whnfApp mode (pureFns mode eager env) env d (fun x => whnfCore mode eager env d x c)
      (.lam ty body) [a] = .ok w := by
    rw [whnfApp_lam, whnfAppLam, betaPeel_nil, instList_single]
    exact H
  exact whnfApp_sound [a] (.lam ty body) (.lam ty body) w (whnfCore_lam d ty body) H'

/-- One ζ step. -/
theorem WR.zeta (ty v b : Expr) :
    WR mode eager env c d (.letE ty v b) (b.instantiate1 v) := fun _ H => by
  rw [whnfCore_unfold]; exact H

end Reduce

end ConLeche
