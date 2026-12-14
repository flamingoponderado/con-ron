/-
# `ConRon.Arena.EnvInfer` — inference under an environment (the twin)

`inferEnvA r fe fuel d t vs eid c` infers the type of `t` with its loose bound variables
substituted by `vs` (push order: bound variable `j` is `vs[vs.size - 1 - j]`, the
`instantiateListFast` convention), without building the substituted term where it can avoid it:

* a closed term, or one whose open part is at most `ienvDepthMax` deep, is substituted and inferred
  through the knot (`r.infer`) — this keeps every cache hit of the old path on shallow terms;
* otherwise `let`, `λ` and application are walked with the substitution carried in `vs`; anything
  else is substituted and inferred through the knot.

Results are cached for the call (`IEnvCall`), keyed by (term, depth, environment id); every push
gets a fresh id, so equal ids mean equal environments.  The Expr-level soundness is
`ConLeche.inferEnv_sound` and the per-case lemmas `infEnv_lam`/`infEnv_app`/`infEnv_letE`
(con-panqueque `DESIGN-ENVSUBST.md`).
-/
module

public import ConRon.Arena.Core

@[expose] public section

namespace ConRon.Arena

open ConLeche

/-- The per-call state: the result cache, the open-depth memo, the next environment id. -/
structure IEnvCall where
  cache : Std.HashMap (EIdx × Nat × Nat) EIdx := {}
  depth : Std.HashMap EIdx Nat := {}
  next : Nat := 1

/-- Terms whose open part is at most this deep are substituted (the old path). -/
def ienvDepthMax : Nat := 128

/-- `instListCutoff h 0`, read off a store: `h` denotes a term with no loose bound variable. -/
def closedIn (st : EStore) (h : EIdx) : Bool :=
  let bRaw := (bvarOfData (st.derived h)).toNat
  bRaw < satRange && bRaw ≤ 0

/-- The depth of `t`'s open part (0 for a closed term), memoized in `m`.  A pure function of the
store: it only steers the choice between the two paths, so nothing about it needs proof. -/
def ienvOpenDepth (st : EStore) : Nat → EIdx → Std.HashMap EIdx Nat → Nat × Std.HashMap EIdx Nat
  | 0, _, m => (ienvDepthMax + 1, m)
  | fuel + 1, t, m =>
    if closedIn st t then (0, m)
    else
      match m[t]? with
      | some v => (v, m)
      | none =>
        let kids : List EIdx := match st.view t with
          | some (.app f a) => [f, a]
          | some (.lam ty b) => [ty, b]
          | some (.forallE ty b) => [ty, b]
          | some (.letE ty v b) => [ty, v, b]
          | some (.proj _ _ e) => [e]
          | _ => []
        let (k, m) := kids.foldl (fun (acc : Nat × Std.HashMap EIdx Nat) x =>
            if acc.1 > ienvDepthMax then acc
            else
              let (dk, m') := ienvOpenDepth st fuel x acc.2
              (max acc.1 dk, m')) (0, m)
        (k + 1, m.insert t (k + 1))

/-- Is the head of `h`'s application spine certainly not a bound variable?  (`false` when unsure.) -/
def spineNoBVar (st : EStore) : Nat → EIdx → Bool
  | 0, _ => false
  | fuel + 1, h =>
    match st.view h with
    | some (.app g _) => spineNoBVar st fuel g
    | some (.bvar _) => false
    | some _ => true
    | none => false

/-- The argument `defeqArg` reads (only for its `eagerReduce _ _` shape): the open argument when
its spine head is certainly not a bound variable, the substituted one otherwise. -/
def envArgChk (a : EIdx) (vs : Array EIdx) : AM EIdx := do
  if spineNoBVar (← get).store coreWalkFuel a then pure a
  else instantiateListFast coreWalkFuel a vs 0

/-- One node of the walk under an environment, with the recursive call `rec` as a parameter:
`let`, `λ` and application are walked, anything else is substituted and inferred through the
knot. -/
def inferEnvStep (r : CoreFnsA) (fe : IFEnv)
    (rec : Nat → EIdx → Array EIdx → Nat → IEnvCall → AM (EIdx × IEnvCall))
    (d : Nat) (t : EIdx) (vs : Array EIdx) (eid : Nat) (c : IEnvCall) :
    AM (EIdx × IEnvCall) := do
  match ← view t with
  | .letE ty v b => do
    let ty2 ← instantiateListFast coreWalkFuel ty vs 0
    let tty ← r.infer d ty2
    let _ ← ensureSort r fe d tty
    let (tv, c) ← rec d v vs eid c
    if !(← r.defeq d tv ty2) then fail (.invalid "let value type mismatch")
    else do
      let v2 ← instantiateListFast coreWalkFuel v vs 0
      rec d b (vs.push v2) c.next { c with next := c.next + 1 }
  | .lam ty body => do
    let ty2 ← instantiateListFast coreWalkFuel ty vs 0
    let tty ← r.infer d ty2
    let w ← r.whnf d tty
    if w.tag == ETag.sort then do
      let fv ← internFVarE d ty2
      let (bt, c) ← rec (d + 1) body (vs.push fv) c.next { c with next := c.next + 1 }
      let res ← inferLamResult ty2 bt d
      pure (res, c)
    else fail (.invalid "expected a sort")
  | .app f a => do
    let (tf, c) ← rec d f vs eid c
    let w ← r.whnf d tf
    if w.tag == ETag.forallE then
      match ← viewBind w with
      | none => failDanglingE
      | some (dom, body) => do
        let (ta, c) ← rec d a vs eid c
        -- `defeqArg` reads only whether the argument is an `eagerReduce _ _` application: the
        -- open argument answers the same when its spine head is not a bound variable
        let aChk ← envArgChk a vs
        if !(← defeqArg r d aChk ta dom) then fail (.invalid "application type mismatch")
        else if ← instListCutoff body 0 then pure (body, c)
        else do
          let ac ← instantiateListFast coreWalkFuel a vs 0
          let res ← instantiate1Fast coreWalkFuel body ac 0
          pure (res, c)
    else fail (.invalid "function expected")
  | _ => do
    let ct ← instantiateListFast coreWalkFuel t vs 0
    let res ← r.infer d ct
    pure (res, c)

/-- Inference under an environment. -/
def inferEnvA (r : CoreFnsA) (fe : IFEnv) :
    Nat → Nat → EIdx → Array EIdx → Nat → IEnvCall → AM (EIdx × IEnvCall)
  | 0, _, _, _, _, _ => fail (.internal "fuel exhausted: inferEnv")
  | fuel + 1, d, t, vs, eid, c => do
    if vs.size == 0 then
      let res ← r.infer d t
      pure (res, c)
    else if ← instListCutoff t 0 then
      let res ← r.infer d t
      pure (res, c)
    else do
      let s ← get
      let od := (ienvOpenDepth s.store coreWalkFuel t c.depth).1
      let c := { c with depth := (ienvOpenDepth s.store coreWalkFuel t c.depth).2 }
      if od ≤ ienvDepthMax then do
        let ct ← instantiateListFast coreWalkFuel t vs 0
        let res ← r.infer d ct
        pure (res, c)
      else
        match c.cache[(t, d, eid)]? with
        | some x => pure (x, c)
        | none => do
          let (x, c) ← inferEnvStep r fe (inferEnvA r fe fuel) d t vs eid c
          pure (x, { c with cache := c.cache.insert (t, d, eid) x })

end ConRon.Arena
