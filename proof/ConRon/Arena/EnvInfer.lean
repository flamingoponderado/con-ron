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

public section

namespace ConRon.Arena

/-- The per-call state: the result cache, the open-depth memo, the next environment id. -/
structure IEnvCall where
  cache : Std.HashMap (EIdx × Nat × Nat) EIdx := {}
  depth : Std.HashMap EIdx Nat := {}
  next : Nat := 1

/-- Terms whose open part is at most this deep are substituted (the old path). -/
def ienvDepthMax : Nat := 128

/-- The depth of `t`'s open part (0 for a closed term), memoized for the call.  Reads only. -/
def ienvOpenDepth : Nat → EIdx → IEnvCall → AM (Nat × IEnvCall)
  | 0, _, c => pure (ienvDepthMax + 1, c)
  | fuel + 1, t, c => do
    if ← instListCutoff t 0 then pure (0, c)
    else
      match c.depth[t]? with
      | some v => pure (v, c)
      | none => do
        let kids : List EIdx ← match ← view t with
          | .app f a => pure [f, a]
          | .lam ty b => pure [ty, b]
          | .forallE ty b => pure [ty, b]
          | .letE ty v b => pure [ty, v, b]
          | .proj _ _ e => pure [e]
          | _ => pure []
        let (m, c) ← kids.foldlM (fun (acc : Nat × IEnvCall) k => do
            let (dk, c') ← ienvOpenDepth fuel k acc.2
            pure (max acc.1 dk, c')) (0, c)
        pure (m + 1, { c with depth := c.depth.insert t (m + 1) })

/-- The head of an application spine. -/
def spineHead : Nat → EIdx → AM EIdx
  | 0, h => pure h
  | fuel + 1, h => do
    if h.tag == ETag.app then
      match ← viewApp h with
      | none => pure h
      | some (g, _) => spineHead fuel g
    else pure h

/-- Inference under an environment. -/
def inferEnvA (r : CoreFnsA) (fe : IFEnv) :
    Nat → Nat → EIdx → Array EIdx → Nat → IEnvCall → AM (EIdx × IEnvCall)
  | 0, _, _, _, _, _ => fail (.internal "fuel exhausted: inferEnv")
  | fuel + 1, d, t, vs, eid, c => do
    if vs.size == 0 then pure (← r.infer d t, c)
    else if ← instListCutoff t 0 then pure (← r.infer d t, c)
    else do
      let (od, c) ← ienvOpenDepth coreWalkFuel t c
      if od ≤ ienvDepthMax then do
        let ct ← instantiateListFast coreWalkFuel t vs 0
        pure (← r.infer d ct, c)
      else
        match c.cache[(t, d, eid)]? with
        | some x => pure (x, c)
        | none => do
          let (x, c) ← match ← view t with
            | .letE ty v b => do
              let ty2 ← instantiateListFast coreWalkFuel ty vs 0
              let tty ← r.infer d ty2
              let _ ← ensureSort r fe d tty
              let (tv, c) ← inferEnvA r fe fuel d v vs eid c
              if !(← r.defeq d tv ty2) then fail (.invalid "let value type mismatch")
              else do
                let v2 ← instantiateListFast coreWalkFuel v vs 0
                let id := c.next
                inferEnvA r fe fuel d b (vs.push v2) id { c with next := id + 1 }
            | .lam ty body => do
              let ty2 ← instantiateListFast coreWalkFuel ty vs 0
              let tty ← r.infer d ty2
              let w ← r.whnf d tty
              if w.tag == ETag.sort then do
                let fv ← internFVarE d ty2
                let id := c.next
                let (bt, c) ← inferEnvA r fe fuel (d + 1) body (vs.push fv) id
                  { c with next := id + 1 }
                pure (← inferLamResult ty2 bt d, c)
              else fail (.invalid "expected a sort")
            | .app f a => do
              let (tf, c) ← inferEnvA r fe fuel d f vs eid c
              let w ← r.whnf d tf
              if w.tag == ETag.forallE then
                match ← viewBind w with
                | none => failDanglingE
                | some (dom, body) => do
                  let (ta, c) ← inferEnvA r fe fuel d a vs eid c
                  -- `defeqArg` reads only whether the argument is an `eagerReduce _ _`
                  -- application: the open argument answers the same unless its spine head is a
                  -- bound variable
                  let hd ← spineHead coreWalkFuel a
                  let aChk ← if hd.tag == ETag.bvar then instantiateListFast coreWalkFuel a vs 0
                    else pure a
                  if !(← defeqArg r d aChk ta dom) then
                    fail (.invalid "application type mismatch")
                  else if ← instListCutoff body 0 then pure (body, c)
                  else do
                    let ac ← instantiateListFast coreWalkFuel a vs 0
                    pure (← instantiate1Fast coreWalkFuel body ac 0, c)
              else fail (.invalid "function expected")
            | _ => do
              let ct ← instantiateListFast coreWalkFuel t vs 0
              pure (← r.infer d ct, c)
          pure (x, { c with cache := c.cache.insert (t, d, eid) x })

end ConRon.Arena
