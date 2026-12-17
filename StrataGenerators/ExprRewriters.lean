import StrataGenerators.HasTypeAGen.TestSupport
import Strata.Transform.FoldConnectives
import Strata.Transform.SeqTotalize
import Strata.Transform.EqualitySimplification

/-!
# Expression rewriters keep the type and the value of a closed expression

Several phases rewrite expressions in place: `FoldConnectives`, `SeqTotalize`, the fold of
`Simplify` (which `FoldAxioms` applies to axioms) and the term fold of `EqualitySimplification`.
Their correctness rests on assumptions Strata states but does not prove for `Core.Factory`
(`AxiomFoldSound`, `RewriteSound`, and the factory assumptions of `CtxSound`). On a closed
well-typed expression the claim is concrete: the rewrite has the same type, and when the
expression evaluates to a constant, so does the rewrite, to the same constant.

Key definitions: `rewriteFailure`, `connectiveFailures`, `simplifyCtx`.
-/

namespace StrataGenerators.ExprRewriters

open Lambda Core

/-- The context `Simplify` folds in over `Core.Factory` alone. A closed expression of `Core.Factory`
    calls no program function, so no name carries a lambda (`Simplify.lambdaCarriers`). -/
def simplifyCtx : Core.Simplify.Ctx := Core.Simplify.Ctx.ofFactory Core.Factory

/-- The constant `e` evaluates to over `Core.Factory`, if it evaluates to one. -/
def constValue? (e : Expression.Expr) : Option LConst :=
  match eval 100 e with
  | .const _ c => some c
  | _ => none

/-- How `rewrite` changes the closed expression `e` of type `ty`, or `none` when it keeps both
    the type and, if `e` evaluates to a constant, that constant. -/
def rewriteFailure (rewrite : Expression.Expr → Expression.Expr) (e : Expression.Expr)
    (ty : LMonoTy) : Option String :=
  let r := rewrite e
  match LExpr.typeCheck (T := LExprParams') [] r with
  | some ty' =>
    if ty' != ty then some s!"has type {ty'} after the rewrite, not {ty}"
    else match constValue? e with
      | some c =>
        if constValue? r == some c then none
        else some s!"evaluates to {c}, its rewrite {r} to {(eval 100 r)}"
      | none => none
  | none => some s!"rewrite {r} does not type-check"

/-- `e` as an operand of `and`, `or` and `==>` next to each Boolean literal, on both sides: the
    shapes `foldConnectives` rewrites, which a generated expression rarely has. Empty unless `e`
    is a Boolean. -/
def connectiveWraps (e : Expression.Expr) (ty : LMonoTy) : List Expression.Expr :=
  if ty != .bool then [] else
  let m := Core.coreLoc
  let op (n : String) : Expression.Expr :=
    .op m ⟨n, ()⟩ (some (.arrow .bool (.arrow .bool .bool)))
  let lits : List Expression.Expr := [.boolConst m true, .boolConst m false]
  ["Bool.And", "Bool.Or", "Bool.Implies"].flatMap fun n =>
    lits.flatMap fun l => [.app m (.app m (op n) l) e, .app m (.app m (op n) e) l]

/-- `rewriteFailure` of `foldConnectives` on each of `connectiveWraps e ty`. -/
def connectiveFailures (e : Expression.Expr) (ty : LMonoTy) : List String :=
  (connectiveWraps e ty).filterMap (rewriteFailure Core.FoldConnectives.foldConnectives · ty)

end StrataGenerators.ExprRewriters
