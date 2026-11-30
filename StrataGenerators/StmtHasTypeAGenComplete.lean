import StrataGenerators.ProcedureHasTypeAGen.Support
import Strata.Languages.Core.Typing.Spec.NamesWF

open Lambda LExpr RandomChoice Core Imperative TypeSpec ArbString
open StrataGenerators.Stmt StrataGenerators.Procedure StrataGenerators.Function

/-!
# The completeness of `genStmt` and `genStmtChain`, indexed by `StatementWellTyped`

`spec_complete_at` proves that each well-typed statement is in the support of `genStmt` at a given size and
body-length cap, under side conditions that mention both. `spec_complete`, in
`StrataGenerators.StmtHasTypeAGenCompleteExists`, removes the size and the cap from the side conditions and
is the main completeness statement. The declarative
relation `StatementWellTyped`, in `Strata.Languages.Core.Typing.Spec.TypingSpec`, decides
which statements are well typed. The proof needs **no** helper relation that follows the shape
of the generator. It runs by induction on the *typing derivation* itself, with one motive for a
statement and one for a statement chain.

## The side conditions

A random generator with a bound cannot reach *each* well-typed statement, so its support is strictly
narrower than the set that the specification accepts. Four recursive predicates over the tree of a
statement hold the remaining gaps. Each of them is a **function** that gives a `Prop`, and none of them is
an inductive relation:

* **`InGenShape`** holds the two facts about a shape that the generator fixes and that the specification
  leaves free. Those facts are that the metadata is the default value, and that the annotation of an `init`
  is monomorphic.
* **`AlphabetOk`** holds the conditions about the alphabet of an identifier and about a size. Each
  generated *name* is in the support of `genIdentName`, which holds exactly the legal bare identifiers of
  Core that are not a reserved keyword. That condition covers the label of an `assert`, of an `assume` and
  of a `cover`, the label of a block and of an invariant, the variable of an `init`, and the name of a type
  constructor with its parameters. Each nested body and each invariant list of a loop is at most
  `maxStmtSeqLen` long, so a statement with a longer one is outside the support at every size. Each other
  generated *list* is inside the budget for a size at its depth. The type of an `init` is in the support
  of `genLMonoTy`.
* **`CallOk`** holds the shape of a call. A `.cmd (.call …)` statement is reachable only when its argument
  list is the recipe of the generator, which is `mkArgs` over `outTargets`, for some callee, at some
  sampled instantiation of the type parameters and some mask for the order of the arguments. The predicate
  is `True` at each node that is not a call, and it recurses into each nested body.
* **`ExprOk`** holds the reachability of each expression, through the scope and the size at each node. Each
  expression of the statement is in the support of `genLExpr`, at the size of *its own* level of the
  nesting, and in the scope that is available *there*.

## No proof can remove the predicates

`StmtHasTypeAGenCompleteGaps.lean` proves that `InGenShape` and `AlphabetOk` are
necessary. For each of them, it gives a statement that `StatementWellTyped` accepts and that the
support of `genStmt` does not hold.
Those theorems are `metadata_gap` and `label_gap`.

One of the gaps has a counterexample that a person can write in Core:

* `genStmt` always emits the default metadata, and the grammar of Core has a prefix for an
  annotation on each statement. Read `metadata_gap`.

Each other gap needs a witness that lives in the abstract syntax tree alone. `genAssertCmd`,
`genAssumeCmd`, `genCoverCmd` and `genFreshName` each draw from `genIdentName`, so each name of a parsed
program is reachable. `mkArgs` takes a mask for an interleaving, so the order of an `inArg` and an `outArg`
is free, and a call such as `call p(out y, 1);` is reachable.

Three predicates of Strata come close to a condition here, and none of them discharges one:

* `Imperative.Stmt.stripMetaData` erases the metadata of a `block`, an `ite`, a `loop`, an `exit` and a
  `typeDecl`. It leaves a `.cmd` node unchanged, and the gap about the metadata is at a
  `.cmd` node.
* `Core.WF.WFcallProp.lhsWF` states the fact about distinct names that `CallOk` needs for the written-to
  keys of a call. Its parent `Core.WF.WFStatementProp` is not recursive, because its cases for a `block`,
  an `ite` and a `loop` are empty structures. Therefore it says nothing about a call inside a body.
* `LContext.WellKindedTy`, which is a premise of each `init` rule, bounds the type constructors of an
  annotation. The support of `genLMonoTy` also bounds the depth of the type and its free type variables, so
  `WellKindedTy` is too weak for the clause of `AlphabetOk` about an `init`.

The other clause of `InGenShape` asks that the annotation of an `init` is monomorphic. The front end of
Core builds a local annotation of that form only, so no parsed program can break that clause. It is
necessary at the level of the abstract syntax tree only.

The *correspondence* for a procedure call is a top-level hypothesis, `ProcSigComplete procs P`, which is
the converse of `ProcSigCorresponds`. It says that the context `procs` of the generator holds the callee
that a well-typed call resolves in the program. The list `imm` of immutable variables is a parameter, so
that a procedure body, whose inputs and `old` variables are immutable, is covered. The statement typing does
not record which variables are immutable, so `WritesOk imm` asks that no `set` writes one, and `CallOk`
reads `imm` for the write-backs of a call.

A further premise, `StatementNamesWF`, says that no `init` names a function of the context and no
local type declaration names a declaration of the program. `ProgramNamesWF` requires both of every
program, and the generator never declares a variable named like a function.

## Why the side conditions are per expression, and not per environment

A hypothesis of the form "each expression that the specification accepts at a type is in the support of
`genLExpr` at a fixed depth" is **unsatisfiable**, and `Gaps.hExprC_unsatisfiable` machine-checks that
fact. It fails twice over, at a leaf:

* **The scope.** The rule `HasTypeA.fvar` accepts an *annotated* free variable against the empty context,
  because it reads the type from the annotation. With an empty context of free variables, nothing in the
  support holds a free variable, which `genLExpr_no_fvars` proves. That obstruction does not depend on the
  depth.
* **The depth.** `genLExpr` recurses structurally on the depth, so its support at a fixed depth has a
  bounded depth, and the specification accepts a term of each depth.

An existential over the depth does **not** help, because the predicate is false at each depth, so the
existential is false too. `Gaps.not_exists_depth_GenLExprComplete` proves that. The quantifier must move
*inside*, to one expression at a time, in a scope that holds the free variables of that expression, and at
a depth that bounds it. `ExprOk` is that predicate. `exprOk_assert_of_syntactic` discharges one clause of
it from exactly the syntactic side conditions of `genLExpr_complete`, and `exprOk_assert_true` gives a
statement that satisfies it.

-/

namespace StrataGenerators.Stmt.SpecComplete
variable {octx : OpCtx} {tvars : List TyIdentifier}
variable {maxStmtSeqLen : Nat} {pctx : PolyOpCtx}

-- ── bridge lemmas ──
theorem procToTCtx_find_rev (ctx : VarCtx) (x : Identifier Unit) (mty : LMonoTy)
    (h : (procToTCtx ctx).types.find? x = some (.forAll [] mty)) : Map.find? ctx x = some mty := by
  rw [procToTCtx_find] at h
  cases hc : Map.find? ctx x with
  | none => rw [hc] at h; simp at h
  | some m => rw [hc] at h; simp only [Option.map_some] at h; injection h with h; injection h with _ h; rw [h]

theorem procToTCtx_fresh_rev (ctx : VarCtx) (x : Identifier Unit)
    (h : (procToTCtx ctx).types.find? x = none) : Map.find? ctx x = none := by
  rw [procToTCtx_find] at h
  cases hc : Map.find? ctx x with
  | none => rfl
  | some m => rw [hc] at h; simp at h

/-- A fresh `genIdentName` name that is not in `avoid` is in `genFreshName`'s support.
    `genFreshName` draws from `genIdentName`, whose support holds no keyword, so this needs no
    separate `dodgeKeyword` premise. -/
theorem freshName_reach (ctx : VarCtx) (x : Identifier Unit) {avoid : List String}
    (hname : x.name ∈ SPMF.support (genIdentName (G := SPMF)))
    (hfresh : Map.find? ctx x = none) (havoid : x.name ∉ avoid) :
    x.name ∈ SPMF.support (genFreshName (G := SPMF) ctx avoid) := by
  have hctx : VarCtx.isFresh ctx ⟨x.name, ()⟩ = true := by
    unfold VarCtx.isFresh VarCtx.find?; obtain ⟨nm, u⟩ := x; cases u; rw [hfresh]; rfl
  have hcond : (ctx.isFresh ⟨x.name, ()⟩ && !avoid.contains x.name) = true := by
    simp only [hctx, Bool.true_and, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not]
    exact havoid
  rw [SPMF.mem_support_iff_may, genFreshName]; walk [(mem_law hname).obs]
  refine ⟨_, rfl, ?_⟩
  rw [ite_eq_left hcond]

theorem writable_nil_eq (ctx : VarCtx) : ctx.writable [] = ctx := by
  rw [VarCtx.writable]; exact List.filter_eq_self.mpr (fun _ _ => rfl)

-- ── Residual shape side condition (`InGenShape`) ────────────────────────────
-- Two facts about a shape belong here: the metadata is the default value, and
-- the annotation of an `init` is monomorphic. The generator reaches each other shape. It draws a
-- label from `genIdentName` and both boundedness values for a `typeDecl`. A procedure `call` is
-- admissible here (its further conditions about the recipe and the instantiation live in `CallOk`).
--
-- `metadata_gap` (`StmtHasTypeAGenCompleteGaps.lean`) shows that the metadata
-- clause is necessary.

mutual
/-- The metadata/annotation shape the generator emits, recursively over the tree. -/
def InGenShape : Statement → Prop
  | .cmd (CmdExt.cmd (.init _ (.forAll [] _) _ md)) => md = default
  | .cmd (CmdExt.cmd (.init _ _ _ _)) => False          -- polymorphic annotation: unreachable
  | .cmd (CmdExt.cmd (.set _ _ md)) => md = default
  | .cmd (CmdExt.cmd (.assert _ _ md)) => md = default
  | .cmd (CmdExt.cmd (.assume _ _ md)) => md = default
  | .cmd (CmdExt.cmd (.cover _ _ md)) => md = default
  | .cmd (CmdExt.call _ _ _ md) => md = default
  | .block _ body md => md = default ∧ InGenShapeList body
  | .ite _ t e md => md = default ∧ InGenShapeList t ∧ InGenShapeList e
  | .loop _ _ _ body md => md = default ∧ InGenShapeList body
  | .exit _ md => md = default
  | .typeDecl _ md => md = default

/-- `InGenShape` lifted to a statement list. -/
def InGenShapeList : List Statement → Prop
  | [] => True
  | s :: ss => InGenShape s ∧ InGenShapeList ss
end

-- ── Residual alphabet/size side condition (`AlphabetOk`) at size `n` ─────────

mutual
/-- The identifier-alphabet + size kernel, recursively over the tree, at size `n`.
    Names lie in their generator's support. Each nested body (of a `block`, of a `loop` and of each arm
    of an `ite`) and each invariant list of a `loop` is at most `maxStmtSeqLen` long, because `genStmt`
    draws each of these lengths from `[0, maxStmtSeqLen]`. Each other generated list is within the
    budget available at its nesting depth.

    Each clause about a *name* is one condition: membership in the support of `genIdentName`, which holds
    exactly the legal bare identifiers of Core that are not a reserved keyword, and which
    `mem_support_genIdentName_iff_isId` describes. Therefore no
    program that the Core parser accepts can break a name clause. The clauses
    stay, because a `Statement` holds a bare `String`, which need not be a legal identifier. `label_gap`, in
    `StmtHasTypeAGenCompleteGaps.lean`, is the counterexample, and no program that a person writes in Core has
    that shape.

    The clause for an `init` needs no separate condition about a keyword, because
    `genIdentName`'s support already excludes every keyword. The clause for a `typeDecl` also asks
    for a local type name (`isLocalTypeName`). -/
def AlphabetOk (tvars : List TyIdentifier) (maxStmtSeqLen : Nat) : Nat → Statement → Prop
  | n, .cmd (CmdExt.cmd (.init x (.forAll [] mty) _ _)) =>
      x.name ∈ SPMF.support (genIdentName (G := SPMF)) ∧
      mty ∈ SPMF.support (genLMonoTy (G := SPMF) tvars n)
  | _, .cmd (CmdExt.cmd (.init _ _ _ _)) => True
  | _, .cmd (CmdExt.cmd (.set _ _ _)) => True
  | _, .cmd (CmdExt.cmd (.assert l _ _)) =>
      l ∈ SPMF.support (genIdentName (G := SPMF))
  | _, .cmd (CmdExt.cmd (.assume l _ _)) =>
      l ∈ SPMF.support (genIdentName (G := SPMF))
  | _, .cmd (CmdExt.cmd (.cover l _ _)) =>
      l ∈ SPMF.support (genIdentName (G := SPMF))
  | _, .cmd (CmdExt.call _ _ _ _) => True
  | 0, .block .. => False
  | (n+1), .block label body _ =>
      label ∈ SPMF.support (genIdentName (G := SPMF)) ∧
      body.length ≤ maxStmtSeqLen ∧ AlphabetOkList tvars maxStmtSeqLen n body
  | 0, .ite .. => False
  | (n+1), .ite _ t e _ =>
      t.length ≤ maxStmtSeqLen ∧ e.length ≤ maxStmtSeqLen ∧
      AlphabetOkList tvars maxStmtSeqLen n t ∧ AlphabetOkList tvars maxStmtSeqLen n e
  | 0, .loop .. => False
  | (n+1), .loop _ _ invs body _ =>
      invs.length ≤ maxStmtSeqLen ∧ (∀ p ∈ invs, p.1 ∈ SPMF.support (genIdentName (G := SPMF))) ∧
      body.length ≤ maxStmtSeqLen ∧ AlphabetOkList tvars maxStmtSeqLen n body
  | _, .exit _ _ => True
  | n, .typeDecl tc _ =>
      isLocalTypeName tc.name = true ∧
      tc.name ∈ SPMF.support (genIdentName (G := SPMF)) ∧ tc.params.length ≤ n ∧
      (∀ s ∈ tc.params, s ∈ SPMF.support (genIdentName (G := SPMF)))

/-- `AlphabetOk` lifted to a statement list at size `n`. -/
def AlphabetOkList (tvars : List TyIdentifier) (maxStmtSeqLen : Nat) : Nat → List Statement → Prop
  | _, [] => True
  | n, s :: ss => AlphabetOk tvars maxStmtSeqLen n s ∧ AlphabetOkList tvars maxStmtSeqLen n ss
end

-- ── Scope threading for the call recipe ─────────────────────────────────────

/-- The output scope of the variables of a statement, as the generator threads it. Only an `init` extends the
    scope, with its own fresh variable. Each other constructor leaves the scope unchanged, and that includes a
    *well-typed* `call`, because each argument of such a call is already in scope and its chain of `init`
    statements is therefore empty. This definition gives the same scope as the completeness proof gives at each
    node, and `CallOkList` threads it, so that `outTargets` of a nested `call` reads the scope at that node. -/
def stepCtx (ctx : VarCtx) : Statement → VarCtx
  | .cmd (CmdExt.cmd (.init x (.forAll [] mty) _ _)) => ctx.insert ⟨x.name, ()⟩ mty
  | _ => ctx

/-- The output scope of a whole chain: fold `stepCtx` left-to-right. -/
def stepCtxList (ctx : VarCtx) : List Statement → VarCtx
  | [] => ctx
  | s :: ss => stepCtxList (stepCtx ctx s) ss

/-- The known types after a statement: a top-level `typeDecl` registers its
    constructor, and every other statement leaves them unchanged. -/
def stepKt (kt : Lambda.KnownTypes) : Statement → Lambda.KnownTypes
  | .typeDecl tc _ =>
    match kt.addWithError { name := tc.name, metadata := tc.numargs } default with
    | .ok kt' => kt'
    | .error _ => kt
  | _ => kt

/-- A well-typed statement changes the known types as `stepKt` says: only a
    top-level `typeDecl` registers a constructor. -/
theorem stepKt_of_wellTyped {P : Program} {C C' : LContext CoreLParams} {ts ts' : TypeScopes}
    {L : List String} {s : Statement} (h : StatementWellTyped P C ts L s C' ts') :
    C'.knownTypes = stepKt C.knownTypes s := by
  cases h with
  | typeDecl _ _ _ _ tc _ _ _ hoktc _ =>
    unfold LContext.addKnownTypeWithError at hoktc
    cases hk : C.knownTypes.addWithError { name := tc.name, metadata := tc.numargs } default with
    | error _ => simp only [hk, bind, Except.bind, reduceCtorEq] at hoktc
    | ok kt' =>
      simp only [hk, bind, Except.bind, Except.ok.injEq] at hoktc
      subst hoktc
      simp only [stepKt, hk]
  | _ => rfl

-- ── Residual call-recipe side condition (`CallOk`), scope-threaded ──────────

/-- A condition on one call, given the known types and the scope at the call, the size, and the
    name, type arguments and arguments of the call. -/
abbrev CallLeafPred : Type :=
  Lambda.KnownTypes → VarCtx → Nat → String → Option (List LTy) → List (CallArg Expression) → Prop

/-- A condition on one call that names no size. -/
abbrev CallLeafFreePred : Type :=
  Lambda.KnownTypes → VarCtx → String → Option (List LTy) → List (CallArg Expression) → Prop

/-- The clauses that every call recipe shares, with the out targets `T` as a parameter and the
    remaining clauses `Rest` last: the callee `s` is a known procedure of that name, the argument
    list is `mkArgs s.M T exprs mask`, the stored type arguments are the instantiation of the
    callee's type parameters by `σvals`, and the in-out block is usable. -/
def CallRecipe (imm : List (Identifier Unit)) (procs : ProcSigCtx) (ctx : VarCtx) (pname : String)
    (tyArgs : Option (List LTy)) (args : List (CallArg Expression)) (s : ProcSig)
    (σvals : List LMonoTy) (T : @LMonoTySignature Unit) (exprs : List Expression.Expr)
    (mask : List Bool) (Rest : Prop) : Prop :=
  s ∈ procs ∧
  s.pname = pname ∧
  args = StrataGenerators.Stmt.mkArgs s.M T exprs mask ∧
  tyArgs = callTyArgs s.typeArgs (s.typeArgs.zip σvals) ∧
  (StrataGenerators.Stmt.substSig (s.typeArgs.zip σvals) s.M).all (usableName imm ctx) = true ∧
  Rest

/-- The type instantiation `σvals` of the callee's type parameters `typeArgs` is drawn by the type
    sampler at size `n`. -/
abbrev TyInstAt (kt : Lambda.KnownTypes) (ctx : VarCtx) (n : Nat) (typeArgs : List TyIdentifier)
    (σvals : List LMonoTy) : Prop :=
  σvals ∈ SPMF.support
    (typeArgs.mapM (fun _ =>
      sampleTyArg kt tvars n (generableTypesFromCtx ctx.values [] octx)) : SPMF (List LMonoTy))

/-- Each by-value input is drawn by `genLExpr` at size `n` at its type. -/
abbrev InputsAt (ctx : VarCtx) (n : Nat) (exprs : List Expression.Expr) (tys : List LMonoTy) :
    Prop :=
  List.Forall₂
    (fun e τ => e ∈ SPMF.support (genLExpr (G := SPMF) ctx.toFVarCtx octx pctx tvars [] n τ))
    exprs tys

/-- The call-recipe side condition for one call, at size `n`. A call `pname tyArgs args` is
    admissible only when its argument list is exactly the generator's recipe for *some* sampled
    type-instantiation `σvals` (with `σ := s.typeArgs.zip σvals`) and *some* argument-order mask
    `mask`: `mkArgs s.M (outTargets [] ctx (substSig σ s.O)) exprs mask` for some callee `s` and for
    some by-value inputs, and its stored type arguments are the instantiation of the callee's type
    parameters by `σ`. The predicate also asks for a usable instantiated in-out block and for the
    reachability of each input by `genLExpr` at the *instantiated* input type of the callee.
    `hσvals` places `σvals` in the sampling step's support. The generator's other guards follow from
    the typing of the call: its written-to names are distinct (`WFcallProp.lhsWF`,
    `call_written_nodup`) and all in scope (`call_no_init`), so the emitted group is the bare call
    and the output scope is `ctx`.

    The `mask` existential is what makes the argument *order* free: a fixed order (in-out, then
    by-value input, then out target) would miss every well-typed call in another order. The in-out
    block leads, because `M` heads both the input signature and the output signature.

    The existential costs nothing: `mkArgs_surjective` shows that some mask reaches
    *every* order-preserving interleaving of the by-value inputs with the out
    targets, and `exists_mask_mkArgs_iff` shows it reaches no more than those. So
    this clause admits exactly the argument orders the `call` rule leaves free. -/
def CallLeaf (imm : List (Identifier Unit)) (procs : ProcSigCtx) (kt : Lambda.KnownTypes)
    (ctx : VarCtx) (n : Nat) (pname : String) (tyArgs : Option (List LTy))
    (args : List (CallArg Expression)) : Prop :=
  ∃ (s : ProcSig) (σvals : List LMonoTy) (exprs : List Expression.Expr) (mask : List Bool),
    CallRecipe imm procs ctx pname tyArgs args s σvals
      (outTargets imm ctx (StrataGenerators.Stmt.substSig (s.typeArgs.zip σvals) s.O))
      exprs mask
      (TyInstAt (octx := octx) (tvars := tvars) kt ctx n s.typeArgs σvals ∧
        InputsAt (octx := octx) (tvars := tvars) (pctx := pctx) ctx n exprs
          (StrataGenerators.Stmt.substSig (s.typeArgs.zip σvals) s.I).values)

mutual
/-- A condition `Leaf` on each call of a statement, threaded through the evolving scope `ctx`, the
    known types `kt` and the size `n`. A call must meet `Leaf`, a statement that is not a call meets
    the condition trivially, and a nested body is checked at its own size `n - 1`, with the body's
    own scope. -/
def CallOkWith (Leaf : CallLeafPred)
    (kt : Lambda.KnownTypes) (ctx : VarCtx) (n : Nat) : Statement → Prop
  | .cmd (CmdExt.call pname tyArgs args _) => Leaf kt ctx n pname tyArgs args
  | .cmd (CmdExt.cmd _) => True
  | .block _ body _ => CallOkWithList Leaf kt ctx (n - 1) body
  | .ite _ t e _ => CallOkWithList Leaf kt ctx (n - 1) t ∧ CallOkWithList Leaf kt ctx (n - 1) e
  | .loop _ _ _ body _ => CallOkWithList Leaf kt ctx (n - 1) body
  | .exit _ _ => True
  | .typeDecl _ _ => True

/-- `CallOkWith` lifted to a statement chain, threading the scope with `stepCtx` and the known types
    with `stepKt`. -/
def CallOkWithList (Leaf : CallLeafPred)
    (kt : Lambda.KnownTypes) (ctx : VarCtx) (n : Nat) : List Statement → Prop
  | [] => True
  | s :: ss => CallOkWith Leaf kt ctx n s ∧ CallOkWithList Leaf (stepKt kt s) (stepCtx ctx s) n ss
end

/-- The call-recipe side condition: `CallLeaf` at each call, threaded through the evolving scope
    and known types, at size `n`. It is `True` on every non-call leaf and recurses into each nested
    body. -/
def CallOk (imm : List (Identifier Unit)) (procs : ProcSigCtx) (kt : Lambda.KnownTypes)
    (ctx : VarCtx) (n : Nat) (s : Statement) : Prop :=
  CallOkWith (CallLeaf (octx := octx) (tvars := tvars) (pctx := pctx) imm procs) kt ctx n s

/-- `CallOk` lifted to a statement chain, threading the scope with `stepCtx`
    and the known types with `stepKt`. -/
def CallOkList (imm : List (Identifier Unit)) (procs : ProcSigCtx) (kt : Lambda.KnownTypes)
    (ctx : VarCtx) (n : Nat) (ss : List Statement) : Prop :=
  CallOkWithList (CallLeaf (octx := octx) (tvars := tvars) (pctx := pctx) imm procs) kt ctx n ss

-- ── Residual write side condition (`WritesOk`) ───────────────────────────────

mutual
/-- No `set` writes an immutable variable. The generator draws a `set` target from the writable
    part of the scope (`VarCtx.writable imm`), and the statement typing does not record which
    variables are immutable, so this is a side condition. A call's write-backs are covered by
    `CallOk`, whose `usableName` and `outTargets` read `imm`. -/
def WritesOk (imm : List (Identifier Unit)) : Statement → Prop
  | .cmd (CmdExt.cmd (.set x _ _)) => x ∉ imm
  | .cmd _ => True
  | .block _ body _ => WritesOkList imm body
  | .ite _ t e _ => WritesOkList imm t ∧ WritesOkList imm e
  | .loop _ _ _ body _ => WritesOkList imm body
  | .exit _ _ => True
  | .typeDecl _ _ => True

/-- `WritesOk` lifted to a statement list. -/
def WritesOkList (imm : List (Identifier Unit)) : List Statement → Prop
  | [] => True
  | s :: ss => WritesOk imm s ∧ WritesOkList imm ss
end

-- ── Residual expression-reachability side condition (`ExprOk`) ──────────────

/-- The expressions of one command, reachable by `genLExpr` at size `n` in the scope
    `ctx`. This is the per-command half of `ExprOk`.

    `set`'s clause is stated against the type the scope gives its target, because
    that is the type the generator draws the right-hand side at. -/
def CmdExprOk (ctx : VarCtx) (n : Nat) : Cmd Expression → Prop
  | .init _ (.forAll [] mty) (.det e) _ =>
      e ∈ SPMF.support (genLExpr (G := SPMF) ctx.toFVarCtx octx pctx tvars [] n mty)
  | .init _ _ _ _ => True
  | .set x (.det e) _ =>
      ∀ mty, Map.find? ctx x = some mty →
        e ∈ SPMF.support (genLExpr (G := SPMF) ctx.toFVarCtx octx pctx tvars [] n mty)
  | .set _ _ _ => True
  | .assert _ e _ =>
      e ∈ SPMF.support (genLExpr (G := SPMF) ctx.toFVarCtx octx pctx tvars [] n .bool)
  | .assume _ e _ =>
      e ∈ SPMF.support (genLExpr (G := SPMF) ctx.toFVarCtx octx pctx tvars [] n .bool)
  | .cover _ e _ =>
      e ∈ SPMF.support (genLExpr (G := SPMF) ctx.toFVarCtx octx pctx tvars [] n .bool)

mutual
/-- **Expression reachability, threaded through the evolving scope and size.** Every
    expression the statement holds is in `genLExpr`'s support at the size of *its own*
    nesting level and in the scope available *there*.

    A hypothesis of the form `∀ d ctx, GenLExprComplete ctx.toFVarCtx octx tvars d` is **unsatisfiable**, which
    `Gaps.hExprC_unsatisfiable` proves. `GenLExprComplete` asks for *each* well-typed expression at a *fixed*
    depth, and that fails twice over. An annotated free
    variable is well-typed in the empty context but unreachable when the scope is
    empty, and the support of `genLExpr` at a fixed depth has a bounded depth, and the specification accepts a
    term of each depth. An existential over the depth repairs neither obstruction, which
    `Gaps.not_exists_depth_GenLExprComplete` proves. The quantifier must move *inside*, to one expression at a
    time, and this predicate does that.

    It is satisfiable, and `exprOk_assert_of_syntactic` discharges a clause of it from
    the syntactic side conditions of `genLExpr_complete`. Nested bodies drop to `n - 1`
    and re-thread the scope, exactly as `AlphabetOk` and `CallOk` do. -/
def ExprOk (ctx : VarCtx) (n : Nat) : Statement → Prop
  | .cmd (CmdExt.cmd c) => CmdExprOk (octx := octx) (tvars := tvars) (pctx := pctx) ctx n c
  -- A call's by-value inputs are `CallOk`'s business, not this predicate's.
  | .cmd (CmdExt.call _ _ _ _) => True
  | .block _ body _ => ExprOkList ctx (n - 1) body
  | .ite cond t e _ =>
      (∀ g, cond = .det g →
        g ∈ SPMF.support (genLExpr (G := SPMF) ctx.toFVarCtx octx pctx tvars [] n .bool)) ∧
      ExprOkList ctx (n - 1) t ∧ ExprOkList ctx (n - 1) e
  | .loop guard measure invs body _ =>
      (∀ g, guard = .det g →
        g ∈ SPMF.support (genLExpr (G := SPMF) ctx.toFVarCtx octx pctx tvars [] n .bool)) ∧
      (∀ m, measure = some m →
        m ∈ SPMF.support (genLExpr (G := SPMF) ctx.toFVarCtx octx pctx tvars [] n .int)) ∧
      (∀ p ∈ invs, p.2 ∈
        SPMF.support (genLExpr (G := SPMF) ctx.toFVarCtx octx pctx tvars [] n .bool)) ∧
      ExprOkList ctx (n - 1) body
  | .exit _ _ => True
  | .typeDecl _ _ => True

/-- `ExprOk` lifted to a statement chain, threading the scope with `stepCtx`. -/
def ExprOkList (ctx : VarCtx) (n : Nat) : List Statement → Prop
  | [] => True
  | s :: ss => ExprOk ctx n s ∧ ExprOkList (stepCtx ctx s) n ss
end

/-- **`ExprOk` is satisfiable.** Its `assert` clause follows from exactly the
    syntactic side conditions of `genLExpr_complete`: the expression is well-typed,
    holds no bound-variable names, has its free variables and operators in the
    ambient contexts, has simple types, and fits the depth budget. The same
    derivation discharges the `assume`/`cover`/`ite`/`loop` clauses, which are the
    same membership at `.bool`, and the `init`/`set` clauses at their own type.

    This is what the old `hExprC` could never have: reachability is claimed for *one*
    expression, in a scope that holds its free variables, at a depth that bounds it. -/
theorem exprOk_assert_of_syntactic (ctx : VarCtx) (n : Nat) (l : String)
    (e : Expression.Expr) (md : Imperative.MetaData Expression)
    (hwt : HasTypeA' [] e .bool)
    (hnames : emptyNames e)
    (hvars : allVarsInCtx ctx.toFVarCtx octx e)
    (hats : AllTypesSimple tvars n [] e)
    (hdepth : termDepth [] e ≤ n) :
    CmdExprOk (octx := octx) (tvars := tvars) (pctx := pctx) ctx n (.assert l e md) :=
  genLExpr_complete ctx.toFVarCtx octx pctx tvars [] n .bool
    genLMonoTy_mem_bool 3 e (Or.inl ⟨hwt, hnames, hvars, hats, hdepth⟩)

/-- **`ExprOk` holds of one concrete statement**, at each size and in the empty scope. That statement is
    `assert [l]: true;`. This witness is what gives `spec_complete_at` real content, and
    `Gaps.hExprC_unsatisfiable` proves that a hypothesis over each environment has no such witness. -/
theorem exprOk_assert_true (n : Nat) :
    ExprOk (octx := octx) (tvars := tvars) (pctx := pctx) []  n
      (.cmd (CmdExt.cmd (.assert "l" (LExpr.const genLoc (LConst.boolConst true)) default))) := by
  simp only [ExprOk]
  exact exprOk_assert_of_syntactic [] n "l" _ default
    ((HasTypeA_iff_typeCheck (T := LExprParams') []
      (LExpr.const genLoc (LConst.boolConst true)) LMonoTy.bool).mpr rfl)
    (by simp [emptyNames]) (by simp [allVarsInCtx]) AllTypesSimple.boolConst
    (by simp [termDepth])

-- ── Command-statement completeness ──────────────────────────────────────────

/-- **Completeness for a single `.cmd (CmdExt.cmd c)` statement.** A well-typed command in
    generator shape (`InGenShape`), whose names and types the generator reaches (`AlphabetOk`) and
    whose expressions it reaches (`CmdExprOk`), and that declares no variable named like a function
    of `C` (`CmdNamesWF`), is produced by `genStmt … n`, with an output scope equivalent to the
    output scopes of the typing. -/
theorem genCmdStmt_complete_spec (imm : List (Identifier Unit)) (procs : ProcSigCtx) (labels : List String)
    (C : LContext CoreLParams) (ctx : VarCtx) (n : Nat) (ts ts' : TypeScopes)
    (c : Cmd Expression)
    (hΓ : Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types)
    (hwt : CmdWellTyped C ts c ts')
    (hshape : InGenShape (.cmd (CmdExt.cmd c))) (hwrites : WritesOk imm (.cmd (CmdExt.cmd c)))
    (hok : AlphabetOk tvars maxStmtSeqLen n (.cmd (CmdExt.cmd c)))
    (hExprC : CmdExprOk (octx := octx) (tvars := tvars) (pctx := pctx) ctx n c)
    (hnames : CmdNamesWF (fun x => x ∈ C.functions) c) :
    ∃ ctx', Strata.Util.HMaps.Equiv ts' (procToTCtx ctx').types ∧
      ctx' = stepCtx ctx (.cmd (CmdExt.cmd c)) ∧
      (⟨[Stmt.cmd (CmdExt.cmd c)], C, ctx'⟩ : GenStmtResult) ∈
        SPMF.support (genStmt (G := SPMF) octx tvars imm procs labels C ctx pctx n maxStmtSeqLen) := by
  -- Reduce the goal to membership in `genCmd`'s support via the `genCmdStmt` wrapper
  -- and the `genCmdStmt_mem` lifting into `genStmt`.
  have hlift : ∀ (r : GenCmdResult),
      r ∈ SPMF.support
        (genCmd (G := SPMF) octx tvars imm ctx n pctx (functionNames C) C.knownTypes) →
      (⟨[Stmt.cmd (CmdExt.cmd r.cmd)], C, r.outCtx⟩ : GenStmtResult) ∈
        SPMF.support (genStmt (G := SPMF) octx tvars imm procs labels C ctx pctx n maxStmtSeqLen) := by
    intro r hr
    refine genCmdStmt_mem procs C ctx n _ ?_
    simp only [genCmdStmt, mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨r, hr, rfl⟩
  have hctxFind : ∀ x mty, ts.find? x = some (.forAll [] mty) → Map.find? ctx x = some mty :=
    fun x mty hfind => procToTCtx_find_rev ctx x mty ((hΓ.find? x).symm.trans hfind)
  have hctxFresh : ∀ x, ts.find? x = none → Map.find? ctx x = none :=
    fun x hfresh => procToTCtx_fresh_rev ctx x ((hΓ.find? x).symm.trans hfresh)
  have hinsertEquiv : ∀ x mty, Strata.Util.HMaps.Equiv (ts.insert x (.forAll [] mty))
      (procToTCtx (ctx.insert x mty)).types :=
    fun x mty => (Strata.Util.HMaps.insert_equiv hΓ _ _).trans (procToTCtx_insert ctx x mty).1.symm
  -- A declared variable of the typing that is not immutable is a writable variable of `ctx`.
  have hwritable : ∀ x mty, ts.find? x = some (.forAll [] mty) → x ∉ imm →
      List.Mem (x, mty) (ctx.writable imm) := by
    intro x mty hfind hx
    exact List.mem_filter.mpr ⟨Map.find?_mem ctx x mty (hctxFind x mty hfind), by simpa using hx⟩
  have hnotFn : ∀ nm, nm ∉ C.functions → nm ∉ functionNames C :=
    fun nm hnot hmem => hnot (mem_functions_of_mem_functionNames hmem)
  cases hwt with
  | init_det x xty e mty md _ hfresh hnovar hxty hwk hexpr hequiv =>
    subst hxty
    have hmdc : md = default := hshape
    subst hmdc
    obtain ⟨hname, hmtyReach⟩ := hok
    have hreach := hExprC
    simp only [CmdExprOk] at hreach
    have hgen := binderAnnotsKnownIn_iff.mpr hexpr.2.1
    obtain ⟨nm, u⟩ := x; cases u
    have hfresh' : Map.find? ctx ⟨nm, ()⟩ = none := hctxFresh ⟨nm, ()⟩ hfresh
    refine ⟨ctx.insert ⟨nm, ()⟩ mty, hequiv.trans (hinsertEquiv ⟨nm, ()⟩ mty), rfl, ?_⟩
    exact hlift ⟨.init ⟨nm,()⟩ (.forAll [] mty) (.det e) default, ctx.insert ⟨nm,()⟩ mty⟩ (by
      rw [genCmd_support_iff octx tvars imm ctx n _ pctx (functionNames C) C.knownTypes]
      refine Or.inl ?_
      simp only [genInitDet, mem_support_bind_iff, mem_support_pure_iff]
      exact ⟨nm, freshName_reach ctx ⟨nm,()⟩ hname hfresh' (hnotFn nm hnames),
        mty, hmtyReach, e, hreach, by rw [ite_eq_left hgen]⟩)
  | init_nondet x xty mty md _ hfresh hxty hwk hequiv =>
    subst hxty
    have hmdc : md = default := hshape
    subst hmdc
    obtain ⟨hname, hmtyReach⟩ := hok
    obtain ⟨nm, u⟩ := x; cases u
    have hfresh' : Map.find? ctx ⟨nm, ()⟩ = none := hctxFresh ⟨nm, ()⟩ hfresh
    refine ⟨ctx.insert ⟨nm, ()⟩ mty, hequiv.trans (hinsertEquiv ⟨nm, ()⟩ mty), rfl, ?_⟩
    exact hlift ⟨.init ⟨nm,()⟩ (.forAll [] mty) .nondet default, ctx.insert ⟨nm,()⟩ mty⟩ (by
      rw [genCmd_support_iff octx tvars imm ctx n _ pctx (functionNames C) C.knownTypes]
      refine Or.inr (Or.inl ?_)
      simp only [genInitNondet, mem_support_bind_iff, mem_support_pure_iff]
      exact ⟨nm, freshName_reach ctx ⟨nm,()⟩ hname hfresh' (hnotFn nm hnames), mty, hmtyReach, rfl⟩)
  | set_det x mty e md _ hfind hexpr hequiv =>
    have hmdc : md = default := hshape
    subst hmdc
    have hE := hExprC
    simp only [CmdExprOk] at hE
    have hmem := hwritable x mty hfind hwrites
    refine ⟨ctx, hequiv.trans hΓ, rfl, ?_⟩
    refine hlift ⟨.set x (.det e) default, ctx⟩ ?_
    rw [genCmd_support_iff octx tvars imm ctx n _ pctx (functionNames C) C.knownTypes]
    refine Or.inr (Or.inr (Or.inl ⟨List.length_pos_of_mem hmem, ?_⟩))
    simp only [genSetDet, mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨(x, mty), (mem_support_elements_iff _).mpr hmem, e, hE mty (hctxFind x mty hfind),
      by rw [ite_eq_left (binderAnnotsKnownIn_iff.mpr hexpr.2.1)]⟩
  | set_nondet x mty md _ hfind hequiv =>
    have hmdc : md = default := hshape
    subst hmdc
    have hmem := hwritable x mty hfind hwrites
    refine ⟨ctx, hequiv.trans hΓ, rfl, ?_⟩
    refine hlift ⟨.set x .nondet default, ctx⟩ ?_
    rw [genCmd_support_iff octx tvars imm ctx n _ pctx (functionNames C) C.knownTypes]
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨List.length_pos_of_mem hmem, ?_⟩)))
    simp only [genSetNondet, mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨(x, mty), (mem_support_elements_iff _).mpr hmem, rfl⟩
  | assert l e md _ hexpr hequiv =>
    have hmdc : md = default := hshape
    subst hmdc
    have hlreach : l ∈ SPMF.support (genIdentName (G := SPMF)) := hok
    have hE := hExprC
    simp only [CmdExprOk] at hE
    refine ⟨ctx, hequiv.trans hΓ, rfl, hlift ⟨.assert l e default, ctx⟩ ?_⟩
    rw [genCmd_support_iff octx tvars imm ctx n _ pctx (functionNames C) C.knownTypes]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    simp only [genAssertCmd, mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨l, hlreach, e, hE, by rw [knownOrTrue_of_known (binderAnnotsKnownIn_iff.mpr hexpr.2.1)]⟩
  | assume l e md _ hexpr hequiv =>
    have hmdc : md = default := hshape
    subst hmdc
    have hlreach : l ∈ SPMF.support (genIdentName (G := SPMF)) := hok
    have hE := hExprC
    simp only [CmdExprOk] at hE
    refine ⟨ctx, hequiv.trans hΓ, rfl, hlift ⟨.assume l e default, ctx⟩ ?_⟩
    rw [genCmd_support_iff octx tvars imm ctx n _ pctx (functionNames C) C.knownTypes]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    simp only [genAssumeCmd, mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨l, hlreach, e, hE, by rw [knownOrTrue_of_known (binderAnnotsKnownIn_iff.mpr hexpr.2.1)]⟩
  | cover l e md _ hexpr hequiv =>
    have hmdc : md = default := hshape
    subst hmdc
    have hlreach : l ∈ SPMF.support (genIdentName (G := SPMF)) := hok
    have hE := hExprC
    simp only [CmdExprOk] at hE
    refine ⟨ctx, hequiv.trans hΓ, rfl, hlift ⟨.cover l e default, ctx⟩ ?_⟩
    rw [genCmd_support_iff octx tvars imm ctx n _ pctx (functionNames C) C.knownTypes]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
    simp only [genCoverCmd, mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨l, hlreach, e, hE, by rw [knownOrTrue_of_known (binderAnnotsKnownIn_iff.mpr hexpr.2.1)]⟩

/-- A reachable, non-enclosing label is in `genFreshLabel`'s support (discharges the
    `block` rule's `label ∉ L` premise against the generator's freshness filter). -/
theorem genFreshLabel_complete (labels : List String) (label : String)
    (hreach : label ∈ SPMF.support (genIdentName (G := SPMF)))
    (hfresh : label ∉ labels) :
    label ∈ SPMF.support (genFreshLabel (G := SPMF) labels) := by
  rw [SPMF.mem_support_iff_may, genFreshLabel]; walk [(mem_law hreach).obs]
  refine ⟨_, rfl, ?_⟩
  rw [ite_eq_right hfresh]

/-- `genFreshLabel_complete`, and `mem_support_genIdentName_iff` discharges its hypothesis on
    reachability from syntax. All three hypotheses are then decidable conditions on `label`. It is
    a bare Core identifier. It is not a reserved keyword. It is different from each label that
    encloses it. -/
theorem genFreshLabel_complete_of_syntactic (labels : List String) (label : String)
    (hsyn : StrataGenerators.Function.IsGenIdentName label)
    (hnotkw : isReservedKeyword label = false)
    (hfresh : label ∉ labels) :
    label ∈ SPMF.support (genFreshLabel (G := SPMF) labels) :=
  genFreshLabel_complete labels label
    (StrataGenerators.Function.mem_support_genIdentName_of_syntactic hsyn hnotkw) hfresh

/-- Every input expression of a well-typed call has binder annotations that are known in `C`:
    it is a bare variable or a well-typed expression. -/
theorem callInputs_binderAnnotsKnown {C : LContext CoreLParams} {P : Program} {ts : TypeScopes}
    {pname : String} {callArgs : List (CallArg Expression)} {proc : Procedure}
    {σ : List (TyIdentifier × LMonoTy)}
    (hfind : Program.Procedure.find? P pname = some proc)
    (hwf : WF.WFcallProp P pname callArgs)
    (hin : ∀ i (hi : i < (CallArg.getInputExprs callArgs).length)
           (hj : i < proc.header.inputs.values.length),
        match (CallArg.getInputExprs callArgs)[i] with
        | .fvar _ x none => ts.find? x = some (.forAll []
            (LMonoTy.subst (Strata.Util.HMaps.ofScopes [σ]) (proc.header.inputs.values[i])))
        | e => ExprWellTyped C ts e
            (LMonoTy.subst (Strata.Util.HMaps.ofScopes [σ]) (proc.header.inputs.values[i]))) :
    ∀ e ∈ CallArg.getInputExprs callArgs, binderAnnotsKnownIn C.knownTypes e = true := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hj : i < proc.header.inputs.values.length := by
    rw [ListMap.values_eq_map_snd,
      show (proc.header.inputs.map Prod.snd).length = proc.header.inputs.length from
        List.length_map .., ← (hwf.argsMatch hfind).inputCount]
    exact hi
  have hty := hin i hi hj
  cases hcase : (CallArg.getInputExprs callArgs)[i] with
  | fvar _ _ ann =>
    cases ann with
    | none => simp [binderAnnotsKnownIn, LExpr.binderAnnotations]
    | some t =>
      rw [hcase] at hty
      exact binderAnnotsKnownIn_iff.mpr hty.2.1
  | _ =>
    rw [hcase] at hty
    exact binderAnnotsKnownIn_iff.mpr hty.2.1

-- ── Mutual statement / statement-chain completeness ─────────────────────────

private theorem keys_append (a b : @LMonoTySignature Unit) :
    ListMap.keys (a ++ b) = ListMap.keys a ++ ListMap.keys b := by
  induction a with
  | nil => rfl
  | cons p a ih => obtain ⟨k, v⟩ := p; exact congrArg (k :: ·) ih

private theorem mem_keys_of_mem {q : Identifier Unit × LMonoTy} :
    ∀ {l : List (Identifier Unit × LMonoTy)}, q ∈ l → q.1 ∈ ListMap.keys l
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (mem_keys_of_mem h)

/-- A well-typed call's written-to names are distinct (`WFcallProp.lhsWF`), so the in-out block and
    the out targets of its recipe have distinct keys. -/
theorem call_written_nodup {M T : @LMonoTySignature Unit} {σ : List (TyIdentifier × LMonoTy)}
    {exprs : List Expression.Expr} {mask : List Bool} {callArgs : List (CallArg Expression)}
    (hargs : callArgs = StrataGenerators.Stmt.mkArgs M T exprs mask)
    (hnd : (CallArg.getLhs callArgs).Nodup) :
    (StrataGenerators.Stmt.substSig σ M ++ T).keys.Nodup := by
  rw [hargs, getLhs_mkArgs] at hnd
  rwa [keys_append, StrataGenerators.Stmt.substSig_keys]

/-- A well-typed call's written-to names are all in scope, so its recipe declares none of them: the
    generator emits the bare call. -/
theorem call_no_init {ctx : VarCtx} {ts : TypeScopes}
    {M T : @LMonoTySignature Unit} {σ : List (TyIdentifier × LMonoTy)}
    {exprs : List Expression.Expr} {mask : List Bool} {callArgs : List (CallArg Expression)}
    (hΓ : Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types)
    (hargs : callArgs = StrataGenerators.Stmt.mkArgs M T exprs mask)
    (hlhs : ∀ v, v ∈ CallArg.getLhs callArgs → (ts.find? v).isSome) :
    (StrataGenerators.Stmt.substSig σ M).filter (needsInit ctx)
      ++ T.filter (needsInit ctx) = [] := by
  have hin : ∀ q : Identifier Unit × LMonoTy, q.1 ∈ CallArg.getLhs callArgs → needsInit ctx q = false := by
    intro q hq
    have h := hlhs q.1 hq
    rw [hΓ.find? q.1, procToTCtx_find] at h
    simpa [needsInit, VarCtx.isFresh, VarCtx.find?, Option.isSome_map] using h
  rw [hargs, getLhs_mkArgs] at hin
  rw [List.append_eq_nil_iff]
  refine ⟨List.filter_eq_nil_iff.mpr fun q hq => ?_, List.filter_eq_nil_iff.mpr fun q hq => ?_⟩
  · simpa using hin q (List.mem_append_left _ (by
      simpa [StrataGenerators.Stmt.substSig_keys] using mem_keys_of_mem hq))
  · simpa using hin q (List.mem_append_right _ (mem_keys_of_mem hq))

/-- Typing a statement leaves the function table of the context unchanged. -/
theorem statementWellTyped_functions_eq {P : Program} {C C' : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {s : Statement}
    (h : StatementWellTyped P C ts L s C' ts') : C'.functions = C.functions := by
  induction h using StatementWellTyped.rec
    (motive_2 := fun C _ _ _ C' _ _ => C'.functions = C.functions) with
  | cmd => rfl
  | block => rfl
  | ite_det => rfl
  | ite_nondet => rfl
  | loop => rfl
  | exit => rfl
  | typeDecl _ _ _ _ _ _ _ _ hadd _ => exact Lambda.addKnownTypeWithError_functions_eq _ _ _ _ hadd
  | nil => rfl
  | cons _ _ _ _ _ _ _ _ _ _ _ ihs ihss => exact ihss.trans ihs

/-- After a well-typed statement, the remaining statements still declare no variable named like a
    function and no local type named like a declaration, because the statement does not change the
    functions in scope. -/
theorem statementsNamesWF_tail {P : Program} {C C' : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {s : Statement} {ss : List Statement}
    (hs : StatementWellTyped P C ts L s C' ts')
    (hnm : StatementsNamesWF P (fun x => x ∈ C.functions) (s :: ss)) :
    StatementsNamesWF P (fun x => x ∈ C'.functions) ss := by
  rw [statementWellTyped_functions_eq hs]; exact hnm.2

/-- The generator's guards on a well-typed call whose argument list is `mkArgs s.M T exprs mask`,
    for the instantiation `σ` of the callee's type parameters: the written-to names are distinct,
    all in scope (so no group is declared), the inputs have known binder annotations, and the
    in-out block names no function. -/
theorem call_recipe_guards {P : Program} {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {ctx : VarCtx} {pname : String} {tyArgs : Option (List LTy)}
    {callArgs : List (CallArg Expression)} {s : ProcSig} {σ : List (TyIdentifier × LMonoTy)}
    {T : @LMonoTySignature Unit} {exprs : List Expression.Expr} {mask : List Bool}
    (hwt : CmdExtWellTyped C P ts (CmdExt.call pname tyArgs callArgs default) ts')
    (hΓ : Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types)
    (hargs : callArgs = StrataGenerators.Stmt.mkArgs s.M T exprs mask) :
    (StrataGenerators.Stmt.substSig σ s.M ++ T).keys.Nodup ∧
    (StrataGenerators.Stmt.substSig σ s.M).filter (needsInit ctx)
      ++ T.filter (needsInit ctx) = [] ∧
    exprs.all (binderAnnotsKnownIn C.knownTypes) = true ∧
    ((StrataGenerators.Stmt.substSig σ s.M).filter (needsInit ctx)).all
      (fun q => !(functionNames C).contains q.1.name) = true := by
  cases hwt with
  | call _ _ _ proc _ _ _ hfind hwf hlhs hin _ _ _ _ =>
    have hEmpty := call_no_init (σ := σ) hΓ hargs hlhs
    refine ⟨call_written_nodup (σ := σ) hargs hwf.lhsWF, hEmpty, ?_, ?_⟩
    · refine List.all_eq_true.mpr (fun e he => callInputs_binderAnnotsKnown hfind hwf hin e ?_)
      rw [hargs, getIn_mkArgs]
      exact List.mem_append_right _ he
    · rw [(List.append_eq_nil_iff.mp hEmpty).1]
      rfl

/-- A generated group whose declaration chain is empty is the bare call: if the chain
    `filter M ++ filter T` of declared names is empty, a generator result that is the chain
    followed by the call of the recipe `mkArgs s.M T exprs mask` is the call alone, with the scope
    unchanged. -/
theorem mem_of_bare_call {S : Set GenStmtResult} {C : LContext CoreLParams} {ctx : VarCtx}
    {pname : String} {tyArgs : Option (List LTy)} {callArgs : List (CallArg Expression)}
    {s : ProcSig} {σ : List (TyIdentifier × LMonoTy)} {T : @LMonoTySignature Unit}
    {exprs : List Expression.Expr} {mask : List Bool}
    (hpname : s.pname = pname)
    (hargs : callArgs = StrataGenerators.Stmt.mkArgs s.M T exprs mask)
    (htyArgs : tyArgs = callTyArgs s.typeArgs σ)
    (hEmpty : (StrataGenerators.Stmt.substSig σ s.M).filter (needsInit ctx)
      ++ T.filter (needsInit ctx) = [])
    (hmem : (⟨StrataGenerators.Stmt.initChain
        ((StrataGenerators.Stmt.substSig σ s.M).filter (needsInit ctx)
          ++ T.filter (needsInit ctx))
        ++ [Statement.call s.pname (callTyArgs s.typeArgs σ)
              (StrataGenerators.Stmt.mkArgs s.M T exprs mask) default],
      C, StrataGenerators.Stmt.insertAllCtx ctx
        ((StrataGenerators.Stmt.substSig σ s.M).filter (needsInit ctx)
          ++ T.filter (needsInit ctx))⟩ : GenStmtResult) ∈ S) :
    (⟨[Statement.call pname tyArgs callArgs default], C, ctx⟩ : GenStmtResult) ∈ S := by
  subst hpname hargs htyArgs
  rw [hEmpty] at hmem
  simpa only [StrataGenerators.Stmt.initChain, StrataGenerators.Stmt.insertAllCtx,
    List.map_nil, List.foldl_nil, List.nil_append] using hmem

/-- **Completeness of a call at its recipe.** A well-typed call whose arguments are the recipe of
    `genCallStmt` (`CallLeaf`) is in the support of `genStmt` at the size of its recipe, with the
    output scope unchanged. -/
theorem callLeaf_complete (P : Program) (imm : List (Identifier Unit)) (procs : ProcSigCtx)
    (C : LContext CoreLParams) (ts : TypeScopes) (L : List String) (ts' : TypeScopes)
    (ctx : VarCtx) (n : Nat) (pname : String) (tyArgs : Option (List LTy))
    (callArgs : List (CallArg Expression))
    (hwt : CmdExtWellTyped C P ts (CmdExt.call pname tyArgs callArgs default) ts')
    (hΓ : Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types)
    (hleaf : CallLeaf (octx := octx) (tvars := tvars) (pctx := pctx) imm procs C.knownTypes ctx n
      pname tyArgs callArgs) :
    (⟨[Statement.call pname tyArgs callArgs default], C, ctx⟩ : GenStmtResult) ∈
      SPMF.support (genStmt (G := SPMF) octx tvars imm procs L C ctx pctx n maxStmtSeqLen) := by
  obtain ⟨s, σvals, exprs, mask, hsmem, hpname, hargs, htyArgs, hMusable, hσvals, hForall⟩ :=
    hleaf
  obtain ⟨hNodup, hEmpty, hgen, hMnotFn⟩ := call_recipe_guards (σ := s.typeArgs.zip σvals) hwt hΓ
    hargs
  -- No out target has to be declared, so the generator's names to avoid change no target.
  have hT := outTargets_eq_of_reused imm ctx
    (StrataGenerators.Stmt.substSig (s.typeArgs.zip σvals) s.O) (functionNames C)
    (List.append_eq_nil_iff.mp hEmpty).2
  have hmem := genCallStmt_mem_complete (octx := octx) (tvars := tvars) (pctx := pctx)
    (immutableVars := imm) procs C ctx n s hsmem σvals hσvals exprs mask hMusable
    (by rw [hT]; exact hNodup) hMnotFn hForall hgen
  rw [hT] at hmem
  exact mem_of_bare_call hpname hargs htyArgs hEmpty
    (genCallStmt_mem procs C ctx n _ hmem)

/-- **Completeness of `genStmt` / `genStmtChain`, indexed by the typing derivation, for a call
    condition `Leaf`.** Every well-typed statement in generator shape (`InGenShape`), satisfying the
    alphabet kernel (`AlphabetOk` at some size `n`), the expression reachability (`ExprOk`) and a
    call condition `Leaf` at each call, is in `genStmt`'s support at the exact statement, when every
    call that meets `Leaf` at a size is in `genStmt`'s support at that size (`hleaf`). The predicate
    `fns` holds of each function name of the context, and `hleaf` may rely on that. The output
    scope (through `procToTCtx`) is equivalent to the output scopes of the typing, for any list
    `imm` of immutable variables under the write condition `WritesOk imm`. The statement also meets
    `StatementNamesWF`. -/
theorem spec_complete_at_with (P : Program) (imm : List (Identifier Unit)) (procs : ProcSigCtx)
    (fns : String → Prop) (Leaf : CallLeafPred)
    (hleaf : ∀ (C : LContext CoreLParams) (ts : TypeScopes) (L : List String) (ts' : TypeScopes)
      (ctx : VarCtx) (n : Nat) (pname : String) (tyArgs : Option (List LTy))
      (callArgs : List (CallArg Expression)),
      (∀ x, x ∈ C.functions → fns x) →
      CmdExtWellTyped C P ts (CmdExt.call pname tyArgs callArgs default) ts' →
      Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types →
      Leaf C.knownTypes ctx n pname tyArgs callArgs →
      (⟨[Statement.call pname tyArgs callArgs default], C, ctx⟩ : GenStmtResult) ∈
        SPMF.support (genStmt (G := SPMF) octx tvars imm procs L C ctx pctx n maxStmtSeqLen))
    (C : LContext CoreLParams) (ts : TypeScopes) (labels : List String)
    (s : Statement) (C' : LContext CoreLParams) (ts' : TypeScopes)
    (h : StatementWellTyped P C ts labels s C' ts') :
    ∀ (ctx : VarCtx) (n : Nat),
      Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types →
      InGenShape s → WritesOk imm s → AlphabetOk tvars maxStmtSeqLen n s →
      CallOkWith Leaf C.knownTypes ctx n s →
      ExprOk (octx := octx) (tvars := tvars) (pctx := pctx) ctx n s →
      StatementNamesWF P (fun x => x ∈ C.functions) s → (∀ x, x ∈ C.functions → fns x) →
      ∃ ctx', Strata.Util.HMaps.Equiv ts' (procToTCtx ctx').types ∧
        ctx' = stepCtx ctx s ∧
        (⟨[s], C', ctx'⟩ : GenStmtResult) ∈
          SPMF.support (genStmt (G := SPMF) octx tvars imm procs labels C ctx pctx n maxStmtSeqLen) := by
  induction h using StatementWellTyped.rec (motive_2 := fun C ts L ss C' ts' _ =>
    ∀ (ctx : VarCtx) (n : Nat),
      Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types →
      InGenShapeList ss → WritesOkList imm ss → AlphabetOkList tvars maxStmtSeqLen n ss →
      CallOkWithList Leaf C.knownTypes ctx n ss →
      ExprOkList (octx := octx) (tvars := tvars) (pctx := pctx) ctx n ss →
      StatementsNamesWF P (fun x => x ∈ C.functions) ss → (∀ x, x ∈ C.functions → fns x) →
      ∃ ctx', Strata.Util.HMaps.Equiv ts' (procToTCtx ctx').types ∧
        ctx' = stepCtxList ctx ss ∧
        ((ss, C', ctx') : List Statement × LContext CoreLParams × VarCtx) ∈
          SPMF.support
            (genStmtChain (G := SPMF) octx tvars imm procs L C ctx pctx n ss.length maxStmtSeqLen)) with
  | cmd C ts L c ts' hc =>
    intro ctx n hΓ hnf hwr hok hcall hexpr hnm hfn
    have hc0 := hc
    cases hc with
    | cmd c2 _ hcmd =>
      obtain ⟨ctx', hctx', hstep, hmem⟩ :=
        genCmdStmt_complete_spec imm procs L C ctx n ts ts' c2 hΓ hcmd hnf hwr hok
          (by simpa [ExprOk] using hexpr) hnm
      exact ⟨ctx', hctx', hstep, hmem⟩
    | call pname tyArgs callArgs proc md σ _ hfind hwf hlhs hin hout _ _ hequiv2 =>
      -- Shape gives `md = default`, and `hleaf` gives the membership of the call.
      have hmdc : md = default := hnf
      subst hmdc
      exact ⟨ctx, hequiv2.trans hΓ, rfl,
        hleaf C ts L _ ctx n pname tyArgs callArgs hfn hc0 hΓ hcall⟩
  | exit C ts L label md ts' hmem hequiv =>
    intro ctx n hΓ hnf hwr hok hcall hexpr hnm hfn
    have hmdc : md = default := hnf
    subst hmdc
    refine ⟨ctx, hequiv.trans hΓ, rfl, ?_⟩
    refine genExitStmt_mem procs C ctx n _ ?_
    cases L with
    | nil => exact absurd hmem (by simp)
    | cons hd tl =>
      rw [SPMF.mem_support_iff_may]; unfold genExitStmt; walk
      exact ⟨label, hmem, rfl⟩
  | typeDecl C C' Γ L tc md Δ _ hoktc hequiv =>
    intro ctx n hΓ hnf hwr hok hcall hexpr hnm hfn
    have hmdc : md = default := hnf
    subst hmdc
    obtain ⟨hlocal, hname_tc, hlen, hparams⟩ := hok
    refine ⟨ctx, hequiv.trans hΓ, rfl, ?_⟩
    refine genTypeDeclStmt_mem procs C ctx n _ ?_
    rw [SPMF.mem_support_iff_may, genTypeDeclStmt]
    walk [(mem_law (genTypeConstructor_complete n tc hlocal hname_tc hlen hparams)).obs]
    refine ⟨_, rfl, ?_⟩
    rw [hoktc]
  | block C ts Cb tsb L label body md ts' hlabel hbody hequiv ihbody =>
    intro ctx n hΓ hnf hwr hok hcall hexpr hnm hfn
    cases n with
    | zero => exact absurd hok (by simp [AlphabetOk])
    | succ m =>
      obtain ⟨hlabelname, hlen, hokbody⟩ := hok
      obtain ⟨hmdc, hnfbody⟩ := hnf
      subst hmdc
      obtain ⟨ctxb, hctxb, _, hbodymem⟩ := ihbody ctx m hΓ hnfbody hwr hokbody hcall hexpr hnm hfn
      refine ⟨ctx, hequiv.trans hΓ, rfl, ?_⟩
      exact block_mem procs C ctx m label body Cb ctxb body.length hlen hbodymem
        (genFreshLabel_complete L label hlabelname hlabel)
  | ite_det C ts Ct tst Ce tse L cond thenb elseb md ts' _ hthen helse hequiv iht ihe =>
    intro ctx n hΓ hnf hwr hok hcall hexpr hnm hfn
    cases n with
    | zero => exact absurd hok (by simp [AlphabetOk])
    | succ m =>
      obtain ⟨htlen, helen, hokt, hoke⟩ := hok
      obtain ⟨hmdc, hnft, hnfe⟩ := hnf
      subst hmdc
      obtain ⟨hcallt, hcalle⟩ := hcall
      obtain ⟨hwrt, hwre⟩ := hwr
      obtain ⟨ctxt, hctxt, _, htmem⟩ := iht ctx m hΓ hnft hwrt hokt hcallt hexpr.2.1 hnm.1 hfn
      obtain ⟨ctxe, hctxe, _, hemem⟩ := ihe ctx m hΓ hnfe hwre hoke hcalle hexpr.2.2 hnm.2 hfn
      refine ⟨ctx, hequiv.trans hΓ, rfl, ?_⟩
      exact ite_det_mem procs C ctx m cond thenb elseb Ct ctxt Ce ctxe thenb.length elseb.length
        htlen helen (hexpr.1 cond rfl) htmem hemem
  | ite_nondet C ts Ct tst Ce tse L thenb elseb md ts' hthen helse hequiv iht ihe =>
    intro ctx n hΓ hnf hwr hok hcall hexpr hnm hfn
    cases n with
    | zero => exact absurd hok (by simp [AlphabetOk])
    | succ m =>
      obtain ⟨htlen, helen, hokt, hoke⟩ := hok
      obtain ⟨hmdc, hnft, hnfe⟩ := hnf
      subst hmdc
      obtain ⟨hcallt, hcalle⟩ := hcall
      obtain ⟨hwrt, hwre⟩ := hwr
      obtain ⟨ctxt, hctxt, _, htmem⟩ := iht ctx m hΓ hnft hwrt hokt hcallt hexpr.2.1 hnm.1 hfn
      obtain ⟨ctxe, hctxe, _, hemem⟩ := ihe ctx m hΓ hnfe hwre hoke hcalle hexpr.2.2 hnm.2 hfn
      refine ⟨ctx, hequiv.trans hΓ, rfl, ?_⟩
      exact ite_nondet_mem procs C ctx m thenb elseb Ct ctxt Ce ctxe thenb.length elseb.length
        htlen helen htmem hemem
  | loop C ts Cb tsb L guard measure invs body md ts' _ _ _ hbody hequiv ihbody =>
    intro ctx n hΓ hnf hwr hok hcall hexpr hnm hfn
    cases n with
    | zero => exact absurd hok (by simp [AlphabetOk])
    | succ mm =>
      obtain ⟨hinvlen, hinvname, hblen, hokbody⟩ := hok
      obtain ⟨hmdc, hnfbody⟩ := hnf
      subst hmdc
      obtain ⟨ctxb, hctxb, _, hbodymem⟩ :=
        ihbody ctx mm hΓ hnfbody hwr hokbody hcall hexpr.2.2.2 hnm hfn
      refine ⟨ctx, hequiv.trans hΓ, rfl, ?_⟩
      refine loop_mem procs C ctx mm guard measure invs body Cb ctxb body.length hblen
        ?_ ?_ ?_ hbodymem
      · exact genCondOrNondet_complete (mm+1) ctx guard hexpr.1
      · exact genOptMeasure_complete (mm+1) ctx measure hexpr.2.1
      · exact genInvariants_complete _ (mm+1) ctx invs hinvlen
          (fun p hp => ⟨hinvname p hp, hexpr.2.2.1 p hp⟩)
  | nil C ts L ts' hequiv =>
    rename_i ctx n hΓ _ _ _ _ _ _ _
    exact ⟨ctx, hequiv.trans hΓ, rfl, genStmtChain_nil_mem procs C ctx n⟩
  | cons C C1 C2 ts ts1 ts2 L s ss hs hss ihs ihss =>
    rename_i ctx n hΓ hnf hwr hok hcall hexpr hnm hfn
    obtain ⟨hnfs, hnfss⟩ := hnf
    obtain ⟨hwrs, hwrss⟩ := hwr
    obtain ⟨hoks, hokss⟩ := hok
    obtain ⟨hcalls, hcallss⟩ := hcall
    -- The head produces `[s]` at scope `ctx1 = stepCtx ctx s` (pinned by `ihs`); the
    -- tail continues from there, so its threaded `CallOkWithList`/scope line up exactly.
    obtain ⟨ctx1, hctx1, hstep1, hsmem⟩ := ihs ctx n hΓ hnfs hwrs hoks hcalls hexpr.1 hnm.1 hfn
    subst hstep1
    have hcallss' : CallOkWithList Leaf C1.knownTypes (stepCtx ctx s) n ss := by
      rw [stepKt_of_wellTyped hs]
      exact hcallss
    have hfn' : ∀ x, x ∈ C1.functions → fns x := by
      intro x hx
      rw [statementWellTyped_functions_eq hs] at hx
      exact hfn x hx
    obtain ⟨ctx2, hctx2, hstep2, hssmem⟩ :=
      ihss (stepCtx ctx s) n hctx1 hnfss hwrss hokss hcallss' hexpr.2
        (statementsNamesWF_tail hs hnm) hfn'
    refine ⟨ctx2, hctx2, ?_, ?_⟩
    · show ctx2 = stepCtxList ctx (s :: ss); rw [hstep2]; rfl
    · have hcons := genStmtChain_cons_mem procs C ctx n ss.length ⟨[s], C1, stepCtx ctx s⟩ ss C2
        ctx2 hsmem hssmem
      simpa using hcons

/-- **Completeness of `genStmt` / `genStmtChain`, indexed by the typing derivation.**
    Every well-typed statement in generator shape (`InGenShape`), satisfying the
    alphabet kernel (`AlphabetOk` at some size `n`), the call recipe (`CallOk`) and expression
    reachability (`ExprOk`), is in `genStmt`'s support at the exact statement, with an output
    scope (through `procToTCtx`) equivalent to the output scopes of the typing, for any list `imm`
    of immutable variables under the write condition `WritesOk imm`. The statement also meets
    `StatementNamesWF`: it declares no variable named like a function of the context and no local
    type named like a declaration of `P`, as `ProgramNamesWF` requires. -/
theorem spec_complete_at (P : Program) (imm : List (Identifier Unit)) (procs : ProcSigCtx)
    (C : LContext CoreLParams) (ts : TypeScopes) (labels : List String)
    (s : Statement) (C' : LContext CoreLParams) (ts' : TypeScopes)
    (h : StatementWellTyped P C ts labels s C' ts') :
    ∀ (ctx : VarCtx) (n : Nat),
      Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types →
      InGenShape s → WritesOk imm s → AlphabetOk tvars maxStmtSeqLen n s →
      CallOk (octx := octx) (tvars := tvars) (pctx := pctx) imm procs C.knownTypes ctx n s →
      ExprOk (octx := octx) (tvars := tvars) (pctx := pctx) ctx n s →
      StatementNamesWF P (fun x => x ∈ C.functions) s →
      ∃ ctx', Strata.Util.HMaps.Equiv ts' (procToTCtx ctx').types ∧
        ctx' = stepCtx ctx s ∧
        (⟨[s], C', ctx'⟩ : GenStmtResult) ∈
          SPMF.support
            (genStmt (G := SPMF) octx tvars imm procs labels C ctx pctx n maxStmtSeqLen) :=
  fun ctx n hΓ hnf hwr hok hcall hexpr hnm =>
    spec_complete_at_with P imm procs (fun _ => True) _
      (fun C ts L ts' ctx n pname tyArgs callArgs _ hwt hΓ hleaf =>
        callLeaf_complete P imm procs C ts L ts' ctx n pname tyArgs callArgs hwt hΓ hleaf)
      C ts labels s C' ts' h ctx n hΓ hnf hwr hok hcall hexpr hnm (fun _ _ => trivial)

end StrataGenerators.Stmt.SpecComplete
