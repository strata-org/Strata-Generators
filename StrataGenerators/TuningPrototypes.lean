/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All rights reserved.
Released under the Apache-2.0 or MIT license (see LICENSE-APACHE / LICENSE-MIT).
-/
import StrataGenerators.FunctionHasTypeAGen
import StrataGenerators.StmtHasTypeAGen
import StrataGenerators.ProcedureHasTypeAGen
import StrataGenerators.TuningProfiles
import StrataGenerators.GenSupport
import StrataGenerators.TuningSupport
import Basalt.Tuning.Attr

open Lambda RandomChoice Core Imperative
open StrataGenerators.Stmt
open StrataGenerators.TuningProfiles

/-!
# The shipping generators, tuned

This file makes every generator that the test suite draws from tunable, and proves one theorem per
generator that the conversion preserves behaviour. At `SPMF` the tuned generator is **equal** to
the untuned one for every `θ` at the same body-length cap, so every soundness and completeness result
about the original applies to every tuning of it at that cap. The tuned statement entry points take
the cap `TuningProfiles.maxStmtSeqLenFor θ` by default, which is shorter than the default cap for a
profile with heavy nesting. Such a profile does not reach the longer nested bodies.
`StrataGenerators.TuningProfiles` holds the weights themselves, which `θ` to use for which family of
properties, and the measurements behind them. This file is the guarantee that no choice made there
can cost coverage.

* **§1 `PrecondElim`: the shape of a precondition, with no edit to the source.**
  `StrataGenerators.TuningProfiles` tags `genPrecondition` rather than its definition site does. The
  attribute rewrites the elaborated body, so a tag need not sit at the definition site. The site it
  finds is `genPrecondition`'s existing 3 to 1 split between a clause that mentions an input and a
  plain `.bool` draw, and `genPrecondition.tuned θ` moves that ratio at run time.

* **§2 `LoopElim`: the real statement generator.** `StrataGenerators.Stmt.genStmt` carries the tag at
  its definition site, and `genStmt_mutual_tuned_eq` proves θ-invariance for the *whole mutual block*.
  So `loop` is flat index 10 of a real knob rather than of a mirror. The tag needs every
  `frequency` branch list written inline with positive literal weights, as in `genCmd` and
  `genLExprBase`. So `exit` and `call` test for a label or a callee inside the branch and fall back
  to `genCmdStmt`, which branch 0 already offers: the fallback adds nothing to `genStmt`'s support,
  and a pruned branch's share goes to `cmd`.

* **§3 The rest.** `genCmd`, `genLMonoTy` and `genLExprBase` carry the same θ-invariance guarantee.
  `genLExprBase` has 86 branch weights across eleven per-type sites. The three cover one recursion
  form each: no recursion, `Nat.brecOn`, and `Nat.brecOn` under a wide match.
-/

namespace TuningPrototypes

variable {maxNumArgs : Nat}

open Strata.DL.Util (FuncPrecondition)

-- ══════════════════════════════════════════════════════════════════════════
-- 1. PrecondElim: tuning the shipping generator in place
-- ══════════════════════════════════════════════════════════════════════════

/-! `genPrecondition` already contains a `frequency`. It prefers a precondition that mentions an
input over a plain `.bool` draw, at 3 to 1.
`StrataGenerators.TuningProfiles` tags it from a different module, with no edit to its source, and that
makes the ratio a runtime knob. -/

/-- One site of arity 2, with no recursive call. The two branches are the one that mentions an input
    and the `.bool` one. -/
example : genPrecondition.sites = #[⟨`genPrecondition.site0, 0, 2, #[0, 0]⟩] := rfl

/-- The defaults are the 3 to 1 split as the source writes it. -/
example : genPrecondition.defaults = ⟨#[(3, 0), (1, 0)]⟩ := rfl

/-- Two `Tuning`s for the clause-shape site. The first is the source's 3 to 1. The second is 10 to 1,
    which all but forces every generated precondition to mention an input. Both keep the full
    support. -/
def precondDefault : Tuning := genPrecondition.defaults
def precondInputHeavy : Tuning := ⟨#[(10, 0), (1, 0)]⟩

/-- **The conversion preserves behaviour.** For every `θ`, the tuned precondition generator is *the
    same* `Set`-valued generator as the shipping one.

    `genPrecondition`'s site sits inside a `do` block, under a `dite` that binds the proof of
    `inputs.toList ≠ []`. The branch mentions that bound proof, so `rw` cannot rewrite the site in
    place. The support congruences of `StrataGenerators.TuningSupport` walk out through the
    `optionGen`, the `bind` and the `dite` until the site is at the head, and
    `SPMF.support_frequency_congr_weights` closes it. The `inputs.toList = []` case has no site at all,
    so it closes by reflexivity. -/
theorem genPrecondition_tuned_support_eq (θ : Tuning) (octx : OpCtx)
    (inputs : ListMap (Identifier Unit) LMonoTy) (tvars : List TyIdentifier) (depth : Nat)
    (pctx : PolyOpCtx) (ambient : FVarCtx) (maxPolyArity : Nat) :
    SPMF.support
        (genPrecondition.tuned (G := SPMF) θ octx inputs tvars depth pctx ambient maxPolyArity)
      = SPMF.support
        (genPrecondition (G := SPMF) octx inputs tvars depth pctx ambient maxPolyArity) := by
  unfold genPrecondition genPrecondition.tuned
  refine SPMF.support_bind_congr ?_ (fun _ => rfl)
  refine SPMF.support_dite_congr (fun hne => ?_) (fun _ => rfl)
  apply SPMF.support_frequency_congr_weights
  · rfl
  all_goals simp [Tuning.weight_pos]

/-- Any soundness-and-completeness fact transfers without knowing what the predicate is. -/
example (θ : Tuning) (octx : OpCtx) (inputs : ListMap (Identifier Unit) LMonoTy)
    (tvars : List TyIdentifier) (depth : Nat) (pctx : PolyOpCtx) (ambient : FVarCtx)
    (maxPolyArity : Nat) (P : FuncPrecondition LExpr' ExprSourceLoc → Prop)
    (h : IsSoundAndComplete
      (genPrecondition (G := SPMF) octx inputs tvars depth pctx ambient maxPolyArity) P) :
    IsSoundAndComplete
      (genPrecondition.tuned (G := SPMF) θ octx inputs tvars depth pctx ambient maxPolyArity) P :=
  IsSoundAndComplete.of_support_eq (genPrecondition_tuned_support_eq ..) h

-- ══════════════════════════════════════════════════════════════════════════
-- 2. LoopElim: the real statement generator
-- ══════════════════════════════════════════════════════════════════════════

/-! `StrataGenerators.Stmt.genStmt` carries the tag at its definition site, and
`StrataGenerators.TuningProfiles` also tags the block's shared auxiliary `genStmt._mutual`. Both are
needed, and the difference between them is the whole story of how tuning composes. -/

/-- The relation the block's two members share: equality of supports. It has to be stated by cases on
    the `PSum`, because the shared auxiliary's result type is a `PSum.casesOn` and the two members
    return different types. -/
@[reducible] private def SuppEq :
    ∀ x : (_ : List String) ×' (_ : VarCtx) ×' Nat ⊕'
           (_ : List String) ×' (_ : VarCtx) ×' (_ : Nat) ×' Nat,
      (PSum.casesOn x (fun _ => SPMF GenStmtResult)
        (fun _ => SPMF (List Statement × VarCtx))) →
      (PSum.casesOn x (fun _ => SPMF GenStmtResult)
        (fun _ => SPMF (List Statement × VarCtx))) → Prop
  | .inl _ => fun a b => SPMF.support a = SPMF.support b
  | .inr _ => fun a b => SPMF.support a = SPMF.support b

/-- **The conversion preserves behaviour, for the whole mutual block.** For every `θ`, the tuned
    statement generator reaches exactly the statements the shipping one reaches. The soundness and
    completeness results for statements therefore transfer to every tuning, and no profile can make a
    statement shape unreachable.

    `delta` exposes both sides as one `WellFounded.fix` — `@[tunable]` never re-runs the equation
    compiler, so the accessibility proof is shared — over step functions that differ only in their
    `frequency` weights. `StrataGenerators.wellFounded_fix_rel` then hands the recursive calls' support
    equation to the step, and `support_congr` walks each body down to its sites. The sites are the
    `size = 0` list and the `size + 1` list; the `PSum.inr` member, `genStmtChain`, has no site of its
    own. -/
theorem genStmt_mutual_tuned_support_eq (θ : Tuning) (octx : OpCtx) (tvars : List TyIdentifier)
    (immutableVars : List (Identifier Unit)) (procs : ProcSigCtx) (C : LContext CoreLParams)
    (pctx : PolyOpCtx) (maxStmtSeqLen maxPolyArity : Nat) :
    ∀ x, SuppEq x
      (genStmt._mutual.tuned (G := SPMF) θ octx tvars immutableVars procs C pctx maxStmtSeqLen
        maxPolyArity x)
      (genStmt._mutual (G := SPMF) octx tvars immutableVars procs C pctx maxStmtSeqLen
        maxPolyArity x) := by
  delta StrataGenerators.Stmt.genStmt._mutual StrataGenerators.Stmt.genStmt._mutual.tuned
  apply StrataGenerators.wellFounded_fix_rel
  intro x g g' hgg'
  -- Specialise the bundle at each `PSum` constructor. `SuppEq` matches on that constructor, so a
  -- hypothesis stated at `.inl`/`.inr` reduces to a plain support equation and unifies against the
  -- recursive calls in the body; `hgg'` at an unknown index does not.
  have hInl : ∀ y hy, SPMF.support (g (.inl y) hy) = SPMF.support (g' (.inl y) hy) :=
    fun y hy => hgg' (.inl y) hy
  have hInr : ∀ y hy, SPMF.support (g (.inr y) hy) = SPMF.support (g' (.inr y) hy) :=
    fun y hy => hgg' (.inr y) hy
  cases x with
  | inl a =>
    obtain ⟨labels, ctx, n⟩ := a
    show SPMF.support _ = SPMF.support _
    dsimp only
    cases n with
    | zero => support_congr [hInl, hInr]
    | succ size => support_congr [hInl, hInr]
  | inr a =>
    obtain ⟨labels, ctx, size, len⟩ := a
    show SPMF.support _ = SPMF.support _
    dsimp only
    cases len with
    | zero => support_congr [hInl, hInr]
    | succ len => support_congr [hInl, hInr]

/-! Well-founded recursion makes `genStmt` and `genStmtChain` irreducible. The two corollaries below
need to see each one as a projection of the shared auxiliary, so they need an `unseal`. -/
unseal StrataGenerators.Stmt.genStmt StrataGenerators.Stmt.genStmtChain

/-- At every `θ`, the tuned single-statement generator reaches what `genStmt` reaches. This reads the
    block's fact off one projection. -/
theorem genStmt_tuned_support_eq (θ : Tuning) (octx : OpCtx) (tvars : List TyIdentifier)
    (immutableVars : List (Identifier Unit)) (procs : ProcSigCtx) (labels : List String)
    (C : LContext CoreLParams) (ctx : VarCtx) (pctx : PolyOpCtx)
    (size maxStmtSeqLen maxPolyArity : Nat) :
    SPMF.support
        (genStmtT (G := SPMF) θ octx tvars immutableVars procs labels C ctx pctx size maxStmtSeqLen
          maxPolyArity)
      = SPMF.support
        (genStmt (G := SPMF) octx tvars immutableVars procs labels C ctx pctx size maxStmtSeqLen
          maxPolyArity) :=
  genStmt_mutual_tuned_support_eq θ octx tvars immutableVars procs C pctx maxStmtSeqLen
    maxPolyArity (.inl ⟨labels, ctx, size⟩)

/-- At every `θ`, the tuned statement chain reaches what `genStmtChain` reaches. This is the generator
    the statement family's harness draws from. -/
theorem genStmtChain_tuned_support_eq (θ : Tuning) (octx : OpCtx)
    (tvars : List TyIdentifier) (immutableVars : List (Identifier Unit)) (procs : ProcSigCtx)
    (labels : List String) (C : LContext CoreLParams) (ctx : VarCtx) (pctx : PolyOpCtx)
    (size len maxStmtSeqLen maxPolyArity : Nat) :
    SPMF.support
        (genStmtChainT (G := SPMF) θ octx tvars immutableVars procs labels C ctx pctx size len
          maxStmtSeqLen maxPolyArity)
      = SPMF.support
        (genStmtChain (G := SPMF) octx tvars immutableVars procs labels C ctx pctx size len
          maxStmtSeqLen maxPolyArity) :=
  genStmt_mutual_tuned_support_eq θ octx tvars immutableVars procs C pctx maxStmtSeqLen
    maxPolyArity (.inr ⟨labels, ctx, size, len⟩)

/-- At every `θ`, the tuned statement-list generator reaches what `genProgramStmts` reaches. -/
theorem genProgramStmtsT_tuned_support_eq (θ : Tuning) (octx : OpCtx)
    (tvars : List TyIdentifier) (size len : Nat) (pctx : PolyOpCtx)
    (maxStmtSeqLen maxPolyArity : Nat) :
    SPMF.support
        (genProgramStmtsT (G := SPMF) θ octx tvars size len pctx maxStmtSeqLen maxPolyArity)
      = SPMF.support
        (genProgramStmts (G := SPMF) octx tvars size len pctx maxStmtSeqLen maxPolyArity) :=
  genStmtChain_tuned_support_eq ..

/-- `genProcedureWith` reaches the same procedures from two body generators that reach the same
    bodies. -/
theorem genProcedureWith_support_congr
    {f g : List TyIdentifier → List (Identifier Unit) → LContext CoreLParams → VarCtx →
      SPMF (List Statement × VarCtx)}
    (h : ∀ tv imm C' ctx, SPMF.support (f tv imm C' ctx) = SPMF.support (g tv imm C' ctx))
    (octx : OpCtx) (C : LContext CoreLParams) (size : Nat) (pctx : PolyOpCtx)
    (maxPolyArity : Nat) :
    SPMF.support (StrataGenerators.Procedure.genProcedureWith f octx C size pctx maxPolyArity)
      = SPMF.support
        (StrataGenerators.Procedure.genProcedureWith g octx C size pctx maxPolyArity) := by
  unfold StrataGenerators.Procedure.genProcedureWith
  repeat' first
    | refine SPMF.support_bind_congr (h ..) (fun _ => ?_)
    | refine SPMF.support_bind_congr rfl (fun _ => ?_)
    | rfl

/-- At every `θ`, the tuned procedure generator is `genProcedure`. `genProcedureT` differs from the
    shipping generator only in which statement-chain generator it calls, so the block's θ-invariance is
    the whole proof. This is why the `proc:` profiles, which aim at the three transform passes, have no
    consequence for the soundness and completeness of `genProcedure`. -/
theorem genProcedureT_tuned_support_eq (θ : Tuning) (octx : OpCtx) (procs : ProcSigCtx)
    (C : LContext CoreLParams) (Γ : TContext Unit) (size len : Nat) (pctx : PolyOpCtx)
    (maxStmtSeqLen maxPolyArity : Nat) :
    SPMF.support
        (genProcedureT (G := SPMF) θ octx procs C Γ size len pctx maxStmtSeqLen maxPolyArity)
      = SPMF.support
        (StrataGenerators.Procedure.genProcedure (G := SPMF) octx procs C Γ size len pctx
          maxStmtSeqLen maxPolyArity) := by
  unfold genProcedureT StrataGenerators.Procedure.genProcedure
  exact genProcedureWith_support_congr (fun _ _ _ _ => SPMF.support_bind_congr rfl fun _ => by
    split; exact genStmtChain_tuned_support_eq ..) ..

-- ══════════════════════════════════════════════════════════════════════════
-- 3. The command, type and expression generators
-- ══════════════════════════════════════════════════════════════════════════

/-- At every `θ`, the tuned command generator is `genCmd`. `genCmd` is not recursive, so this uses the
    site-under-`bind` shape of `StrataGenerators.TuningSupport`, with one addition. Its two sites sit in the two branches of a
    `dite`, and the `set` branches *use* that `dite`'s proof, so the proof splits on the condition first.
    §1 does the same for `genPrecondition`. -/
theorem genCmd_tuned_support_eq (θ : Tuning) (octx : OpCtx) (tvars : List TyIdentifier)
    (immutableVars : List (Identifier Unit)) (ctx : VarCtx) (depth : Nat) (pctx : PolyOpCtx)
    (avoid : List String) (kt : Lambda.KnownTypes) (maxPolyArity : Nat) :
    SPMF.support
        (genCmd.tuned (G := SPMF) θ octx tvars immutableVars ctx depth pctx avoid kt maxPolyArity)
      = SPMF.support
        (genCmd (G := SPMF) octx tvars immutableVars ctx depth pctx avoid kt maxPolyArity) := by
  unfold genCmd genCmd.tuned
  by_cases h : (ctx.writable immutableVars).length > 0
  · simp only [dite_eq_left h]
    apply SPMF.support_frequency_congr_weights
    · rfl
    all_goals simp [Tuning.weight_pos]
  · simp only [dite_eq_right h]
    apply SPMF.support_frequency_congr_weights
    · rfl
    all_goals simp [Tuning.weight_pos]

/-- At every `θ`, the tuned command *chain* is `genCmds`, for any chain length. Proved by induction on
    the length. -/
theorem genCmdsT_tuned_support_eq (θ : Tuning) (octx : OpCtx) (tvars : List TyIdentifier)
    (immutableVars : List (Identifier Unit)) (depth : Nat) (avoid : List String)
    (kt : Lambda.KnownTypes) (maxPolyArity : Nat) :
    ∀ (n : Nat) (ctx : VarCtx),
      SPMF.support
          (genCmdsT (G := SPMF) θ octx tvars immutableVars ctx depth n avoid kt maxPolyArity)
        = SPMF.support
          (genCmds (G := SPMF) octx tvars immutableVars ctx depth n avoid kt maxPolyArity) := by
  intro n
  induction n with
  | zero => intro ctx; rfl
  | succ n ih =>
    intro ctx
    exact SPMF.support_bind_congr (genCmd_tuned_support_eq ..)
      (fun _ => SPMF.support_bind_congr (ih _) (fun _ => rfl))

/-- At every `θ`, the tuned type generator is `genLMonoTy`. Both of its sites are the same 9 to 1 split
    between a base type and a compound type, once with type variables in scope and once without.

    `genLMonoTy` recurses structurally on its depth, so this is an induction on that depth: `delta`
    plus `dsimp only` reduces the tuned copy's `Nat.brecOn` at the successor, leaving the recursive
    occurrences definitionally equal to `genLMonoTy.tuned θ tvars k`, which the induction hypothesis
    closes. The `0` arm is a two-branch `oneOf` and carries no weight, so it closes by `rfl`. -/
theorem genLMonoTy_tuned_support_eq (θ : Tuning) (tvars : List TyIdentifier) :
    ∀ n, SPMF.support (genLMonoTy.tuned (G := SPMF) θ tvars n)
      = SPMF.support (genLMonoTy (G := SPMF) tvars n) := by
  intro n
  induction n with
  | zero =>
    -- The depth-0 arm is a `pick` and carries no weight, so the two generators are equal there.
    rfl
  | succ k ih =>
    -- `eq_def` unfolds the shipping generator; the tuned copy has no equation lemmas, so `delta`
    -- plus `dsimp only` reduces its `Nat.brecOn` at the successor. The recursive occurrences come
    -- out as the raw `Nat.rec` term, which is *definitionally* `genLMonoTy.tuned θ tvars k`, so the
    -- induction hypothesis still applies through `exact`.
    rw [genLMonoTy.eq_def]
    delta genLMonoTy.tuned
    dsimp only
    have hcompound : ∀ (gs gs' : List (Unit → SPMF LMonoTy)) (hne : gs ≠ []) (hne' : gs' ≠ []),
        List.Forall₂ (fun g g' => SPMF.support (g ()) = SPMF.support (g' ())) gs gs' →
        SPMF.support (oneOf gs hne) = SPMF.support (oneOf gs' hne') :=
      fun _ _ _ _ hrel => SPMF.support_oneOf_congr _ _ hrel
    have harrow : ∀ f : LMonoTy → LMonoTy → LMonoTy,
        SPMF.support (do let τ₁ ← genLMonoTy.tuned (G := SPMF) θ tvars k
                         let τ₂ ← genLMonoTy.tuned (G := SPMF) θ tvars k
                         pure (f τ₁ τ₂))
          = SPMF.support (do let τ₁ ← genLMonoTy (G := SPMF) tvars k
                             let τ₂ ← genLMonoTy (G := SPMF) tvars k
                             pure (f τ₁ τ₂)) :=
      fun _ => SPMF.support_bind_congr ih (fun _ => SPMF.support_bind_congr ih (fun _ => rfl))
    have hseq : ∀ f : LMonoTy → LMonoTy,
        SPMF.support (do let τ ← genLMonoTy.tuned (G := SPMF) θ tvars k; pure (f τ))
          = SPMF.support (do let τ ← genLMonoTy (G := SPMF) tvars k; pure (f τ)) :=
      fun _ => SPMF.support_bind_congr ih (fun _ => rfl)
    -- Split the `dite` with a congruence rather than with `dite_eq_left`/`dite_eq_right`:
    -- rewriting the condition away would rewrite it inside the recursive occurrences too, and those
    -- have to stay definitionally `genLMonoTy.tuned θ tvars k` for `ih` to apply.
    refine SPMF.support_dite_congr (fun h => ?_) (fun h => ?_)
    · apply SPMF.support_frequency_congr_branches
      · simp [Tuning.weight_pos]
      · simp
      · refine List.Forall₂.cons rfl (List.Forall₂.cons ?_ List.Forall₂.nil)
        refine hcompound _ _ (by simp) (by simp) ?_
        exact List.Forall₂.cons (harrow LMonoTy.arrow)
          (List.Forall₂.cons (harrow LMonoTy.map)
            (List.Forall₂.cons (hseq LMonoTy.seq) (List.Forall₂.cons rfl .nil)))
    · apply SPMF.support_frequency_congr_branches
      · simp [Tuning.weight_pos]
      · simp
      · refine List.Forall₂.cons rfl (List.Forall₂.cons ?_ List.Forall₂.nil)
        refine hcompound _ _ (by simp) (by simp) ?_
        exact List.Forall₂.cons (harrow LMonoTy.arrow)
          (List.Forall₂.cons (harrow LMonoTy.map) (List.Forall₂.cons (hseq LMonoTy.seq) .nil))

/-! ### The two argument-generator wrappers that `support_congr` cannot walk into

`genAbs`, `genApp`, `genIte`, `genEq` and `genQuant` are `@[reducible]`, so the `support_congr` tactic
unfolds them and descends through their `bind`s on its own. `genIndir` and `genIndirPolyCore` are plain
`def`s, so it cannot, and a leaf that mentions one of them would fall through to the tactic's expensive
last resorts. These two lemmas are the leaves for those branches: each says that the generator's support
depends on its argument generator (and, for the polymorphic rule, its fallback) only through *their*
supports. -/

/-- The support of the monomorphic Indir rule depends on `genArg` only through its support: the rule
    draws one operator and then draws each argument with a `mapM` over `genArg`. -/
theorem support_genIndir_congr (octx : OpCtx) (τ : LMonoTy)
    {genArg genArg' : LMonoTy → SPMF LExpr'}
    (hArg : ∀ σ, (genArg σ).support = (genArg' σ).support)
    (h : (findOpsInCtx octx τ).length > 0) :
    (genIndir (G := SPMF) octx τ genArg h).support
      = (genIndir (G := SPMF) octx τ genArg' h).support := by
  unfold genIndir
  refine SPMF.support_bind_congr rfl (fun p => ?_)
  obtain ⟨name, argTys⟩ := p
  exact SPMF.support_bind_congr (SPMF.support_mapM_congr hArg argTys) (fun _ => rfl)

/-- The support of the polymorphic IndirPoly rule depends on `genArg` and on `fallback` only through
    their supports. The type-sampling prefix does not mention either, so it stays put. -/
theorem support_genIndirPolyCore_congr (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (bctx : BVarCtx) (τ : LMonoTy)
    {genArg genArg' : LMonoTy → SPMF LExpr'} {fallback fallback' : SPMF LExpr'}
    (hArg : ∀ σ, (genArg σ).support = (genArg' σ).support)
    (hfb : fallback.support = fallback'.support) (maxNumArgs : Nat) :
    (genIndirPolyCore (G := SPMF) fctx octx pctx bctx τ genArg fallback maxNumArgs).support
      = (genIndirPolyCore (G := SPMF) fctx octx pctx bctx τ genArg' fallback' maxNumArgs).support := by
  unfold genIndirPolyCore
  refine SPMF.support_bind_congr rfl (fun sampledTys => ?_)
  refine SPMF.support_dite_congr (fun hops => ?_) (fun _ => hfb)
  refine SPMF.support_bind_congr rfl (fun p => ?_)
  obtain ⟨functionName, argTys⟩ := p
  exact SPMF.support_bind_congr (SPMF.support_mapM_congr hArg argTys) (fun _ => rfl)

/-- The compound case at a string type has the same support for two branch choices and two
    argument generators when the choices give equal supports on branches of equal supports, and
    the argument generators have equal supports. -/
private theorem support_genStrCarrierNode_congr (fctx : FVarCtx) (octx : OpCtx)
    (pctx : PolyOpCtx) (tvars : List TyIdentifier) (bctx : BVarCtx) (n : Nat)
    (c : Strata.Str.Carrier) {ch ch' : StrNodeChoice SPMF} {genArg genArg' : LMonoTy → SPMF LExpr'}
    (hch : ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₀' b₁' b₂' b₃' b₄' b₅' b₆' b₇' : Unit → SPMF LExpr',
      (b₀ ()).support = (b₀' ()).support → (b₁ ()).support = (b₁' ()).support →
      (b₂ ()).support = (b₂' ()).support → (b₃ ()).support = (b₃' ()).support →
      (b₄ ()).support = (b₄' ()).support → (b₅ ()).support = (b₅' ()).support →
      (b₆ ()).support = (b₆' ()).support → (b₇ ()).support = (b₇' ()).support →
      (ch b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇).support = (ch' b₀' b₁' b₂' b₃' b₄' b₅' b₆' b₇').support)
    (hArg : ∀ σ, (genArg σ).support = (genArg' σ).support) :
    (genStrCarrierNode (G := SPMF) fctx octx pctx tvars bctx n c ch genArg maxNumArgs).support
      = (genStrCarrierNode (G := SPMF) fctx octx pctx tvars bctx n c ch' genArg'
          maxNumArgs).support := by
  unfold genStrCarrierNode
  refine hch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl ?app ?ite rfl rfl rfl ?indir ?indirPoly
  case app =>
    exact SPMF.support_bind_congr rfl (fun _ =>
      SPMF.support_bind_congr (hArg _) (fun _ =>
        SPMF.support_bind_congr (hArg _) (fun _ => rfl)))
  case ite =>
    exact SPMF.support_bind_congr (hArg _) (fun _ =>
      SPMF.support_bind_congr (hArg _) (fun _ =>
        SPMF.support_bind_congr (hArg _) (fun _ => rfl)))
  case indir =>
    exact SPMF.support_dite_congr
      (fun _ => support_genIndir_congr _ _ hArg _) (fun _ => hArg _)
  case indirPoly =>
    exact support_genIndirPolyCore_congr _ _ _ _ _ hArg (hArg _) maxNumArgs

/-- A type that is the string type of no carrier is named after none of the four string types
    other than `string`. -/
private theorem not_carrier_tcons {τ : LMonoTy} (h : ¬∃ c, τ = LMonoTy.strOf c) :
    (τ = LMonoTy.tcons "cpString" [] → False) ∧ (τ = LMonoTy.tcons "u16String" [] → False) ∧
      (τ = LMonoTy.tcons "u8String" [] → False) ∧ (τ = LMonoTy.tcons "u32String" [] → False) :=
  ⟨fun e => h ⟨.codePoints, e⟩, fun e => h ⟨.units, e⟩, fun e => h ⟨.bytes, e⟩,
    fun e => h ⟨.units32, e⟩⟩

/-! ### θ-invariance of `genLExprBase`, arm by arm

`@[tunable]` emits `.tuned` with `addDecl`, and it derives `.tuned.eq_def` only for a
`partial_fixpoint` body. `genLExprBase` recurses structurally, so `genLExprBase.tuned` has no equation
lemmas at all: unfolded, it is `(genLExprBase.match_1 … n τ arms) bundle`, a 30-arm matcher
*over-applied* to the `Nat.below` bundle that carries the recursive call. `dsimp only` will not reduce
that, `split` picks a `dite` from inside an arm instead of the match, and `split at` fails outright with
`Failed to find match-expression discriminants`.

Three moves get around it.

1. **Keep the two sides in step.** Case-split with `genLExprBase.induct`, whose motive takes the
   depth and the target type as variables. Each case then fixes both sides to the same arm, so they
   reduce together.
2. **One lemma per arm.** At a constructor pattern the tuned side whnfs to its `frequency`, so
   `apply SPMF.support_frequency_congr_branches` unifies straight through the matcher. That whnf is the
   dominant cost of an arm, and a heartbeat budget is per declaration, so each arm is its own
   lemma with its own budget rather than all of them sharing one.
3. **The catch-alls by negative facts.** The catch-all cases of `genLExprBase.induct` supply facts
   that `τ` is none of the other shapes. The catch-all lemmas take the ten about the shapes other
   than the string carriers, and send a carrier to its own arm. With all of them in context,
   `simp only` reduces the matcher, the over-applied one included, to the catch-all arm.

Nothing here needs a `θ` to be well-behaved. `Tuning.weight` is `max a 1 + d * b`, so
`Tuning.weight_pos` holds for every `θ`, index and depth, and a schedule entry of `(0, 0)` reads as
weight 1. A `θ` moves weights and never the branch list, so no `θ` can drop a branch out of the
support; pruning one takes an edit to the `frequency` itself. -/

/-- The induction hypothesis of `genLExprBase_tuned_support_eq`, named so that the per-arm lemmas can
    take it as a premise. -/
abbrev TunedIH (θ : Tuning) (maxNumArgs : Nat) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (k : Nat) : Prop :=
  ∀ (b : BVarCtx) (σ : LMonoTy),
    (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars b k σ).support
      = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars b k σ).support

/-! ### Why each arm is spelled out rather than searched

Each arm below is one `frequency` congruence over its type's branch list, and each closes by naming the
lemma for every branch: a `List.Forall₂.cons` chain with one `case` per element. It is verbose, and the
verbosity is the point.

A tactic that searched the branch list instead — `repeat' first` over the dozen or so lemmas that can
apply — is far more expensive here than the shape of the goal suggests. `genAbs`, `genApp`, `genIte`,
`genEq` and `genQuant` are `@[reducible]`, so an alternative that does *not* apply still whnfs through
the branch's whole `do` block before it fails, and an arm pays that once per branch per failed
alternative. The widest arm, `arm_bool_succ` at eleven branches, pays it most. Naming the lemma per
branch means nothing fails, and the cost is linear in the branch count and stays inside the default
heartbeat budget.

Two repairs that look obvious do not work. A congruence lemma per wrapper, to match by head symbol
instead of unfolding, gives unification no syntactic discrimination *because* the wrappers are
reducible, so it behaves as a costlier `SPMF.support_bind_congr` tried at every node. And
`attribute [local irreducible] genAbs genApp …` is rejected: Lean will not make a `@[reducible]`
definition irreducible. The weight obligations are not where the cost is; only the `rel` one is. -/

/-- Above depth 0, at an arrow type, the tuned generator has the support of the shipping one when
    the two have equal supports at the depth one less. -/
private theorem arm_arrow_succ (θ : Tuning) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (k : Nat) (τ₁ τ₂ : LMonoTy)
    (ih : TunedIH θ maxNumArgs fctx octx pctx tvars k) :
    (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars bctx (k + 1)
        (LMonoTy.arrow τ₁ τ₂)).support
      = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars bctx (k + 1)
          (LMonoTy.arrow τ₁ τ₂)).support := by
  refine SPMF.support_frequency_congr_branches ?pos ?pos' ?rel ?sum ?sum'
  case pos => intro _ hmem; fin_cases hmem <;> simp [Tuning.weight_pos]
  case pos' => intro _ hmem; fin_cases hmem <;> simp
  case sum => exact Tuning.sum_map_fst_pos _ _ _ _ _
  case sum' => simp
  case rel =>
    refine List.Forall₂.cons ?abs (List.Forall₂.cons ?app (List.Forall₂.cons ?ite (List.Forall₂.cons ?bvar (List.Forall₂.cons ?fvar (List.Forall₂.cons ?op (List.Forall₂.cons ?indir (List.Forall₂.cons ?indirPoly List.Forall₂.nil)))))))
    -- `genAbs` draws the body under the extended binder context.
    case abs =>
      exact SPMF.support_bind_congr (ih _ _) (fun _ => rfl)
    -- Unlike the other arms, each leaf branch here falls back to `genAbs` rather than to a constant,
    -- so its `else` does mention the recursive call.
    case bvar =>
      exact SPMF.support_dite_congr (fun _ => rfl)
        (fun _ => SPMF.support_bind_congr (ih _ _) (fun _ => rfl))
    case fvar =>
      exact SPMF.support_dite_congr (fun _ => rfl)
        (fun _ => SPMF.support_bind_congr (ih _ _) (fun _ => rfl))
    case op =>
      exact SPMF.support_dite_congr (fun _ => rfl)
        (fun _ => SPMF.support_bind_congr (ih _ _) (fun _ => rfl))
    case app =>
      exact SPMF.support_bind_congr rfl (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case ite =>
      exact SPMF.support_bind_congr (ih _ _) (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case indir =>
      exact SPMF.support_dite_congr
        (fun _ => support_genIndir_congr _ _ (fun σ' => ih _ σ') _) (fun _ => ih _ _)
    case indirPoly =>
      exact support_genIndirPolyCore_congr _ _ _ _ _ (fun σ' => ih _ σ') (ih _ _) maxNumArgs

/-- Above depth 0, at `bool`, the tuned generator has the support of the shipping one when the two
    have equal supports at the depth one less. -/
private theorem arm_bool_succ (θ : Tuning) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (k : Nat)
    (ih : TunedIH θ maxNumArgs fctx octx pctx tvars k) :
    (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars bctx (k + 1)
        LMonoTy.bool).support
      = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars bctx (k + 1)
          LMonoTy.bool).support := by
  refine SPMF.support_frequency_congr_branches ?pos ?pos' ?rel ?sum ?sum'
  case pos => intro _ hmem; fin_cases hmem <;> simp [Tuning.weight_pos]
  case pos' => intro _ hmem; fin_cases hmem <;> simp
  case sum => exact Tuning.sum_map_fst_pos _ _ _ _ _
  case sum' => simp
  case rel =>
    refine List.Forall₂.cons ?const (List.Forall₂.cons ?app (List.Forall₂.cons ?ite
      (List.Forall₂.cons ?eq (List.Forall₂.cons ?all (List.Forall₂.cons ?exist
      (List.Forall₂.cons ?bvar (List.Forall₂.cons ?fvar (List.Forall₂.cons ?op
      (List.Forall₂.cons ?indir (List.Forall₂.cons ?indirPoly List.Forall₂.nil))))))))))
    -- A branch that does not mention the recursive call is the same term on both sides.
    case const => rfl
    case bvar => rfl
    case fvar => rfl
    case op => rfl
    -- `genApp` draws the argument type first, and that draw is shared.
    case app =>
      exact SPMF.support_bind_congr rfl (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case ite =>
      exact SPMF.support_bind_congr (ih _ _) (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case eq =>
      exact SPMF.support_bind_congr rfl (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    -- `genQuant` draws the binder's type and the trigger's type, both shared, then the trigger and
    -- the body under the extended binder context.
    case all =>
      exact SPMF.support_bind_congr rfl (fun _ =>
        SPMF.support_bind_congr rfl (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ =>
            SPMF.support_bind_congr (ih _ _) (fun _ => rfl))))
    case exist =>
      exact SPMF.support_bind_congr rfl (fun _ =>
        SPMF.support_bind_congr rfl (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ =>
            SPMF.support_bind_congr (ih _ _) (fun _ => rfl))))
    case indir =>
      exact SPMF.support_dite_congr
        (fun _ => support_genIndir_congr _ _ (fun σ' => ih _ σ') _) (fun _ => ih _ _)
    case indirPoly =>
      exact support_genIndirPolyCore_congr _ _ _ _ _ (fun σ' => ih _ σ') (ih _ _) maxNumArgs

/-- Above depth 0, at `int`, the tuned generator has the support of the shipping one when the two
    have equal supports at the depth one less. -/
private theorem arm_int_succ (θ : Tuning) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (k : Nat)
    (ih : TunedIH θ maxNumArgs fctx octx pctx tvars k) :
    (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars bctx (k + 1)
        LMonoTy.int).support
      = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars bctx (k + 1)
          LMonoTy.int).support := by
  refine SPMF.support_frequency_congr_branches ?pos ?pos' ?rel ?sum ?sum'
  case pos => intro _ hmem; fin_cases hmem <;> simp [Tuning.weight_pos]
  case pos' => intro _ hmem; fin_cases hmem <;> simp
  case sum => exact Tuning.sum_map_fst_pos _ _ _ _ _
  case sum' => simp
  case rel =>
    refine List.Forall₂.cons ?const (List.Forall₂.cons ?app (List.Forall₂.cons ?ite (List.Forall₂.cons ?bvar (List.Forall₂.cons ?fvar (List.Forall₂.cons ?op (List.Forall₂.cons ?indir (List.Forall₂.cons ?indirPoly List.Forall₂.nil)))))))
    -- The constant branch, and the three leaf branches that fall back to it, mention no recursive
    -- call.
    case const => rfl
    case bvar => rfl
    case fvar => rfl
    case op => rfl
    case app =>
      exact SPMF.support_bind_congr rfl (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case ite =>
      exact SPMF.support_bind_congr (ih _ _) (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case indir =>
      exact SPMF.support_dite_congr
        (fun _ => support_genIndir_congr _ _ (fun σ' => ih _ σ') _) (fun _ => ih _ _)
    case indirPoly =>
      exact support_genIndirPolyCore_congr _ _ _ _ _ (fun σ' => ih _ σ') (ih _ _) maxNumArgs

/-- Above depth 0, at a type variable, the tuned generator has the support of the shipping one
    when the two have equal supports at the depth one less. -/
private theorem arm_ftvar_succ (θ : Tuning) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (k : Nat) (name : TyIdentifier)
    (ih : TunedIH θ maxNumArgs fctx octx pctx tvars k) :
    (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars bctx (k + 1)
        (LMonoTy.ftvar name)).support
      = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars bctx (k + 1)
          (LMonoTy.ftvar name)).support := by
  refine SPMF.support_frequency_congr_branches ?pos ?pos' ?rel ?sum ?sum'
  case pos => intro _ hmem; fin_cases hmem <;> simp [Tuning.weight_pos]
  case pos' => intro _ hmem; fin_cases hmem <;> simp
  case sum => exact Tuning.sum_map_fst_pos _ _ _ _ _
  case sum' => simp
  case rel =>
    refine List.Forall₂.cons ?app (List.Forall₂.cons ?ite (List.Forall₂.cons ?vars1 (List.Forall₂.cons ?vars2 (List.Forall₂.cons ?vars3 (List.Forall₂.cons ?indir (List.Forall₂.cons ?indirPoly List.Forall₂.nil))))))
    -- A leaf branch draws a variable or an operator, or gives `default`. No recursive call, so the
    -- two sides are the same term.
    case vars1 => rfl
    case vars2 => rfl
    case vars3 => rfl
    case app =>
      exact SPMF.support_bind_congr rfl (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case ite =>
      exact SPMF.support_bind_congr (ih _ _) (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case indir =>
      exact SPMF.support_dite_congr
        (fun _ => support_genIndir_congr _ _ (fun σ' => ih _ σ') _) (fun _ => ih _ _)
    case indirPoly =>
      exact support_genIndirPolyCore_congr _ _ _ _ _ (fun σ' => ih _ σ') (ih _ _) maxNumArgs

/-- Above depth 0, at `real`, the tuned generator has the support of the shipping one when the two
    have equal supports at the depth one less. -/
private theorem arm_real_succ (θ : Tuning) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (k : Nat)
    (ih : TunedIH θ maxNumArgs fctx octx pctx tvars k) :
    (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars bctx (k + 1)
        LMonoTy.real).support
      = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars bctx (k + 1)
          LMonoTy.real).support := by
  refine SPMF.support_frequency_congr_branches ?pos ?pos' ?rel ?sum ?sum'
  case pos => intro _ hmem; fin_cases hmem <;> simp [Tuning.weight_pos]
  case pos' => intro _ hmem; fin_cases hmem <;> simp
  case sum => exact Tuning.sum_map_fst_pos _ _ _ _ _
  case sum' => simp
  case rel =>
    refine List.Forall₂.cons ?const (List.Forall₂.cons ?app (List.Forall₂.cons ?ite (List.Forall₂.cons ?bvar (List.Forall₂.cons ?fvar (List.Forall₂.cons ?op (List.Forall₂.cons ?indir (List.Forall₂.cons ?indirPoly List.Forall₂.nil)))))))
    -- The constant branch, and the three leaf branches that fall back to it, mention no recursive
    -- call.
    case const => rfl
    case bvar => rfl
    case fvar => rfl
    case op => rfl
    case app =>
      exact SPMF.support_bind_congr rfl (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case ite =>
      exact SPMF.support_bind_congr (ih _ _) (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case indir =>
      exact SPMF.support_dite_congr
        (fun _ => support_genIndir_congr _ _ (fun σ' => ih _ σ') _) (fun _ => ih _ _)
    case indirPoly =>
      exact support_genIndirPolyCore_congr _ _ _ _ _ (fun σ' => ih _ σ') (ih _ _) maxNumArgs

/-- Above depth 0, at a bitvector type, the tuned generator has the support of the shipping one
    when the two have equal supports at the depth one less. -/
private theorem arm_bitvec_succ (θ : Tuning) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (k : Nat) (w : Nat)
    (ih : TunedIH θ maxNumArgs fctx octx pctx tvars k) :
    (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars bctx (k + 1)
        (LMonoTy.bitvec w)).support
      = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars bctx (k + 1)
          (LMonoTy.bitvec w)).support := by
  refine SPMF.support_frequency_congr_branches ?pos ?pos' ?rel ?sum ?sum'
  case pos => intro _ hmem; fin_cases hmem <;> simp [Tuning.weight_pos]
  case pos' => intro _ hmem; fin_cases hmem <;> simp
  case sum => exact Tuning.sum_map_fst_pos _ _ _ _ _
  case sum' => simp
  case rel =>
    refine List.Forall₂.cons ?const (List.Forall₂.cons ?app (List.Forall₂.cons ?ite (List.Forall₂.cons ?bvar (List.Forall₂.cons ?fvar (List.Forall₂.cons ?op (List.Forall₂.cons ?indir (List.Forall₂.cons ?indirPoly List.Forall₂.nil)))))))
    -- The constant branch, and the three leaf branches that fall back to it, mention no recursive
    -- call.
    case const => rfl
    case bvar => rfl
    case fvar => rfl
    case op => rfl
    case app =>
      exact SPMF.support_bind_congr rfl (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case ite =>
      exact SPMF.support_bind_congr (ih _ _) (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case indir =>
      exact SPMF.support_dite_congr
        (fun _ => support_genIndir_congr _ _ (fun σ' => ih _ σ') _) (fun _ => ih _ _)
    case indirPoly =>
      exact support_genIndirPolyCore_congr _ _ _ _ _ (fun σ' => ih _ σ') (ih _ _) maxNumArgs

/-- Above depth 0, at `regex`, the tuned generator has the support of the shipping one when the
    two have equal supports at the depth one less. -/
private theorem arm_regex_succ (θ : Tuning) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (k : Nat)
    (ih : TunedIH θ maxNumArgs fctx octx pctx tvars k) :
    (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars bctx (k + 1)
        LMonoTy.regex).support
      = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars bctx (k + 1)
          LMonoTy.regex).support := by
  refine SPMF.support_frequency_congr_branches ?pos ?pos' ?rel ?sum ?sum'
  case pos => intro _ hmem; fin_cases hmem <;> simp [Tuning.weight_pos]
  case pos' => intro _ hmem; fin_cases hmem <;> simp
  case sum => exact Tuning.sum_map_fst_pos _ _ _ _ _
  case sum' => simp
  case rel =>
    refine List.Forall₂.cons ?app (List.Forall₂.cons ?ite (List.Forall₂.cons ?vars1 (List.Forall₂.cons ?vars2 (List.Forall₂.cons ?vars3 (List.Forall₂.cons ?indir (List.Forall₂.cons ?indirPoly List.Forall₂.nil))))))
    -- A leaf branch draws a variable or an operator, or gives `default`. No recursive call, so the
    -- two sides are the same term.
    case vars1 => rfl
    case vars2 => rfl
    case vars3 => rfl
    case app =>
      exact SPMF.support_bind_congr rfl (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case ite =>
      exact SPMF.support_bind_congr (ih _ _) (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case indir =>
      exact SPMF.support_dite_congr
        (fun _ => support_genIndir_congr _ _ (fun σ' => ih _ σ') _) (fun _ => ih _ _)
    case indirPoly =>
      exact support_genIndirPolyCore_congr _ _ _ _ _ (fun σ' => ih _ σ') (ih _ _) maxNumArgs

/-- Above depth 0, at a map type, the tuned generator has the support of the shipping one when the
    two have equal supports at the depth one less. -/
private theorem arm_map_succ (θ : Tuning) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (k : Nat) (τ₁ τ₂ : LMonoTy)
    (ih : TunedIH θ maxNumArgs fctx octx pctx tvars k) :
    (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars bctx (k + 1)
        (LMonoTy.map τ₁ τ₂)).support
      = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars bctx (k + 1)
          (LMonoTy.map τ₁ τ₂)).support := by
  refine SPMF.support_frequency_congr_branches ?pos ?pos' ?rel ?sum ?sum'
  case pos => intro _ hmem; fin_cases hmem <;> simp [Tuning.weight_pos]
  case pos' => intro _ hmem; fin_cases hmem <;> simp
  case sum => exact Tuning.sum_map_fst_pos _ _ _ _ _
  case sum' => simp
  case rel =>
    refine List.Forall₂.cons ?app (List.Forall₂.cons ?ite (List.Forall₂.cons ?vars1 (List.Forall₂.cons ?vars2 (List.Forall₂.cons ?vars3 (List.Forall₂.cons ?indir (List.Forall₂.cons ?indirPoly List.Forall₂.nil))))))
    -- A leaf branch draws a variable or an operator, or gives `default`. No recursive call, so the
    -- two sides are the same term.
    case vars1 => rfl
    case vars2 => rfl
    case vars3 => rfl
    case app =>
      exact SPMF.support_bind_congr rfl (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case ite =>
      exact SPMF.support_bind_congr (ih _ _) (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case indir =>
      exact SPMF.support_dite_congr
        (fun _ => support_genIndir_congr _ _ (fun σ' => ih _ σ') _) (fun _ => ih _ _)
    case indirPoly =>
      exact support_genIndirPolyCore_congr _ _ _ _ _ (fun σ' => ih _ σ') (ih _ _) maxNumArgs

/-- Above depth 0, at a sequence type, the tuned generator has the support of the shipping one
    when the two have equal supports at the depth one less. -/
private theorem arm_seq_succ (θ : Tuning) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (k : Nat) (σ : LMonoTy)
    (ih : TunedIH θ maxNumArgs fctx octx pctx tvars k) :
    (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars bctx (k + 1)
        (LMonoTy.seq σ)).support
      = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars bctx (k + 1)
          (LMonoTy.seq σ)).support := by
  refine SPMF.support_frequency_congr_branches ?pos ?pos' ?rel ?sum ?sum'
  case pos => intro _ hmem; fin_cases hmem <;> simp [Tuning.weight_pos]
  case pos' => intro _ hmem; fin_cases hmem <;> simp
  case sum => exact Tuning.sum_map_fst_pos _ _ _ _ _
  case sum' => simp
  case rel =>
    refine List.Forall₂.cons ?app (List.Forall₂.cons ?ite (List.Forall₂.cons ?vars1 (List.Forall₂.cons ?vars2 (List.Forall₂.cons ?vars3 (List.Forall₂.cons ?indir (List.Forall₂.cons ?indirPoly List.Forall₂.nil))))))
    -- A leaf branch draws a variable or an operator, or gives `default`. No recursive call, so the
    -- two sides are the same term.
    case vars1 => rfl
    case vars2 => rfl
    case vars3 => rfl
    case app =>
      exact SPMF.support_bind_congr rfl (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case ite =>
      exact SPMF.support_bind_congr (ih _ _) (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case indir =>
      exact SPMF.support_dite_congr
        (fun _ => support_genIndir_congr _ _ (fun σ' => ih _ σ') _) (fun _ => ih _ _)
    case indirPoly =>
      exact support_genIndirPolyCore_congr _ _ _ _ _ (fun σ' => ih _ σ') (ih _ _) maxNumArgs

/-- Above depth 0, at the string type of every carrier, the tuned generator has the support of the
    shipping one when the two have equal supports at the depth one less. The five string types
    share one compound case; at `string` its weights come from `θ`, and at the others they are
    fixed. -/
private theorem arm_strOf_succ (θ : Tuning) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (k : Nat) (c : Strata.Str.Carrier)
    (ih : TunedIH θ maxNumArgs fctx octx pctx tvars k) :
    (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars bctx (k + 1)
        (LMonoTy.strOf c)).support
      = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars bctx (k + 1)
          (LMonoTy.strOf c)).support := by
  -- The tuned weights of `string` are reads of `θ`; the other four types keep `strCarrierChoice`.
  cases c
  case' smt =>
    refine support_genStrCarrierNode_congr fctx octx pctx tvars bctx k _
      (ch := fun b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ =>
        frequency [(θ.weight _ k, b₀), (_, b₁), (_, b₂), (_, b₃), (_, b₄), (_, b₅), (_, b₆),
          (_, b₇)] (Tuning.sum_map_fst_pos θ _ k b₀ _))
      (ch' := strCarrierChoice) ?_ (fun σ => ?_)
  case' bytes | units | units32 | codePoints =>
    refine support_genStrCarrierNode_congr fctx octx pctx tvars bctx k _
      (ch := strCarrierChoice) (ch' := strCarrierChoice) ?_ (fun σ => ?_)
  all_goals first
    | exact ih bctx _
    | (intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
       refine SPMF.support_frequency_congr_branches ?_ ?_ ?_ _ _
       · intro _ hmem; fin_cases hmem <;> simp [Tuning.weight_pos]
       · intro _ hmem; fin_cases hmem <;> simp
       · exact .cons h₀ (.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ (.cons h₅ (.cons h₆
           (.cons h₇ .nil))))))))

/-- The successor catch-all: a target type the generator has no rule for. The matcher does not
    reduce at an opaque `τ` by itself, so `simp only` uses the ten negative facts about `τ`, and
    the fact that `τ` is no string carrier, to select the catch-all arm. A carrier goes to its own
    arm. -/
private theorem arm_other_succ (θ : Tuning) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (k : Nat) (τ : LMonoTy)
    (hArrow : ∀ τ₁ τ₂, τ = LMonoTy.tcons "arrow" [τ₁, τ₂] → False)
    (hBool : τ = LMonoTy.tcons "bool" [] → False)
    (hInt : τ = LMonoTy.tcons "int" [] → False)
    (hFtvar : ∀ nm, τ = LMonoTy.ftvar nm → False)
    (hString : τ = LMonoTy.tcons "string" [] → False)
    (hReal : τ = LMonoTy.tcons "real" [] → False)
    (hBitvec : ∀ w, τ = LMonoTy.bitvec w → False)
    (hRegex : τ = LMonoTy.tcons "regex" [] → False)
    (hMap : ∀ τ₁ τ₂, τ = LMonoTy.tcons "Map" [τ₁, τ₂] → False)
    (hSeq : ∀ σ, τ = LMonoTy.tcons "Sequence" [σ] → False)
    (ih : TunedIH θ maxNumArgs fctx octx pctx tvars k) :
    (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars bctx (k + 1) τ).support
      = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars bctx (k + 1) τ).support := by
  by_cases hStrOf : ∃ c, τ = LMonoTy.strOf c
  · obtain ⟨c, rfl⟩ := hStrOf
    exact arm_strOf_succ θ fctx octx pctx tvars bctx k c ih
  obtain ⟨hCp, hU16, hU8, hU32⟩ := not_carrier_tcons hStrOf
  unfold genLExprBase.tuned
  dsimp only
  rw [genLExprBase.eq_def]
  simp only
  -- Reducing the matcher leaves both weight sums already determined, so `refine` solves them by
  -- unification and only three goals remain.
  refine SPMF.support_frequency_congr_branches ?pos ?pos' ?rel _ _
  case pos => intro _ hmem; fin_cases hmem <;> simp [Tuning.weight_pos]
  case pos' => intro _ hmem; fin_cases hmem <;> simp
  case rel =>
    refine List.Forall₂.cons ?app (List.Forall₂.cons ?ite (List.Forall₂.cons ?vars1
      (List.Forall₂.cons ?vars2 (List.Forall₂.cons ?vars3 (List.Forall₂.cons ?indir
        (List.Forall₂.cons ?indirPoly List.Forall₂.nil))))))
    case vars1 => rfl
    case vars2 => rfl
    case vars3 => rfl
    case app =>
      exact SPMF.support_bind_congr rfl (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case ite =>
      exact SPMF.support_bind_congr (ih _ _) (fun _ =>
        SPMF.support_bind_congr (ih _ _) (fun _ =>
          SPMF.support_bind_congr (ih _ _) (fun _ => rfl)))
    case indir =>
      exact SPMF.support_dite_congr
        (fun _ => support_genIndir_congr _ _ (fun σ' => ih _ σ') _) (fun _ => ih _ _)
    case indirPoly =>
      exact support_genIndirPolyCore_congr _ _ _ _ _ (fun σ' => ih _ σ') (ih _ _) maxNumArgs

/-- The depth-0 catch-all. Same shape as `arm_other_succ`; at depth 0 the two `oneOf`s
    carry no weight, so the branches agree by reflexivity. -/
private theorem arm_other_zero (θ : Tuning) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (τ : LMonoTy)
    (hArrow : ∀ τ₁ τ₂, τ = LMonoTy.tcons "arrow" [τ₁, τ₂] → False)
    (hBool : τ = LMonoTy.tcons "bool" [] → False)
    (hInt : τ = LMonoTy.tcons "int" [] → False)
    (hFtvar : ∀ nm, τ = LMonoTy.ftvar nm → False)
    (hString : τ = LMonoTy.tcons "string" [] → False)
    (hReal : τ = LMonoTy.tcons "real" [] → False)
    (hBitvec : ∀ w, τ = LMonoTy.bitvec w → False)
    (hRegex : τ = LMonoTy.tcons "regex" [] → False)
    (hMap : ∀ τ₁ τ₂, τ = LMonoTy.tcons "Map" [τ₁, τ₂] → False)
    (hSeq : ∀ σ, τ = LMonoTy.tcons "Sequence" [σ] → False) :
    (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars bctx 0 τ).support
      = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars bctx 0 τ).support := by
  -- At the literal `0` the depth is an `OfNat` numeral, so `Nat.brecOn.go`'s `Nat.rec` does not
  -- iota-reduce the way it does at `k + 1`. Restating the depth as `Nat.zero` — the same term up to
  -- defeq — puts a constructor there and lets the reduction fire.
  show (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars bctx Nat.zero τ).support
    = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars bctx Nat.zero τ).support
  by_cases hStrOf : ∃ c, τ = LMonoTy.strOf c
  · obtain ⟨c, rfl⟩ := hStrOf
    cases c <;> rfl
  obtain ⟨hCp, hU16, hU8, hU32⟩ := not_carrier_tcons hStrOf
  unfold genLExprBase.tuned
  try dsimp only [Nat.brecOn, Nat.brecOn.go]
  try dsimp only
  rw [genLExprBase.eq_def]
  simp only

/-- Depth 0, every target type. No arm carries a weight at depth 0 — each is a uniform `oneOf` — so the
    tuned generator and the shipping one are the *same* generator there, and every arm closes by
    reflexivity. The case analysis uses `genLExprBase.induct` rather than `split`, so the shipping
    side is never reduced and each arm's goal keeps the shape the lemmas are stated in. -/
private theorem arm_zero_all (θ : Tuning) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (τ : LMonoTy) :
    (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars bctx 0 τ).support
      = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars bctx 0 τ).support := by
  refine genLExprBase.induct
    (motive := fun b m t => m = 0 →
      (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars b m t).support
        = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars b m t).support)
    ?arrowZ ?arrowS ?boolZ ?boolS ?intZ ?intS ?ftvarZ ?ftvarS ?stringZ ?stringS ?realZ ?realS
    ?bitvecZ ?bitvecS ?regexZ ?regexS ?mapZ ?mapS ?seqZ ?seqS ?cpZ ?u16Z ?u8Z ?u32Z ?cpS ?u16S
    ?u8S ?u32S ?otherZ ?otherS bctx 0 τ rfl
  case arrowZ => intro _ _ _ _; rfl
  case arrowS => intro _ _ _ _ _ _ _ h; omega
  case boolZ => intro _ _; rfl
  case boolS => intro _ _ _ _ h; omega
  case intZ => intro _ _; rfl
  case intS => intro _ _ _ _ h; omega
  case ftvarZ => intro _ _ _; rfl
  case ftvarS => intro _ _ _ _ _ h; omega
  case stringZ => intro _ _; rfl
  case stringS => intro _ _ h; omega
  case realZ => intro _ _; rfl
  case realS => intro _ _ _ _ h; omega
  case bitvecZ => intro _ _ _; rfl
  case bitvecS => intro _ _ _ _ _ h; omega
  case regexZ => intro _ _; rfl
  case regexS => intro _ _ _ _ h; omega
  case mapZ => intro _ _ _ _; rfl
  case mapS => intro _ _ _ _ _ _ h; omega
  case seqZ => intro _ _ _; rfl
  case seqS => intro _ _ _ _ _ h; omega
  case cpZ | u16Z | u8Z | u32Z => intro _ _; rfl
  case cpS | u16S | u8S | u32S => intro _ _ h; omega
  case otherZ =>
    intro b t hArrow hBool hInt hFtvar hString hReal hBitvec hRegex hMap hSeq _ _ _ _ _
    exact arm_other_zero θ fctx octx pctx tvars b t hArrow hBool hInt hFtvar hString hReal hBitvec
      hRegex hMap hSeq
  case otherS => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; omega

/-- **At every `θ`, the tuned base expression generator has the support `genLExprBase` has.**
    Eleven sites, 86 branch weights, and a match on the target type as well as on the depth. The
    proof case-splits with `genLExprBase.induct`, so both sides reduce to the same arm, and proves
    each arm by its own lemma; this theorem is only the dispatch, one line per arm.

    The motive carries `m = k + 1` so that the depth-0 cases are discharged by `omega` rather
    than proved twice; `arm_zero_all` handles depth 0 on its own. -/
theorem genLExprBase_tuned_support_eq (θ : Tuning) (fctx : FVarCtx) (octx : OpCtx)
    (pctx : PolyOpCtx) (tvars : List TyIdentifier) :
    ∀ (n : Nat) (bctx : BVarCtx) (τ : LMonoTy),
      SPMF.support (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars bctx n τ)
        = SPMF.support (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars bctx n τ) := by
  intro n
  induction n with
  | zero => intro bctx τ; exact arm_zero_all θ fctx octx pctx tvars bctx τ
  | succ k ih =>
    intro bctx τ
    refine genLExprBase.induct
      (motive := fun b m t => m = k + 1 →
        (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars b m t).support
          = (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars b m t).support)
      ?arrowZ ?arrowS ?boolZ ?boolS ?intZ ?intS ?ftvarZ ?ftvarS ?stringZ ?stringS ?realZ ?realS
      ?bitvecZ ?bitvecS ?regexZ ?regexS ?mapZ ?mapS ?seqZ ?seqS ?cpZ ?u16Z ?u8Z ?u32Z ?cpS ?u16S
      ?u8S ?u32S ?otherZ ?otherS bctx (k + 1) τ rfl
    case arrowZ => intro _ _ _ h; omega
    case arrowS =>
      intro b j τ₁ τ₂ _ _ _ h
      cases Nat.succ.inj h
      exact arm_arrow_succ θ fctx octx pctx tvars b _ τ₁ τ₂ ih
    case boolZ => intro _ h; omega
    case boolS =>
      intro b j _ _ h
      cases Nat.succ.inj h
      exact arm_bool_succ θ fctx octx pctx tvars b _ ih
    case intZ => intro _ h; omega
    case intS =>
      intro b j _ _ h
      cases Nat.succ.inj h
      exact arm_int_succ θ fctx octx pctx tvars b _ ih
    case ftvarZ => intro _ _ h; omega
    case ftvarS =>
      intro b j nm _ _ h
      cases Nat.succ.inj h
      exact arm_ftvar_succ θ fctx octx pctx tvars b _ nm ih
    case stringZ => intro _ h; omega
    case stringS =>
      intro b j h
      cases Nat.succ.inj h
      exact arm_strOf_succ θ fctx octx pctx tvars b _ .smt ih
    case realZ => intro _ h; omega
    case realS =>
      intro b j _ _ h
      cases Nat.succ.inj h
      exact arm_real_succ θ fctx octx pctx tvars b _ ih
    case bitvecZ => intro _ _ h; omega
    case bitvecS =>
      intro b j w _ _ h
      cases Nat.succ.inj h
      exact arm_bitvec_succ θ fctx octx pctx tvars b _ w ih
    case regexZ => intro _ h; omega
    case regexS =>
      intro b j _ _ h
      cases Nat.succ.inj h
      exact arm_regex_succ θ fctx octx pctx tvars b _ ih
    case mapZ => intro _ _ _ h; omega
    case mapS =>
      intro b j τ₁ τ₂ _ _ h
      cases Nat.succ.inj h
      exact arm_map_succ θ fctx octx pctx tvars b _ τ₁ τ₂ ih
    case seqZ => intro _ _ h; omega
    case seqS =>
      intro b j σ _ _ h
      cases Nat.succ.inj h
      exact arm_seq_succ θ fctx octx pctx tvars b _ σ ih
    case cpZ | u16Z | u8Z | u32Z => intro _ h; omega
    case cpS =>
      intro b j h
      cases Nat.succ.inj h
      exact arm_strOf_succ θ fctx octx pctx tvars b _ .codePoints ih
    case u16S =>
      intro b j h
      cases Nat.succ.inj h
      exact arm_strOf_succ θ fctx octx pctx tvars b _ .units ih
    case u8S =>
      intro b j h
      cases Nat.succ.inj h
      exact arm_strOf_succ θ fctx octx pctx tvars b _ .bytes ih
    case u32S =>
      intro b j h
      cases Nat.succ.inj h
      exact arm_strOf_succ θ fctx octx pctx tvars b _ .units32 ih
    case otherZ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; omega
    case otherS =>
      intro b j t hA hB hC hD hE hF hG hH hI hJ _ _ _ _ _ _ h
      cases Nat.succ.inj h
      exact arm_other_succ θ fctx octx pctx tvars b _ t hA hB hC hD hE hF hG hH hI hJ ih

/-- The payoff, stated once. Any soundness and completeness fact about the shipping expression
    generator holds of every tuning of it, and the proof never mentions the predicate. -/
example (θ : Tuning) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (n : Nat) (τ : LMonoTy) (P : LExpr' → Prop)
    (h : IsSoundAndComplete
      (genLExprBase (G := SPMF) maxNumArgs fctx octx pctx tvars bctx n τ) P) :
    IsSoundAndComplete
      (genLExprBase.tuned (G := SPMF) θ maxNumArgs fctx octx pctx tvars bctx n τ) P :=
  IsSoundAndComplete.of_support_eq (genLExprBase_tuned_support_eq θ fctx octx pctx tvars n bctx τ) h

end TuningPrototypes
