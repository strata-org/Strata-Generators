import StrataGenerators.GenSupport
import StrataGenerators.UnitFormat
import Basalt.Walk.Entry
import Basalt.Walk.Complete
import Basalt.Walk.Sound
import StrataGenerators.HasTypeAGen.Core
import StrataGenerators.HasTypeAGen.IndirSupport
-- The coverage lemmas for `freshenBoundVars`. `schemeInstAt_freshening_disjoint` below uses them to
-- derive the well-formedness conditions of `SchemeInstAt`. The imported file imports only
-- `HasTypeAGen.Core`, so there is no cycle.
import StrataGenerators.HasTypeAGen.Freshening
import Strata.DL.Lambda.LTyUnify
import Strata.DL.Str.CarrierProps
-- `LTyUnifyProps` gives the substitution lemmas of Strata. Each result below about the unifier
-- states *matching* completeness, and not most generality. Nothing here proves that
-- `Constraints.unify` gives a most general unifier, and the substitution that it gives therefore has
-- the name `Su` and not `mgu`.
import Strata.DL.Lambda.LTyUnifyProps

-- Mathlib marks `Nat.le_refl` with `@[refl]`; this attribute does the same.
attribute [refl] Nat.le_refl

open Lambda RandomChoice ArbNat ArbChar ArbString

variable {maxPolyArity : Nat}

/-- The generator that produces nothing is sound for every postcondition, since its support is
    empty. A generator that selects a branch on a `dite` writes `else default` for each branch
    whose guard fails; with this rule, `walk` closes such a branch without a fact from the caller. -/
@[gen_rule]
theorem SPMF.le_always_default {α : Type} {p : α → Prop} :
    (True : Prop) ≤ SPMF.alwaysObs.spec (default : SPMF α) p :=
  fun _ a ha => ((mem_support_bot_iff a).mp ha).elim

/-!
# A generator of well-typed terms that satisfy `HasTypeA`

This module holds a random generator of well-typed Strata `LExpr` terms. Each generated term satisfies
the `HasTypeA` relation. The proofs read the generator at Basalt's `SPMF`. The `LExprParams` are
`LExprParams.mono ⟨ExprSourceLoc, Unit⟩`, which is Core's source-location metadata, unit
identifier metadata and monotype annotations. Every generated node carries the one location
`genLoc`.

## Contents

- `HasTypeA'`: the typing judgment `HasTypeA`, at these `LExprParams`.
- `genLMonoTy`: a generator of a monotype.
- `genLMonoTy_mem_*`: the lemmas about the types that `genLMonoTy` can generate.
- `genKnownTy`: a generator of the well-kinded types over a table of known type constructors, with
  soundness (`genKnownTy_sound`) and completeness (`genKnownTy_complete`).
- `genLExpr`: a generator of a well-typed `LExpr` at a given type and depth budget.
- The soundness of `genLExpr`, which says that each generated expression is well-typed.
- An `IsSoundAndComplete` instance for `genLMonoTy`.
-/

-- ── bvarsOfType spec ──────────────────────────────────────────────────

/-- The result of `bvarsOfType.go` holds the index `i` if and only if `bctx` has the type `τ` at the
    position `i - base`. -/
private theorem bvarsOfType_go_spec (τ : LMonoTy) :
    ∀ (bctx : BVarCtx) (base i : Nat),
      i ∈ bvarsOfType.go τ bctx base ↔
        ∃ k, k < bctx.length ∧ i = base + k ∧ bctx[k]? = some τ := by
  intro bctx
  induction bctx with
  | nil => simp [bvarsOfType.go]
  | cons τ' rest ih =>
    intro base i
    simp only [bvarsOfType.go]
    split
    · rename_i heq
      have hτeq : τ' = τ := beq_iff_eq.mp heq
      simp only [List.mem_cons]; rw [ih]
      constructor
      · rintro (rfl | ⟨k, hk, rfl, hget⟩)
        · exact ⟨0, by simp, by omega, by simp [hτeq]⟩
        · exact ⟨k + 1, by simp; omega, by omega,
            by simp [List.getElem?_cons_succ]; exact hget⟩
      · rintro ⟨k, hk, hx, hget⟩
        match k with
        | 0 => simp at hget; left; omega
        | k + 1 =>
          right; exact ⟨k, by simp at hk; omega, by omega,
            by simp [List.getElem?_cons_succ] at hget; exact hget⟩
    · rename_i heq
      have hτne : τ' ≠ τ := fun h => absurd (beq_iff_eq.mpr h) heq
      rw [ih]
      constructor
      · rintro ⟨k, hk, rfl, hget⟩
        exact ⟨k + 1, by simp; omega, by omega,
          by simp [List.getElem?_cons_succ]; exact hget⟩
      · rintro ⟨k, hk, hx, hget⟩
        match k with
        | 0 =>
          simp at hget
          exact absurd hget hτne
        | k + 1 =>
          exact ⟨k, by simp at hk; omega, by omega,
            by simp [List.getElem?_cons_succ] at hget; exact hget⟩

/-- `i ∈ bvarsOfType bctx τ` iff `bctx[i]? = some τ`. -/
private theorem bvarsOfType_mem_iff (bctx : BVarCtx) (τ : LMonoTy) (i : Nat) :
    i ∈ bvarsOfType bctx τ ↔ bctx[i]? = some τ := by
  unfold bvarsOfType
  rw [bvarsOfType_go_spec]
  constructor
  · rintro ⟨k, _, rfl, hget⟩; simpa using hget
  · intro hget
    have hlt : i < bctx.length := by
      rw [List.getElem?_eq_some_iff] at hget; exact hget.1
    exact ⟨i, hlt, by omega, hget⟩

-- ── pick* support characterization ────────────────────────────────────

private theorem list_map_ne_nil_of_length_pos {α β : Type} {xs : List α} {f : α → β}
    (h : xs.length > 0) : xs.map f ≠ [] := by
  intro heq
  have : (xs.map f).length = 0 := by rw [heq]; rfl
  rw [List.length_map] at this
  omega

/-- The support of `pickBVar` holds an expression if and only if the expression is
    `.bvar genLoc i` for an index `i` of `bvarsOfType bctx τ`. -/
private theorem mem_support_pickBVar_iff {bctx : BVarCtx} {τ : LMonoTy}
    {hv : (bvarsOfType bctx τ).length > 0} {e : LExpr'} :
    e ∈ SPMF.support (pickBVar (G := SPMF) bctx τ hv) ↔
      ∃ i ∈ bvarsOfType bctx τ, e = .bvar genLoc i := by
  simp only [pickBVar, mem_support_elements_iff (list_map_ne_nil_of_length_pos hv), List.mem_map]
  constructor
  · rintro ⟨i, hmem, rfl⟩; exact ⟨i, hmem, rfl⟩
  · rintro ⟨i, hmem, rfl⟩; exact ⟨i, hmem, rfl⟩

/-- The support of `pickFVar` holds an expression if and only if the expression is
    `.read genLoc ⟨name, ()⟩ (some τ)` for a name of `fvarsOfType fctx τ`. -/
private theorem mem_support_pickFVar_iff {fctx : FVarCtx} {τ : LMonoTy}
    {hv : (fvarsOfType fctx τ).length > 0} {e : LExpr'} :
    e ∈ SPMF.support (pickFVar (G := SPMF) fctx τ hv) ↔
      ∃ name ∈ fvarsOfType fctx τ, e = .read genLoc ⟨name, ()⟩ (some τ) := by
  simp only [pickFVar, mem_support_elements_iff (list_map_ne_nil_of_length_pos hv), List.mem_map]
  constructor
  · rintro ⟨name, hmem, rfl⟩; exact ⟨name, hmem, rfl⟩
  · rintro ⟨name, hmem, rfl⟩; exact ⟨name, hmem, rfl⟩

/-- The support of `pickOp` holds an expression if and only if the expression is
    `.op genLoc ⟨name, ()⟩ (some τ)` for a name of `opsOfType octx τ`. -/
private theorem mem_support_pickOp_iff {octx : OpCtx} {τ : LMonoTy}
    {hv : (opsOfType octx τ).length > 0} {e : LExpr'} :
    e ∈ SPMF.support (pickOp (G := SPMF) octx τ hv) ↔
      ∃ name ∈ opsOfType octx τ, e = .op genLoc ⟨name, ()⟩ (some τ) := by
  simp only [pickOp, mem_support_elements_iff (list_map_ne_nil_of_length_pos hv), List.mem_map]
  constructor
  · rintro ⟨name, hmem, rfl⟩; exact ⟨name, hmem, rfl⟩
  · rintro ⟨name, hmem, rfl⟩; exact ⟨name, hmem, rfl⟩

-- ── pickBVar soundness/completeness ───────────────────────────────────

/-- Soundness of `pickBVar`: every generated bvar expression is well-typed. -/
private theorem pickBVar_sound (bctx : BVarCtx) (τ : LMonoTy)
    (hv : (bvarsOfType bctx τ).length > 0) (e : LExpr')
    (he : e ∈ SPMF.support (pickBVar (G := SPMF) bctx τ hv)) :
    HasTypeA' bctx e τ := by
  have := mem_support_pickBVar_iff.mp he
  obtain ⟨i, hmem, rfl⟩ := this
  exact .bvar ((bvarsOfType_mem_iff bctx τ i).mp hmem)

/-- Completeness of `pickBVar`: any bvar with the right type is in the support. -/
private theorem pickBVar_complete (bctx : BVarCtx) (τ : LMonoTy) (i : Nat)
    (hget : bctx[i]? = some τ)
    (hv : (bvarsOfType bctx τ).length > 0) :
    .bvar genLoc i ∈ SPMF.support (pickBVar (G := SPMF) bctx τ hv) := by
  exact mem_support_pickBVar_iff.mpr ⟨i, (bvarsOfType_mem_iff bctx τ i).mpr hget, rfl⟩

-- ── pickFVar soundness/completeness ───────────────────────────────────

/-- `x ∈ fvarsOfType fctx τ` iff `(x, τ) ∈ fctx`. -/
theorem fvarsOfType_mem_iff (fctx : FVarCtx) (τ : LMonoTy) (x : String) :
    x ∈ fvarsOfType fctx τ ↔ (x, τ) ∈ fctx := by
  simp only [fvarsOfType, List.mem_filterMap]
  constructor
  · rintro ⟨⟨y, ty⟩, hmem, hif⟩
    simp only at hif
    split at hif
    · rename_i heq
      have := beq_iff_eq.mp heq
      simp at hif; subst hif; subst this; exact hmem
    · simp at hif
  · intro hmem
    refine ⟨(x, τ), hmem, ?_⟩
    simp only
    split
    · simp
    · rename_i hne; exact absurd (beq_iff_eq.mpr rfl) hne

/-- Soundness of `pickFVar`: every generated fvar expression is well-typed. -/
private theorem pickFVar_sound (fctx : FVarCtx) (τ : LMonoTy)
    (hv : (fvarsOfType fctx τ).length > 0) (e : LExpr')
    (he : e ∈ SPMF.support (pickFVar (G := SPMF) fctx τ hv)) :
    HasTypeA' bctx e τ := by
  have := mem_support_pickFVar_iff.mp he
  obtain ⟨_, _, rfl⟩ := this
  exact .read (by simp)

/-- Completeness of `pickFVar`: any fvar with the right type is in the support. -/
private theorem pickFVar_complete (fctx : FVarCtx) (τ : LMonoTy) (x : String)
    (hmem : (x, τ) ∈ fctx)
    (hv : (fvarsOfType fctx τ).length > 0) :
    .read genLoc ⟨x, ()⟩ (some τ) ∈ SPMF.support (pickFVar (G := SPMF) fctx τ hv) := by
  exact mem_support_pickFVar_iff.mpr ⟨x, (fvarsOfType_mem_iff fctx τ x).mpr hmem, rfl⟩

-- ── pickOp soundness/completeness ─────────────────────────────────────

/-- `x ∈ opsOfType octx τ` if and only if `(x, τ) ∈ octx.ops`.

    `opsOfType` reads the index. Therefore the proof first uses the `agrees` invariant,
    in the form `opsOfType_eq_scan`, to get the scan that `agrees` specifies. The other
    steps of the proof then apply to the scan. -/
private theorem opsOfType_mem_iff (octx : OpCtx) (τ : LMonoTy) (x : String) :
    x ∈ opsOfType octx τ ↔ (x, τ) ∈ octx.ops := by
  simp only [opsOfType_eq_scan, opsOfTypeList, List.mem_filterMap]
  constructor
  · rintro ⟨⟨y, ty⟩, hmem, hif⟩
    simp only at hif
    split at hif
    · rename_i heq
      have := beq_iff_eq.mp heq
      simp at hif; subst hif; subst this; exact hmem
    · simp at hif
  · intro hmem
    refine ⟨(x, τ), hmem, ?_⟩
    simp only
    split
    · simp
    · rename_i hne; exact absurd (beq_iff_eq.mpr rfl) hne

/-- Soundness of `pickOp`: every generated op expression is well-typed. -/
private theorem pickOp_sound (octx : OpCtx) (τ : LMonoTy)
    (hv : (opsOfType octx τ).length > 0) (e : LExpr')
    (he : e ∈ SPMF.support (pickOp (G := SPMF) octx τ hv)) :
    HasTypeA' bctx e τ := by
  have := mem_support_pickOp_iff.mp he
  obtain ⟨_, _, rfl⟩ := this
  exact .op

/-- Completeness of `pickOp`: any op with the right type is in the support. -/
private theorem pickOp_complete (octx : OpCtx) (τ : LMonoTy) (x : String)
    (hmem : (x, τ) ∈ octx.ops)
    (hv : (opsOfType octx τ).length > 0) :
    .op genLoc ⟨x, ()⟩ (some τ) ∈ SPMF.support (pickOp (G := SPMF) octx τ hv) := by
  exact mem_support_pickOp_iff.mpr ⟨x, (opsOfType_mem_iff octx τ x).mpr hmem, rfl⟩

-- ── genLMonoTy support ────────────────────────────────────────────────

/-- Each `ftvar` name of a type is a member of `tvars`. -/
def allFtvarsIn (tvars : List TyIdentifier) : LMonoTy → Prop
  | .ftvar name => name ∈ tvars
  | .tcons _ args => ∀ a ∈ args, allFtvarsIn tvars a
  | .bitvec _ => True

/-- Soundness of `pickTyVar`: any type in the support is `.ftvar name` for some `name ∈ tvars`. -/
private theorem pickTyVar_mem (tvars : List TyIdentifier) (h : tvars.length > 0) (τ : LMonoTy)
    (hτ : τ ∈ SPMF.support (pickTyVar (G := SPMF) tvars h)) :
    ∃ name, name ∈ tvars ∧ τ = .ftvar name := by
  have hne : tvars ≠ [] := List.ne_nil_of_length_pos h
  simp only [pickTyVar, mem_support_map_iff,
             mem_support_elements_iff hne] at hτ
  assumption

/-- Completeness of `pickTyVar`: `.ftvar name` is in the support for any `name ∈ tvars`. -/
private theorem pickTyVar_complete (tvars : List TyIdentifier)
    (h : tvars.length > 0) (name : TyIdentifier)
    (hmem : name ∈ tvars) :
    LMonoTy.ftvar name ∈ SPMF.support (pickTyVar (G := SPMF) tvars h) := by
  have hne : tvars ≠ [] := List.ne_nil_of_length_pos h
  simp only [pickTyVar, mem_support_map_iff,
             mem_support_elements_iff hne]
  exact ⟨name, hmem, rfl⟩

/-- `allFtvarsIn` is vacuously true for `.bool` (no ftvars). -/
private theorem allFtvarsIn_bool (tvars : List TyIdentifier) :
    allFtvarsIn tvars .bool := by simp [allFtvarsIn, LMonoTy.bool]
/-- `allFtvarsIn` is vacuously true for `.int` (no ftvars). -/
private theorem allFtvarsIn_int (tvars : List TyIdentifier) :
    allFtvarsIn tvars .int := by simp [allFtvarsIn, LMonoTy.int]
/-- `allFtvarsIn` is vacuously true for `.string` (no ftvars). -/
private theorem allFtvarsIn_string (tvars : List TyIdentifier) :
    allFtvarsIn tvars .string := by simp [allFtvarsIn, LMonoTy.string]
/-- `allFtvarsIn` is vacuously true for `.real` (no ftvars). -/
private theorem allFtvarsIn_real (tvars : List TyIdentifier) :
    allFtvarsIn tvars .real := by simp [allFtvarsIn, LMonoTy.real]
/-- `allFtvarsIn` is vacuously true for `.bitvec n` (no ftvars). -/
private theorem allFtvarsIn_bitvec (tvars : List TyIdentifier) (n : Nat) :
    allFtvarsIn tvars (.bitvec n) := by simp [allFtvarsIn]
/-- Introduce `allFtvarsIn` for an ftvar from list membership. -/
private theorem allFtvarsIn_ftvar {tvars : List TyIdentifier} {name : TyIdentifier}
    (h : name ∈ tvars) : allFtvarsIn tvars (.ftvar name) := by
  unfold allFtvarsIn; exact h
/-- Eliminate `allFtvarsIn` for an ftvar to list membership. -/
private theorem allFtvarsIn_ftvar_inv {tvars : List TyIdentifier} {name : TyIdentifier}
    (h : allFtvarsIn tvars (.ftvar name)) : name ∈ tvars := by
  unfold allFtvarsIn at h; exact h
/-- `allFtvarsIn` is vacuously true for `.regex` (no ftvars). -/
private theorem allFtvarsIn_regex (tvars : List TyIdentifier) :
    allFtvarsIn tvars .regex := by simp [allFtvarsIn, LMonoTy.regex]
/-- `allFtvarsIn` for an arrow type splits into a conjunction over its components. -/
private theorem allFtvarsIn_arrow {tvars : List TyIdentifier} {τ₁ τ₂ : LMonoTy} :
    allFtvarsIn tvars (.arrow τ₁ τ₂) ↔ allFtvarsIn tvars τ₁ ∧ allFtvarsIn tvars τ₂ := by
  simp [allFtvarsIn, LMonoTy.arrow]
/-- `allFtvarsIn` for a map type splits into a conjunction over its components. -/
private theorem allFtvarsIn_map {tvars : List TyIdentifier} {τ₁ τ₂ : LMonoTy} :
    allFtvarsIn tvars (.map τ₁ τ₂) ↔ allFtvarsIn tvars τ₁ ∧ allFtvarsIn tvars τ₂ := by
  simp [allFtvarsIn, LMonoTy.map]
/-- `allFtvarsIn` for a seq type is equivalent to the inner type. -/
private theorem allFtvarsIn_seq {tvars : List TyIdentifier} {τ : LMonoTy} :
    allFtvarsIn tvars (.seq τ) ↔ allFtvarsIn tvars τ := by
  simp [allFtvarsIn, LMonoTy.seq]

/-- Every natural number is in the support of `Nat.arbitrary` at `SPMF`. -/
private theorem Nat_arbitrary_support_set (n : Nat) :
    n ∈ SPMF.support (Nat.arbitrary (G := SPMF)) := by
  induction n with
  | zero =>
    rw [Nat.arbitrary]
    simp
  | succ n ih =>
    rw [Nat.arbitrary]
    simp only [mem_support_oneOf_pair_iff, SPMF.mem_support_bind_iff, SPMF.mem_support_pure_iff]
    right
    exact ⟨n, ih, rfl⟩

/-- Each type in the support of `pickBitvecWidth` is `.bitvec n`. There is no limit on the width `n`. -/
private theorem pickBitvecWidth_mem (τ : LMonoTy)
    (hτ : τ ∈ SPMF.support (pickBitvecWidth (G := SPMF))) :
    ∃ n, τ = .bitvec n := by
  simp only [pickBitvecWidth, mem_support_map_iff] at hτ
  obtain ⟨n, _, rfl⟩ := hτ
  exact ⟨n, rfl⟩

/-- Completeness of `pickBitvecWidth`: `.bitvec n` is in the support for *any*
    width `n`. -/
private theorem pickBitvecWidth_complete (n : Nat) :
    LMonoTy.bitvec n ∈ SPMF.support (pickBitvecWidth (G := SPMF)) := by
  simp only [pickBitvecWidth, mem_support_map_iff]
  exact ⟨n, Nat_arbitrary_support_set n, rfl⟩

-- ── The structural facts about `inGenLMonoTySupport` ─────────────────
--
-- `inGenLMonoTySupport tvars n τ = true` is the decidable form of the statement "`τ` is generable at a
-- depth that is not more than `n`, and `tvars` holds each of its `ftvar` names". Therefore it gives
-- the bound on the depth and the condition on the `ftvar` names, and it grows with the depth index.
-- Each proof below follows the shape of the `inGenLMonoTySupport` definition itself, either by
-- `fun_induction` or by structural recursion on `τ`, because neither `monoTyDepth` nor
-- `inGenLMonoTySupport` reduces on a `tcons` whose head is a variable.

/-- `inGenLMonoTySupport` at the index `n` says that `monoTyDepth` is not more than `n`. -/
theorem inGenLMonoTySupport_depth (tvars : List TyIdentifier) (n : Nat) (τ : LMonoTy)
    (h : inGenLMonoTySupport tvars n τ = true) : monoTyDepth τ ≤ n := by
  fun_induction inGenLMonoTySupport tvars n τ <;>
    simp_all [monoTyDepth]

/-- `inGenLMonoTySupport` says that `tvars` declares each `ftvar` name. -/
theorem inGenLMonoTySupport_ftvars (tvars : List TyIdentifier) (n : Nat) (τ : LMonoTy)
    (h : inGenLMonoTySupport tvars n τ = true) : allFtvarsIn tvars τ := by
  fun_induction inGenLMonoTySupport tvars n τ <;>
    simp_all [allFtvarsIn, nullaryBaseTypeNames]

/-- `inGenLMonoTySupport` stays true at a larger depth index. -/
theorem inGenLMonoTySupport_mono (tvars : List TyIdentifier) (n n' : Nat) (τ : LMonoTy)
    (hle : n ≤ n') (h : inGenLMonoTySupport tvars n τ = true) :
    inGenLMonoTySupport tvars n' τ = true := by
  induction τ generalizing n n' with
  | ftvar name => simpa [inGenLMonoTySupport] using h
  | bitvec w => simp [inGenLMonoTySupport]
  | tcons name args ih =>
    match n, n', args with
    | _, _, [] => rw [inGenLMonoTySupport] at h ⊢; exact h
    | 0, _, (_ :: _) => unfold inGenLMonoTySupport at h; split at h <;> simp_all
    | k+1, 0, _ => omega
    | k+1, j+1, [a] =>
      by_cases hs : name = "Sequence"
      · subst hs; simp only [inGenLMonoTySupport] at h ⊢
        exact ih a (by simp) k j (by omega) h
      · unfold inGenLMonoTySupport at h; split at h <;> simp_all
    | k+1, j+1, [a, b] =>
      by_cases ha : name = "arrow"
      · subst ha; simp only [inGenLMonoTySupport, Bool.and_eq_true] at h ⊢
        exact ⟨ih a (by simp) k j (by omega) h.1, ih b (by simp) k j (by omega) h.2⟩
      · by_cases hm : name = "Map"
        · subst hm; simp only [inGenLMonoTySupport, Bool.and_eq_true] at h ⊢
          exact ⟨ih a (by simp) k j (by omega) h.1, ih b (by simp) k j (by omega) h.2⟩
        · unfold inGenLMonoTySupport at h; split at h <;> simp_all
    | k+1, j+1, (a :: b :: c :: rest) => unfold inGenLMonoTySupport at h; split at h <;> simp_all


/-- Each type in the support of `pickBaseType` is a base type that `genLMonoTy` accepts at
    depth 0: `bool`, `int`, one of the five string types, `real`, `regex`, or a bitvector. -/
private theorem pickBaseType_mem (tvars : List TyIdentifier) (τ : LMonoTy)
    (hτ : τ ∈ SPMF.support (pickBaseType (G := SPMF))) :
    inGenLMonoTySupport tvars 0 τ = true := by
  rw [pickBaseType, mem_support_oneOf_iff] at hτ
  simp only [mem_support_pure_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
             pickBitvecWidth] at hτ
  rcases hτ with rfl | (rfl | (hstr | (rfl | (rfl | hbv))))
  · rfl
  · rfl
  · rw [mem_support_oneOf_iff] at hstr
    simp only [mem_support_pure_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left] at hstr
    rcases hstr with rfl | hcar
    · rfl
    · rw [mem_support_oneOf_iff] at hcar
      simp only [mem_support_pure_iff, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left] at hcar
      rcases hcar with rfl | rfl | rfl | rfl <;> rfl
  · rfl
  · rfl
  · obtain ⟨n, rfl⟩ := pickBitvecWidth_mem τ hbv; rfl

/-- Completeness of `pickBaseType`: every base type is in the support (for bitvec,
    at any width). -/
private theorem pickBaseType_complete_bool :
    LMonoTy.bool ∈ SPMF.support (pickBaseType (G := SPMF)) := by
  rw [pickBaseType, mem_support_oneOf_iff]
  exact ⟨fun () => pure .bool, by simp, by simp⟩

private theorem pickBaseType_complete_int :
    LMonoTy.int ∈ SPMF.support (pickBaseType (G := SPMF)) := by
  rw [pickBaseType, mem_support_oneOf_iff]
  exact ⟨fun () => pure .int, by simp, by simp⟩

private theorem pickBaseType_complete_strOf (c : Strata.Str.Carrier) :
    LMonoTy.strOf c ∈ SPMF.support (pickBaseType (G := SPMF)) := by
  rw [pickBaseType, mem_support_oneOf_iff]
  refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
  cases c <;> simp [LMonoTy.strOf, strTyName, LMonoTy.string, LMonoTy.cpString,
    LMonoTy.u16String, LMonoTy.u8String, LMonoTy.u32String]

private theorem pickBaseType_complete_real :
    LMonoTy.real ∈ SPMF.support (pickBaseType (G := SPMF)) := by
  rw [pickBaseType, mem_support_oneOf_iff]
  exact ⟨fun () => pure .real, by simp, by simp⟩

private theorem pickBaseType_complete_regex :
    LMonoTy.regex ∈ SPMF.support (pickBaseType (G := SPMF)) := by
  rw [pickBaseType, mem_support_oneOf_iff]
  exact ⟨fun () => pure .regex, by simp, by simp⟩

private theorem pickBaseType_complete_bitvec (n : Nat) :
    LMonoTy.bitvec n ∈ SPMF.support (pickBaseType (G := SPMF)) := by
  rw [pickBaseType, mem_support_oneOf_iff]
  exact ⟨fun () => pickBitvecWidth, by simp, pickBitvecWidth_complete n⟩

/-- `pickBaseType` can draw each nullary base type that `genLMonoTy` accepts. -/
private theorem pickBaseType_complete_nullary {name : String}
    (hmem : name ∈ nullaryBaseTypeNames) :
    LMonoTy.tcons name [] ∈ SPMF.support (pickBaseType (G := SPMF)) := by
  simp only [nullaryBaseTypeNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pickBaseType_complete_bool
  · exact pickBaseType_complete_int
  · exact pickBaseType_complete_strOf .smt
  · exact pickBaseType_complete_strOf .codePoints
  · exact pickBaseType_complete_strOf .units
  · exact pickBaseType_complete_strOf .bytes
  · exact pickBaseType_complete_strOf .units32
  · exact pickBaseType_complete_real
  · exact pickBaseType_complete_regex


/-- Support characterization of `genLMonoTy` at depth 0. -/
private theorem genLMonoTy_zero_mem (tvars : List TyIdentifier) (τ : LMonoTy) :
    τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars 0) ↔
      inGenLMonoTySupport tvars 0 τ = true := by
  simp only [genLMonoTy, mem_support_dite_iff, mem_support_oneOf_pair_iff]
  constructor
  · rintro (⟨htv, (hbase | hftv)⟩ | ⟨htv, hbase⟩)
    · exact pickBaseType_mem tvars τ hbase
    · obtain ⟨name, hmem, rfl⟩ := pickTyVar_mem tvars htv _ hftv
      simpa [inGenLMonoTySupport, List.contains_iff_mem] using hmem
    · exact pickBaseType_mem tvars τ hbase
  · intro h
    match τ with
    | .bitvec w =>
      by_cases htv : tvars.length > 0
      · exact Or.inl ⟨htv, Or.inl (pickBaseType_complete_bitvec w)⟩
      · exact Or.inr ⟨htv, pickBaseType_complete_bitvec w⟩
    | .ftvar name =>
      have hmem : name ∈ tvars := by
        simpa [inGenLMonoTySupport, List.contains_iff_mem] using h
      exact Or.inl ⟨List.length_pos_of_mem hmem, Or.inr (pickTyVar_complete tvars _ name hmem)⟩
    | .tcons name [] =>
      have hmem : name ∈ nullaryBaseTypeNames := by
        simpa [inGenLMonoTySupport, List.contains_iff_mem] using h
      by_cases htv : tvars.length > 0
      · exact Or.inl ⟨htv, Or.inl (pickBaseType_complete_nullary hmem)⟩
      · exact Or.inr ⟨htv, pickBaseType_complete_nullary hmem⟩
    | .tcons name (_ :: _) =>
      exact absurd h (by unfold inGenLMonoTySupport; simp)

/-- Support characterization of `genLMonoTy` at depth `n + 1` (inductive step). -/
private theorem genLMonoTy_succ_mem (tvars : List TyIdentifier) (n : Nat) (τ : LMonoTy)
    (ih : ∀ τ, τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars n) ↔
      inGenLMonoTySupport tvars n τ = true) :
    τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars (n + 1)) ↔
      inGenLMonoTySupport tvars (n + 1) τ = true := by
  have hfreq : ∀ (x y : Unit → SPMF LMonoTy)
      (h : 0 < List.sum (List.map Prod.fst [(9, x), (1, y)])),
      τ ∈ SPMF.support (frequency [(9, x), (1, y)] h) ↔
        τ ∈ SPMF.support (x ()) ∨ τ ∈ SPMF.support (y ()) := by
    intro x y h
    rw [mem_support_frequency_iff]
    constructor
    · rintro ⟨w, g, hg, hpos, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg
      rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inl hmem
      · exact Or.inr hmem
    · rintro (hmem | hmem)
      · exact ⟨9, x, by simp, by omega, hmem⟩
      · exact ⟨1, y, by simp, by omega, hmem⟩
  simp only [mem_support_pure_iff, genLMonoTy, mem_support_dite_iff, hfreq, mem_support_oneOf_iff,
             List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
             mem_support_bind_iff]
  constructor
  · intro he
    rcases he with (⟨htv, (hbase | (⟨τ₁, hτ₁, τ₂, hτ₂, rfl⟩ |
                    (⟨τ₁, hτ₁, τ₂, hτ₂, rfl⟩ | (⟨τ₁, hτ₁, rfl⟩ | hftv))))⟩ |
                    ⟨htv, (hbase | (⟨τ₁, hτ₁, τ₂, hτ₂, rfl⟩ |
                    (⟨τ₁, hτ₁, τ₂, hτ₂, rfl⟩ | ⟨τ₁, hτ₁, rfl⟩)))⟩)
    · exact inGenLMonoTySupport_mono tvars 0 (n + 1) τ (Nat.zero_le _) (pickBaseType_mem tvars τ hbase)
    · simp only [inGenLMonoTySupport, LMonoTy.arrow, Bool.and_eq_true]
      exact ⟨(ih τ₁).mp hτ₁, (ih τ₂).mp hτ₂⟩
    · simp only [inGenLMonoTySupport, LMonoTy.map, Bool.and_eq_true]
      exact ⟨(ih τ₁).mp hτ₁, (ih τ₂).mp hτ₂⟩
    · simp only [inGenLMonoTySupport, LMonoTy.seq]
      exact (ih τ₁).mp hτ₁
    · obtain ⟨name, hmem, rfl⟩ := pickTyVar_mem tvars htv _ hftv
      simpa [inGenLMonoTySupport, List.contains_iff_mem] using hmem
    · exact inGenLMonoTySupport_mono tvars 0 (n + 1) τ (Nat.zero_le _) (pickBaseType_mem tvars τ hbase)
    · simp only [inGenLMonoTySupport, LMonoTy.arrow, Bool.and_eq_true]
      exact ⟨(ih τ₁).mp hτ₁, (ih τ₂).mp hτ₂⟩
    · simp only [inGenLMonoTySupport, LMonoTy.map, Bool.and_eq_true]
      exact ⟨(ih τ₁).mp hτ₁, (ih τ₂).mp hτ₂⟩
    · simp only [inGenLMonoTySupport, LMonoTy.seq]
      exact (ih τ₁).mp hτ₁
  · intro h
    by_cases htv : tvars.length > 0
    · left; refine ⟨htv, ?_⟩
      match τ with
      | .bitvec w => exact Or.inl (pickBaseType_complete_bitvec w)
      | .ftvar name =>
        have hmem : name ∈ tvars := by
          simpa [inGenLMonoTySupport, List.contains_iff_mem] using h
        exact Or.inr (Or.inr (Or.inr (Or.inr (pickTyVar_complete tvars htv name hmem))))
      | .tcons name [] =>
        have hmem : name ∈ nullaryBaseTypeNames := by
          simpa [inGenLMonoTySupport, List.contains_iff_mem] using h
        exact Or.inl (pickBaseType_complete_nullary hmem)
      | .tcons name [a] =>
        by_cases hs : name = "Sequence"
        · subst hs
          simp only [inGenLMonoTySupport] at h
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, (ih a).mpr h, rfl⟩)))
        · exact absurd h (by unfold inGenLMonoTySupport; simp [hs])
      | .tcons name [a, b] =>
        by_cases ha : name = "arrow"
        · subst ha
          simp only [inGenLMonoTySupport, Bool.and_eq_true] at h
          exact Or.inr (Or.inl ⟨a, (ih a).mpr h.1, b, (ih b).mpr h.2, rfl⟩)
        · by_cases hm : name = "Map"
          · subst hm
            simp only [inGenLMonoTySupport, Bool.and_eq_true] at h
            exact Or.inr (Or.inr (Or.inl ⟨a, (ih a).mpr h.1, b, (ih b).mpr h.2, rfl⟩))
          · exact absurd h (by unfold inGenLMonoTySupport; simp [ha, hm])
      | .tcons name (_ :: _ :: _ :: _) => exact absurd h (by unfold inGenLMonoTySupport; simp)
    · right; refine ⟨htv, ?_⟩
      match τ with
      | .bitvec w => exact Or.inl (pickBaseType_complete_bitvec w)
      | .ftvar name =>
        have hmem : name ∈ tvars := by
          simpa [inGenLMonoTySupport, List.contains_iff_mem] using h
        exact absurd (List.length_pos_of_mem hmem) htv
      | .tcons name [] =>
        have hmem : name ∈ nullaryBaseTypeNames := by
          simpa [inGenLMonoTySupport, List.contains_iff_mem] using h
        exact Or.inl (pickBaseType_complete_nullary hmem)
      | .tcons name [a] =>
        by_cases hs : name = "Sequence"
        · subst hs
          simp only [inGenLMonoTySupport] at h
          exact Or.inr (Or.inr (Or.inr ⟨a, (ih a).mpr h, rfl⟩))
        · exact absurd h (by unfold inGenLMonoTySupport; simp [hs])
      | .tcons name [a, b] =>
        by_cases ha : name = "arrow"
        · subst ha
          simp only [inGenLMonoTySupport, Bool.and_eq_true] at h
          exact Or.inr (Or.inl ⟨a, (ih a).mpr h.1, b, (ih b).mpr h.2, rfl⟩)
        · by_cases hm : name = "Map"
          · subst hm
            simp only [inGenLMonoTySupport, Bool.and_eq_true] at h
            exact Or.inr (Or.inr (Or.inl ⟨a, (ih a).mpr h.1, b, (ih b).mpr h.2, rfl⟩))
          · exact absurd h (by unfold inGenLMonoTySupport; simp [ha, hm])
      | .tcons name (_ :: _ :: _ :: _) => exact absurd h (by unfold inGenLMonoTySupport; simp)

/-- The Boolean `inGenLMonoTySupport` decides membership in the support of `genLMonoTy`. It holds when
    the type has a simple structure, a depth that is not more than `n`, and only `ftvar` names from
    `tvars`. -/
theorem genLMonoTy_support (tvars : List TyIdentifier) (n : Nat) (τ : LMonoTy) :
    τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars n) ↔
      inGenLMonoTySupport tvars n τ = true := by
  induction n generalizing τ with
  | zero => exact genLMonoTy_zero_mem tvars τ
  | succ n ih => exact genLMonoTy_succ_mem tvars n τ ih

/-- The Boolean filter `inGenLMonoTySupport` is exactly `genLMonoTy`'s support. -/
theorem inGenLMonoTySupport_sound (tvars : List TyIdentifier) :
    ∀ (n : Nat) (τ : LMonoTy), inGenLMonoTySupport tvars n τ = true →
      τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars n) :=
  fun n τ h => (genLMonoTy_support tvars n τ).mpr h


-- ── A generable type: `∃ m, τ ∈ support (genLMonoTy tvars m)` ────────
--
-- Many statements below are indexed by the fact that `genLMonoTy tvars` can give `τ` at some fuel.
-- Such a `τ` is built from the base types, a `bitvec` of any width, an `arrow`, a `Map`, a `Sequence`,
-- and an `ftvar` that comes from `tvars`. Each use writes the statement out, and no definition hides
-- it.
--
-- The existential over the fuel is necessary. The term generator can pass a target type to itself at a
-- fuel that is below the depth of the type. An `app` at the fuel `n + 1` recurses on a function of the
-- type `τ' → τ` at the fuel `n`, and `τ' → τ` can have the depth `n + 1`. Therefore a statement that
-- pins the fuel is false for that recursion.
--
-- The introduction lemmas, the inversion lemmas and the eliminators for this statement are below.
-- The name of each one starts with `genLMonoTy_mem_`.

/-- A type that is generable at the fuel `m` is also generable at each larger fuel. -/
theorem genLMonoTy_mem_mono {tvars : List TyIdentifier} {m m' : Nat} {τ : LMonoTy}
    (hle : m ≤ m') (h : τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) :
    τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m') := by
  rw [genLMonoTy_support] at h ⊢
  exact inGenLMonoTySupport_mono tvars m m' τ hle h

/-- The fuel that membership in the support of `genLMonoTy` gives is an upper limit on
    `monoTyDepth`. -/
theorem genLMonoTy_mem_depth {tvars : List TyIdentifier} {m : Nat} {τ : LMonoTy}
    (h : τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) :
    monoTyDepth τ ≤ m :=
  inGenLMonoTySupport_depth tvars m τ ((genLMonoTy_support tvars m τ).mp h)

/-- `tvars` declares each `ftvar` name of a generable type. -/
theorem genLMonoTy_mem_ftvars {tvars : List TyIdentifier} {m : Nat} {τ : LMonoTy}
    (h : τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) :
    allFtvarsIn tvars τ :=
  inGenLMonoTySupport_ftvars tvars m τ ((genLMonoTy_support tvars m τ).mp h)

-- The introduction lemmas, one for each shape of a generable type. `tvars` and `w` are implicit, so a
-- proof can apply a lemma with no explicit argument.

theorem genLMonoTy_mem_bool {tvars : List TyIdentifier} :
    ∃ m, LMonoTy.bool ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m) :=
  ⟨0, (genLMonoTy_support _ _ _).mpr rfl⟩
theorem genLMonoTy_mem_int {tvars : List TyIdentifier} :
    ∃ m, LMonoTy.int ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m) :=
  ⟨0, (genLMonoTy_support _ _ _).mpr rfl⟩
/-- `genLMonoTy` can draw the string type of every carrier. -/
theorem genLMonoTy_mem_strOf {tvars : List TyIdentifier} {c : Strata.Str.Carrier} :
    ∃ m, LMonoTy.strOf c ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m) := by
  cases c <;> exact ⟨0, (genLMonoTy_support _ _ _).mpr rfl⟩
theorem genLMonoTy_mem_string {tvars : List TyIdentifier} :
    ∃ m, LMonoTy.string ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m) :=
  genLMonoTy_mem_strOf (c := .smt)
theorem genLMonoTy_mem_real {tvars : List TyIdentifier} :
    ∃ m, LMonoTy.real ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m) :=
  ⟨0, (genLMonoTy_support _ _ _).mpr rfl⟩
theorem genLMonoTy_mem_regex {tvars : List TyIdentifier} :
    ∃ m, LMonoTy.regex ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m) :=
  ⟨0, (genLMonoTy_support _ _ _).mpr rfl⟩
theorem genLMonoTy_mem_bitvec {tvars : List TyIdentifier} {w : Nat} :
    ∃ m, LMonoTy.bitvec w ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m) :=
  ⟨0, (genLMonoTy_support _ _ _).mpr rfl⟩
theorem genLMonoTy_mem_ftvar {tvars : List TyIdentifier} {name : TyIdentifier}
    (h : name ∈ tvars) :
    ∃ m, LMonoTy.ftvar name ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m) :=
  ⟨0, (genLMonoTy_support _ _ _).mpr
    (by simpa [inGenLMonoTySupport, List.contains_iff_mem] using h)⟩

theorem genLMonoTy_mem_arrow {tvars : List TyIdentifier} {τ₁ τ₂ : LMonoTy}
    (h₁ : ∃ m, τ₁ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m))
    (h₂ : ∃ m, τ₂ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) :
    ∃ m, LMonoTy.arrow τ₁ τ₂ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m) := by
  obtain ⟨m₁, hm₁⟩ := h₁; obtain ⟨m₂, hm₂⟩ := h₂
  have b₁ := (genLMonoTy_support tvars m₁ τ₁).mp hm₁
  have b₂ := (genLMonoTy_support tvars m₂ τ₂).mp hm₂
  refine ⟨max m₁ m₂ + 1, (genLMonoTy_support _ _ _).mpr ?_⟩
  simp only [inGenLMonoTySupport, LMonoTy.arrow, Bool.and_eq_true]
  exact ⟨inGenLMonoTySupport_mono tvars m₁ (max m₁ m₂) τ₁ (by omega) b₁,
         inGenLMonoTySupport_mono tvars m₂ (max m₁ m₂) τ₂ (by omega) b₂⟩

theorem genLMonoTy_mem_map {tvars : List TyIdentifier} {τ₁ τ₂ : LMonoTy}
    (h₁ : ∃ m, τ₁ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m))
    (h₂ : ∃ m, τ₂ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) :
    ∃ m, LMonoTy.map τ₁ τ₂ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m) := by
  obtain ⟨m₁, hm₁⟩ := h₁; obtain ⟨m₂, hm₂⟩ := h₂
  have b₁ := (genLMonoTy_support tvars m₁ τ₁).mp hm₁
  have b₂ := (genLMonoTy_support tvars m₂ τ₂).mp hm₂
  refine ⟨max m₁ m₂ + 1, (genLMonoTy_support _ _ _).mpr ?_⟩
  simp only [inGenLMonoTySupport, LMonoTy.map, Bool.and_eq_true]
  exact ⟨inGenLMonoTySupport_mono tvars m₁ (max m₁ m₂) τ₁ (by omega) b₁,
         inGenLMonoTySupport_mono tvars m₂ (max m₁ m₂) τ₂ (by omega) b₂⟩

theorem genLMonoTy_mem_seq {tvars : List TyIdentifier} {τ : LMonoTy}
    (h : ∃ m, τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) :
    ∃ m, LMonoTy.seq τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m) := by
  obtain ⟨m, hm⟩ := h
  have b := (genLMonoTy_support tvars m τ).mp hm
  refine ⟨m + 1, (genLMonoTy_support _ _ _).mpr ?_⟩
  simp only [inGenLMonoTySupport, LMonoTy.seq]
  exact b

theorem genLMonoTy_mem_arrow_inv {tvars : List TyIdentifier} {τ₁ τ₂ : LMonoTy}
    (h : ∃ m, LMonoTy.arrow τ₁ τ₂ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) :
    (∃ m, τ₁ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) ∧
      (∃ m, τ₂ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) := by
  obtain ⟨m, hm⟩ := h
  have b := (genLMonoTy_support tvars m (.arrow τ₁ τ₂)).mp hm
  match m with
  | 0 => exact absurd b (by unfold inGenLMonoTySupport; simp [LMonoTy.arrow])
  | k + 1 =>
    simp only [inGenLMonoTySupport, LMonoTy.arrow, Bool.and_eq_true] at b
    exact ⟨⟨k, (genLMonoTy_support tvars k τ₁).mpr b.1⟩,
           ⟨k, (genLMonoTy_support tvars k τ₂).mpr b.2⟩⟩

theorem genLMonoTy_mem_map_inv {tvars : List TyIdentifier} {τ₁ τ₂ : LMonoTy}
    (h : ∃ m, LMonoTy.map τ₁ τ₂ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) :
    (∃ m, τ₁ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) ∧
      (∃ m, τ₂ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) := by
  obtain ⟨m, hm⟩ := h
  have b := (genLMonoTy_support tvars m (.map τ₁ τ₂)).mp hm
  match m with
  | 0 => exact absurd b (by unfold inGenLMonoTySupport; simp [LMonoTy.map])
  | k + 1 =>
    simp only [inGenLMonoTySupport, LMonoTy.map, Bool.and_eq_true] at b
    exact ⟨⟨k, (genLMonoTy_support tvars k τ₁).mpr b.1⟩,
           ⟨k, (genLMonoTy_support tvars k τ₂).mpr b.2⟩⟩

theorem genLMonoTy_mem_seq_inv {tvars : List TyIdentifier} {τ : LMonoTy}
    (h : ∃ m, LMonoTy.seq τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) :
    ∃ m, τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m) := by
  obtain ⟨m, hm⟩ := h
  have b := (genLMonoTy_support tvars m (.seq τ)).mp hm
  match m with
  | 0 => exact absurd b (by unfold inGenLMonoTySupport; simp [LMonoTy.seq])
  | k + 1 =>
    simp only [inGenLMonoTySupport, LMonoTy.seq] at b
    exact ⟨k, (genLMonoTy_support tvars k τ).mpr b⟩

/-- **An induction principle for a generable type.** To use it, write
    `refine genLMonoTy_mem_rec (motive := …) ?bool … ?seq h`, and then give each case. The proof is by
    structural recursion on `τ`, which follows the shape of `inGenLMonoTySupport`. -/
@[elab_as_elim]
theorem genLMonoTy_mem_rec {tvars : List TyIdentifier} {motive : LMonoTy → Prop}
    (bool : motive .bool) (int : motive .int) (string : motive .string)
    (real : motive .real) (regex : motive .regex)
    (bitvec : ∀ w, motive (.bitvec w))
    (ftvar : ∀ name, name ∈ tvars → motive (.ftvar name))
    (arrow : ∀ τ₁ τ₂,
      (∃ m, τ₁ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) →
      (∃ m, τ₂ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) →
      motive τ₁ → motive τ₂ → motive (.arrow τ₁ τ₂))
    (map : ∀ τ₁ τ₂,
      (∃ m, τ₁ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) →
      (∃ m, τ₂ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) →
      motive τ₁ → motive τ₂ → motive (.map τ₁ τ₂))
    (seq : ∀ τ,
      (∃ m, τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) →
      motive τ → motive (.seq τ))
    (strOf : ∀ c, c ≠ .smt → motive (.strOf c))
    {τ : LMonoTy}
    (h : ∃ m, τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) : motive τ := by
  revert h
  induction τ with
  | ftvar name =>
    intro h
    exact ftvar name (allFtvarsIn_ftvar_inv (genLMonoTy_mem_ftvars (Classical.choose_spec h)))
  | bitvec w => intro _; exact bitvec w
  | tcons name args ih =>
    intro h
    match args with
    | [] =>
      obtain ⟨m, hm⟩ := h
      have hmem : name ∈ nullaryBaseTypeNames := by
        simpa [inGenLMonoTySupport, List.contains_iff_mem]
          using (genLMonoTy_support tvars m (.tcons name [])).mp hm
      simp only [nullaryBaseTypeNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact bool
      · exact int
      · exact string
      · exact strOf .codePoints nofun
      · exact strOf .units nofun
      · exact strOf .bytes nofun
      · exact strOf .units32 nofun
      · exact real
      · exact regex
    | [a] =>
      by_cases hs : name = "Sequence"
      · subst hs
        have ha : ∃ m, a ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m) :=
          genLMonoTy_mem_seq_inv h
        exact seq a ha (ih a (by simp) ha)
      · obtain ⟨m, hm⟩ := h
        exact absurd ((genLMonoTy_support tvars m _).mp hm)
          (by unfold inGenLMonoTySupport; simp [hs])
    | [a, b] =>
      by_cases ha : name = "arrow"
      · subst ha
        obtain ⟨h1, h2⟩ := genLMonoTy_mem_arrow_inv h
        exact arrow a b h1 h2 (ih a (by simp) h1) (ih b (by simp) h2)
      · by_cases hm : name = "Map"
        · subst hm
          obtain ⟨h1, h2⟩ := genLMonoTy_mem_map_inv h
          exact map a b h1 h2 (ih a (by simp) h1) (ih b (by simp) h2)
        · obtain ⟨mm, hm'⟩ := h
          exact absurd ((genLMonoTy_support tvars mm _).mp hm')
            (by unfold inGenLMonoTySupport; simp [ha, hm])
    | (_ :: _ :: _ :: _) =>
      obtain ⟨m, hm⟩ := h
      exact absurd ((genLMonoTy_support tvars m _).mp hm)
        (by unfold inGenLMonoTySupport; simp)


/-- **A case-analysis principle for a generable type.** It has the same shape as
    `genLMonoTy_mem_rec`, and it gives no inductive hypothesis. It has no `tcons` case and no datatype
    case, so a structural match on a generable type needs no final arm for the other cases. -/
@[elab_as_elim]
theorem genLMonoTy_mem_cases {tvars : List TyIdentifier} {motive : LMonoTy → Prop}
    (bool : motive .bool) (int : motive .int) (string : motive .string)
    (real : motive .real) (regex : motive .regex)
    (bitvec : ∀ w, motive (.bitvec w))
    (ftvar : ∀ name, name ∈ tvars → motive (.ftvar name))
    (arrow : ∀ τ₁ τ₂,
      (∃ m, τ₁ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) →
      (∃ m, τ₂ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) →
      motive (.arrow τ₁ τ₂))
    (map : ∀ τ₁ τ₂,
      (∃ m, τ₁ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) →
      (∃ m, τ₂ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) →
      motive (.map τ₁ τ₂))
    (seq : ∀ τ,
      (∃ m, τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) → motive (.seq τ))
    (strOf : ∀ c, c ≠ .smt → motive (.strOf c))
    {τ : LMonoTy}
    (h : ∃ m, τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) : motive τ :=
  genLMonoTy_mem_rec bool int string real regex bitvec ftvar
    (fun τ₁ τ₂ h₁ h₂ _ _ => arrow τ₁ τ₂ h₁ h₂)
    (fun τ₁ τ₂ h₁ h₂ _ _ => map τ₁ τ₂ h₁ h₂)
    (fun τ h _ => seq τ h) strOf h

/-- **The support of `genGenerableTy` is exactly the support of `genLMonoTy`.**

    This equality is what lets each proof use the type generator that reads the context in place of
    `genLMonoTy`. `genGenerableTy` is a `frequency` of two branches. Branch (a) is `elements` over the
    types from the context, after the filter `inGenLMonoTySupport tvars n`. Branch (b) is
    `genLMonoTy tvars n` itself. The support of a `frequency` is the union of the supports of its
    branches that have a positive weight. Branch (a) is a subset of branch (b), and branch (b) stays.
    Therefore the union is the support of `genLMonoTy`. Only the *distribution* changes. -/
@[simp]
theorem genGenerableTy_support (fctx : FVarCtx) (octx : OpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (n : Nat) (τ : LMonoTy) :
    τ ∈ SPMF.support (genGenerableTy (G := SPMF) fctx octx tvars bctx n) ↔
      τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars n) := by
  rw [genGenerableTy]
  split
  · rename_i hg
    rw [mem_support_frequency_iff]
    constructor
    · rintro ⟨w, g, hg', _, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg'
      rcases hg' with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · -- drawn from the filtered context types: sound by `inGenLMonoTySupport_sound`
        rw [mem_support_elements_iff] at hmem
        exact inGenLMonoTySupport_sound tvars n τ (List.mem_filter.mp hmem).2
      · exact hmem
    · -- the retained `genLMonoTy` branch has positive weight
      intro hmem
      exact ⟨1, fun () => genLMonoTy tvars n, by simp, by omega, hmem⟩
  · rfl

/-- **The support of `genAppArgTy` is exactly the support of `genLMonoTy`.**

    The argument is the same as for `genGenerableTy_support`, one level further. The filtered branch
    draws the argument type `σ` of a generable function type `σ → τ`, so that both positions of an
    application are inhabitable. Each such `σ` passes `inGenLMonoTySupport tvars n`, and it is
    therefore in the support of `genLMonoTy`. The `genLMonoTy` branch that stays gives the other
    direction, and the fallback branch reduces to `genGenerableTy_support`. -/
@[simp]
theorem genAppArgTy_support (fctx : FVarCtx) (octx : OpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (n : Nat) (τ σ : LMonoTy) :
    σ ∈ SPMF.support (genAppArgTy (G := SPMF) fctx octx tvars bctx n τ) ↔
      σ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars n) := by
  rw [genAppArgTy]
  split
  · rename_i hg
    rw [mem_support_frequency_iff]
    constructor
    · rintro ⟨w, g, hg', _, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg'
      rcases hg' with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · -- drawn from the argument types of generable function types: each passed
        -- `inGenLMonoTySupport`, so it is sound by `inGenLMonoTySupport_sound`
        rw [mem_support_elements_iff] at hmem
        exact inGenLMonoTySupport_sound tvars n σ (List.mem_filter.mp hmem).2
      · exact hmem
    · -- the retained `genLMonoTy` branch has positive weight
      intro hmem
      exact ⟨1, fun () => genLMonoTy tvars n, by simp, by omega, hmem⟩
  · exact genGenerableTy_support fctx octx tvars bctx n σ

-- ── Soundness for genLExpr ────────────────────────────────────────────

-- In Strata, `LMonoTy.bool`, `.int` and `.arrow` are each an `abbrev` for a `tcons`. An example is
-- `abbrev LMonoTy.arrow τ₁ τ₂ := .tcons "arrow" [τ₁, τ₂]`. `genLExpr` matches on a pattern, so the
-- equational lemmas that Lean generates for it name the expanded constructor, which is
-- `LMonoTy.tcons "arrow" [τ₁, τ₂]`, and not the abbreviation. A hypothesis about `genLExpr` can hold
-- the abbreviation instead. `simp only [genLExpr]` then tries to match the expanded form against the
-- abbreviation in the hypothesis. The two terms are definitionally equal, but `simp` and `rw` need
-- syntactic equality. The rewrite lemmas below normalize each abbreviation, so that an equational
-- lemma can match.
/-- Normalize `.bool` abbreviation so `simp [genLExpr]` equation lemmas can match. -/
private theorem norm_bool : LMonoTy.bool = LMonoTy.tcons "bool" [] := rfl
/-- Normalize `.int` abbreviation so `simp [genLExpr]` equation lemmas can match. -/
private theorem norm_int : LMonoTy.int = LMonoTy.tcons "int" [] := rfl
/-- Normalize `.string` abbreviation so `simp [genLExpr]` equation lemmas can match. -/
private theorem norm_string : LMonoTy.string = LMonoTy.tcons "string" [] := rfl
/-- Normalize `.real` abbreviation so `simp [genLExpr]` equation lemmas can match. -/
private theorem norm_real : LMonoTy.real = LMonoTy.tcons "real" [] := rfl
/-- Normalize `.arrow` abbreviation so `simp [genLExpr]` equation lemmas can match. -/
private theorem norm_arrow (τ₁ τ₂ : LMonoTy) :
    LMonoTy.arrow τ₁ τ₂ = LMonoTy.tcons "arrow" [τ₁, τ₂] := rfl
/-- Normalize `.regex` abbreviation so `simp [genLExpr]` equation lemmas can match. -/
private theorem norm_regex : LMonoTy.regex = LMonoTy.tcons "regex" [] := rfl
/-- Normalize `.map` abbreviation so `simp [genLExpr]` equation lemmas can match. -/
private theorem norm_map (τ₁ τ₂ : LMonoTy) :
    LMonoTy.map τ₁ τ₂ = LMonoTy.tcons "Map" [τ₁, τ₂] := rfl
/-- Normalize `.seq` abbreviation so `simp [genLExpr]` equation lemmas can match. -/
private theorem norm_seq (τ : LMonoTy) : LMonoTy.seq τ = LMonoTy.tcons "Sequence" [τ] := rfl

/-- At the string type of every carrier, `genLExprBase` at the depth floor is the shared leaf. -/
private theorem genLExprBase_strOf_zero [Gen G] (fctx : FVarCtx) (octx : OpCtx)
    (pctx : PolyOpCtx) (tvars : List TyIdentifier) (bctx : BVarCtx) (c : Strata.Str.Carrier) :
    genLExprBase (G := G) maxPolyArity fctx octx pctx tvars bctx 0 (.strOf c) =
      genStrCarrierLeaf fctx octx bctx c := by
  cases c <;> (simp only [LMonoTy.strOf, strTyName]; rw [genLExprBase])

/-- At the string type of every carrier, `genLExprBase` above the depth floor is the shared
    compound case with the fixed weights, and `genLExprBase` at the smaller depth for its
    arguments. The default weights of the `string` case are those fixed weights. -/
private theorem genLExprBase_strOf_succ [Gen G] (fctx : FVarCtx) (octx : OpCtx)
    (pctx : PolyOpCtx) (tvars : List TyIdentifier) (bctx : BVarCtx) (n : Nat)
    (c : Strata.Str.Carrier) :
    genLExprBase (G := G) maxPolyArity fctx octx pctx tvars bctx (n + 1) (.strOf c) =
      genStrCarrierNode fctx octx pctx tvars bctx n c strCarrierChoice
        (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) maxPolyArity := by
  cases c <;> (simp only [LMonoTy.strOf, strTyName]; rw [genLExprBase])
  -- The `string` arm passes its own weight lambda, which is `strCarrierChoice` by definition.
  rfl

/-- Case analysis on a type by the constructors that `genLExprBase` has an arm for, the five string
    types in one case, with a last case for every other type, which carries ten facts that rule out
    the named arms. -/
@[elab_as_elim]
theorem lmonoTy_cases_other {motive : LMonoTy → Prop}
    (bool : motive .bool) (int : motive .int)
    (real : motive .real) (regex : motive .regex)
    (bitvec : ∀ w, motive (.bitvec w)) (ftvar : ∀ name, motive (.ftvar name))
    (arrow : ∀ τ₁ τ₂, motive (.arrow τ₁ τ₂)) (map : ∀ τ₁ τ₂, motive (.map τ₁ τ₂))
    (seq : ∀ τ, motive (.seq τ))
    (strOf : ∀ c, motive (.strOf c))
    (other : ∀ τ, (∀ τ₁ τ₂, τ = LMonoTy.tcons "arrow" [τ₁, τ₂] → False) →
      (τ = LMonoTy.tcons "bool" [] → False) → (τ = LMonoTy.tcons "int" [] → False) →
      (∀ nm, τ = LMonoTy.ftvar nm → False) →
      (τ = LMonoTy.tcons "real" [] → False) → (∀ w, τ = LMonoTy.bitvec w → False) →
      (τ = LMonoTy.tcons "regex" [] → False) →
      (∀ τ₁ τ₂, τ = LMonoTy.tcons "Map" [τ₁, τ₂] → False) →
      (∀ σ, τ = LMonoTy.tcons "Sequence" [σ] → False) →
      (∀ c, τ = LMonoTy.strOf c → False) → motive τ)
    (τ : LMonoTy) : motive τ := by
  by_cases hArrow : ∃ τ₁ τ₂, τ = LMonoTy.tcons "arrow" [τ₁, τ₂]
  · obtain ⟨τ₁, τ₂, rfl⟩ := hArrow
    exact arrow τ₁ τ₂
  by_cases hBool : τ = LMonoTy.tcons "bool" []
  · subst hBool; exact bool
  by_cases hInt : τ = LMonoTy.tcons "int" []
  · subst hInt; exact int
  by_cases hFtvar : ∃ nm, τ = LMonoTy.ftvar nm
  · obtain ⟨nm, rfl⟩ := hFtvar
    exact ftvar nm
  by_cases hReal : τ = LMonoTy.tcons "real" []
  · subst hReal; exact real
  by_cases hBitvec : ∃ w, τ = LMonoTy.bitvec w
  · obtain ⟨w, rfl⟩ := hBitvec
    exact bitvec w
  by_cases hRegex : τ = LMonoTy.tcons "regex" []
  · subst hRegex; exact regex
  by_cases hMap : ∃ τ₁ τ₂, τ = LMonoTy.tcons "Map" [τ₁, τ₂]
  · obtain ⟨τ₁, τ₂, rfl⟩ := hMap
    exact map τ₁ τ₂
  by_cases hSeq : ∃ σ, τ = LMonoTy.tcons "Sequence" [σ]
  · obtain ⟨σ, rfl⟩ := hSeq
    exact seq σ
  by_cases hStrOf : ∃ c, τ = LMonoTy.strOf c
  · obtain ⟨c, rfl⟩ := hStrOf
    exact strOf c
  exact other τ (fun τ₁ τ₂ h => hArrow ⟨τ₁, τ₂, h⟩) hBool hInt (fun nm h => hFtvar ⟨nm, h⟩)
    hReal (fun w h => hBitvec ⟨w, h⟩) hRegex (fun τ₁ τ₂ h => hMap ⟨τ₁, τ₂, h⟩)
    (fun σ h => hSeq ⟨σ, h⟩) (fun c h => hStrOf ⟨c, h⟩)

/-- `walk` with the given facts and the facts for the primitive draws of `genLExprBase`
    (`Nat.arbitrary`, `natArbGeom`, `genCarrierUnit`), none of which constrains a term. -/
syntax "walk_prims " "[" term,* "]" : tactic
macro_rules
  | `(tactic| walk_prims [$ts,*]) => `(tactic| walk [$ts,*,
      (true_law (ArbNat.Nat.arbitrary (G := SPMF))).obs,
      (true_law (StrataGenerators.PrimitiveGens.natArbGeom (G := SPMF))).obs,
      fun c => (true_law (StrataGenerators.PrimitiveGens.genCarrierUnit (G := SPMF) c)).obs])

/-- Every expression `genLExprBase` draws has the target type in the binder context; by induction
    on the depth. -/
private theorem genLExprBase_sound_aux (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) :
    ∀ depth bctx τ, IsSoundFor (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx
        depth τ)
      (fun e => HasTypeA' bctx e τ) := by
  -- The `pick*` facts are instantiated at `bctx` inside `walk`: a fact quantified over a variable
  -- that occurs only in its postcondition makes `walk` fail.
  -- The leaves: a constant, a variable or an operator types by its own rule.
  have hB : ∀ bctx τ hv, IsSoundFor (pickBVar (G := SPMF) bctx τ hv) (HasTypeA' bctx · τ) :=
    fun bctx τ hv e he => pickBVar_sound bctx τ hv e he
  have hF : ∀ bctx τ hv, IsSoundFor (pickFVar (G := SPMF) fctx τ hv) (HasTypeA' bctx · τ) :=
    fun _ τ hv e he => pickFVar_sound fctx τ hv e he
  have hO : ∀ bctx τ hv, IsSoundFor (pickOp (G := SPMF) octx τ hv) (HasTypeA' bctx · τ) :=
    fun _ τ hv e he => pickOp_sound octx τ hv e he
  intro depth
  induction depth with
  | zero =>
    intro bctx τ
    rw [IsSoundFor.iff_obs, genLExprBase.eq_def]
    split
    all_goals first
      | (exfalso; omega)
      | (dsimp only [genStrCarrierLeaf]
         walk_prims [(hB bctx _ _).obs, (hF bctx _ _).obs, (hO bctx _ _).obs])
    all_goals first
      | assumption
      | (simp only [LExpr.boolConst, LExpr.intConst, LExpr.strConstOf, LExpr.rationalConst,
          LExpr.bitvecConst]; exact .const rfl)
  | succ n ih =>
    intro bctx τ
    -- The two `Indir` branches, typed by the recursive call at each argument.
    have hI : ∀ σ h, IsSoundFor (genIndir (G := SPMF) octx σ
        (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx n) h)
        (HasTypeA' bctx · σ) :=
      fun σ h e he => StrataGenerators.IndirSupport.genIndir_hasType octx bctx _ _
        (fun σ a ha => ih bctx σ a ha) h e he
    have hP : ∀ σ, IsSoundFor (genIndirPolyCore (G := SPMF) fctx octx pctx bctx σ
        (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx n)
        (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx n σ) maxPolyArity)
            (HasTypeA' bctx · σ) :=
      fun σ e he => StrataGenerators.IndirSupport.genIndirPolyCore_hasType fctx octx pctx bctx _ _ _ _
        (fun σ a ha => ih bctx σ a ha) (fun a ha => ih bctx σ a ha) e he
    -- A drawn type constrains nothing.
    rw [IsSoundFor.iff_obs, genLExprBase.eq_def]
    split
    all_goals first
      | (exfalso; omega)
      | (obtain rfl := Nat.succ.inj ‹_ = Nat.succ _›
         dsimp only [genStrCarrierNode, strCarrierChoice]
         walk_prims [(hB bctx _ _).obs, (hF bctx _ _).obs, (hO bctx _ _).obs,
          (ih _ _).obs, (hI _ _).obs, (hP _).obs,
          fun τ => (true_law (genAppArgTy (G := SPMF) fctx octx tvars bctx n τ)).obs,
          (true_law (genGenerableTy (G := SPMF) fctx octx tvars bctx n)).obs])
    all_goals first
      | assumption
      | (simp only [LExpr.boolConst, LExpr.intConst, LExpr.strConstOf, LExpr.rationalConst,
          LExpr.bitvecConst]; exact .const rfl)
      | (constructor <;> assumption)

/-- Each expression in the support of `genLExprBase` is well-typed. The fallback for a type that the
    generator does not handle is the empty generator, because `default` is `∅`. Therefore the statement
    holds at each `τ`, and not only at a generable one. At a type that the generator does not handle, the
    support is empty and the statement says nothing.

    In an Indir branch, the spine is well-typed because the `.op` node has the type of its annotation,
    and each argument comes from `genLExprBase` at the smaller depth. The recursive call of this theorem
    gives the type of each argument. The IndirPoly branch is the same, and the recursive call also gives
    the fallback. -/
theorem genLExprBase_sound (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier)
    (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy)
    (e : LExpr')
    (he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx depth
        τ)) :
    HasTypeA' bctx e τ :=
  genLExprBase_sound_aux fctx octx pctx tvars depth bctx τ e he

-- ── The support of `Nat.arbitrary` at `SPMF` ───────────────────
--
-- `Nat_arbitrary_support_set` is earlier in this file, beside `pickBitvecWidth`, which draws its width
-- from `Nat.arbitrary`.

/-- Every integer is reachable via a two-branch `oneOf` between `(k : Int)` and `-(k+1)`. -/
private theorem Int_cover (z : Int) :
    (∃ k : Nat, k ∈ SPMF.support (Nat.arbitrary (G := SPMF)) ∧ (↑k : Int) = z) ∨
    (∃ k : Nat, k ∈ SPMF.support (Nat.arbitrary (G := SPMF)) ∧ (-(↑k + 1 : Int)) = z) := by
  cases z with
  | ofNat n => left; exact ⟨n, Nat_arbitrary_support_set n, rfl⟩
  | negSucc n => right; exact ⟨n, Nat_arbitrary_support_set n, by simp [Int.negSucc_eq]⟩

-- The support lemmas below follow the ones in `Basalt.Examples.ArbString`, and they hold for
-- `SPMF` in place of `SPMF`.

/-- Every alphanumeric character is in the support of `Char.arbitrary` at `SPMF`. -/
private theorem Char_arbitrary_support_set (c : Char) (hc : c ∈ alphanumChars) :
    c ∈ SPMF.support (Char.arbitrary (G := SPMF)) := by
  simp only [Char.arbitrary]
  rw [mem_support_elements_iff (show alphanumChars ≠ [] from by decide +kernel)]
  exact hc

/-- Every alphanumeric char-list is in the support of `genAlphanumList` at `SPMF`. -/
private theorem genAlphanumList_support_set (cs : List Char)
    (hcs : ∀ c ∈ cs, c ∈ alphanumChars) :
    cs ∈ SPMF.support (genAlphanumList (G := SPMF)) :=
  -- `genAlphanumList` is `listOf Char.arbitrary`, and `listOf` puts no bound on the length, so the
  -- elementwise fact is the whole obligation. Going through `mem_support_listOf_of_forall` rather
  -- than unfolding `listOf` keeps this proof independent of which choice combinator `listOf`'s body
  -- uses.
  SPMF.mem_support_listOf_of_forall fun c hc => Char_arbitrary_support_set c (hcs c hc)

/-- Every alphanumeric string is in the support of `String.arbitrary` at `SPMF`. -/
private theorem String_arbitrary_support_set (s : String)
    (hs : ∀ c ∈ s.toList, c ∈ alphanumChars) :
    s ∈ SPMF.support (String.arbitrary (G := SPMF)) := by
  simp only [String.arbitrary, mem_support_map_iff]
  refine ⟨s.toList, genAlphanumList_support_set s.toList hs, ?_⟩
  exact String.ofList_toList.symm

-- ── The support of each adversarial primitive generator ──────────────
--
-- `genStrConstOf` and `genBitvecConst` draw from `StrataGenerators.PrimitiveGens`, which gives a
-- string with elements at the carrier boundaries and a bitvector with a bias toward a boundary
-- value. Therefore the agreement property for SMT can reach the cases about the overflow of a
-- bitvector, and the cases about a string and UTF-8.

open StrataGenerators.PrimitiveGens in
/-- Each list whose elements are all in the support of `g` is in the support of `genShortList g`, at
    each length.

    The `listOf` tail branch, which has the weight 1, is the witness, and that is why the branch
    exists. The main branch limits the length to `strMaxLen`, so that branch alone makes this lemma
    false. -/
private theorem genShortList_support_set {α : Type} (g : SPMF α) (l : List α)
    (hl : ∀ a ∈ l, a ∈ SPMF.support g) :
    l ∈ SPMF.support (genShortList g) := by
  rw [genShortList, mem_support_frequency_iff]
  exact ⟨1, fun _ => listOf g, by simp, Nat.one_pos, SPMF.mem_support_listOf_of_forall hl⟩

open StrataGenerators.PrimitiveGens in
/-- Each natural number is in the support of `natArbGeom`. `natArbGeom` is the geometric generator,
    which is a two-branch `oneOf` between `0` and `(· + 1)`. The completeness tail of `genRat` uses it. -/
private theorem natArbGeom_support_set (n : Nat) :
    n ∈ SPMF.support (natArbGeom (G := SPMF)) := by
  induction n with
  | zero =>
    rw [natArbGeom]
    simp
  | succ n ih =>
    rw [natArbGeom]
    simp only [mem_support_oneOf_pair_iff, SPMF.mem_support_bind_iff, SPMF.mem_support_pure_iff]
    right
    exact ⟨n, ih, rfl⟩

open StrataGenerators.PrimitiveGens in
/-- **Each** rational is in the support of `genRat`.

    The tail branch, which has no bound, gives this result. The bounded branch samples uniformly from a
    window, and few of its draws are therefore `0`. A window alone is not complete. The tail reaches each
    `r` through `Rat.mkRat_self : mkRat r.num r.den = r`. The proof splits on the sign of `r.num`, so a
    negative rational outside the window is also reachable. -/
private theorem genRat_support_set (r : Rat) :
    r ∈ SPMF.support (genRat (G := SPMF)) := by
  rw [genRat, mem_support_frequency_iff]
  refine ⟨1, fun _ => do
    let n ← natArbGeom
    let d ← natArbGeom
    oneOf [fun _ => pure (mkRat (n : Int) d), fun _ => pure (mkRat (-(n : Int)) d)],
    by simp, Nat.one_pos, ?_⟩
  simp only [SPMF.mem_support_bind_iff, mem_support_oneOf_pair_iff, SPMF.mem_support_pure_iff]
  refine ⟨r.num.natAbs, natArbGeom_support_set _, r.den, natArbGeom_support_set _, ?_⟩
  rcases Int.natAbs_eq r.num with h | h
  · left; rw [← h]; exact (Rat.mkRat_self r).symm
  · right
    have hneg : -((r.num.natAbs : Int)) = r.num := by omega
    rw [hneg]; exact (Rat.mkRat_self r).symm

/-- Each `n` in the range `[lo, hi]` is in the support of `chooseNat lo hi` at `SPMF`. This is the
    weaker form of a lemma of Basalt: it proves only the direction that the lemmas below need, which
    goes from membership in the range to membership in the support. -/
private theorem chooseNat_support_set {lo hi n : Nat} (h : lo ≤ hi)
    (hn : lo ≤ n ∧ n ≤ hi) :
    n ∈ SPMF.support (chooseNat (G := SPMF) lo hi h) := by
  simp only [chooseNat, SPMF.mem_support_map_iff]
  exact ⟨ULift.up ⟨n, hn⟩, by simp, rfl⟩

open StrataGenerators.PrimitiveGens in
/-- **Each** `BitVec w` is in the support of `genBiasedBitVec w`.

    The uniform fallback branch of `genBiasedBitVec` gives this result. The pool of boundary values is a
    *bias*, and not a restriction, so the generator stays complete. The witness is the second branch,
    which has the weight 1, at `k = bv.toNat`. That value is in range, because `bv.isLt` says that `2^w`
    bounds `BitVec.toNat`. This is why the upper limit of the fallback must be `2^w - 1`, and nothing
    smaller. A smaller limit leaves most values of `bv` with no witness. -/
private theorem genBiasedBitVec_support_set {w : Nat} (bv : BitVec w) :
    bv ∈ SPMF.support (genBiasedBitVec (G := SPMF) w) := by
  rw [genBiasedBitVec, mem_support_frequency_iff]
  refine ⟨1, fun _ => BitVec.ofNat w <$> chooseNat 0 (2 ^ w - 1) (Nat.zero_le _),
    by simp, Nat.one_pos, ?_⟩
  rw [mem_support_map_iff]
  refine ⟨bv.toNat, chooseNat_support_set _ ⟨Nat.zero_le _, ?_⟩, by simp⟩
  exact Nat.le_sub_one_of_lt bv.isLt

-- ── emptyNames predicate ──────────────────────────────────────────────

/-- Each binder name in the expression is the empty string. -/
def emptyNames : LExpr' → Prop
  | .boolConst _ _                  => True
  | .intConst _ _                   => True
  | .bvar _ _                       => True
  | .read _ _ _                     => True
  | .op _ _ _                       => True
  | .abs _ name _ body              => name = "" ∧ emptyNames body
  | .app _ fn arg                   => emptyNames fn ∧ emptyNames arg
  | .ite _ c t e                    => emptyNames c ∧ emptyNames t ∧ emptyNames e
  | .eq _ e₁ e₂                     => emptyNames e₁ ∧ emptyNames e₂
  | .quant _ _ name _ tr body       => name = "" ∧ emptyNames tr ∧ emptyNames body
  | .const _ _                      => True

-- ── termDepth measure ─────────────────────────────────────────────────

/-- The depth of the tree of a term, which is the smallest `depth` parameter at which `genLExpr` can
    give the term. The value agrees with the fuel that the generator uses, for four reasons:
    - Each leaf expression has the depth 0. A leaf is a bound variable, a free variable, an operator or
      a constant.
    - Each compound constructor adds 1. Such a constructor is `abs`, `app`, `ite`, `eq` or `quant`.
    - The generator recurses at `depth - 1` for each child.
    - The `quant` case also adds `monoTyDepth τ`, because the generator calls `genLMonoTy` at
      `depth - 1`, and that call needs `monoTyDepth τ ≤ depth - 1`. -/
def termDepth (bctx : BVarCtx) : LExpr' → Nat
  | .boolConst _ _       => 0
  | .intConst _ _        => 0
  | .bvar _ _            => 0
  | .read _ _ _          => 0
  | .op _ _ _            => 0
  | .abs _ _ (some τ₁) body => termDepth (τ₁ :: bctx) body + 1
  | .app _ fn arg        => max (termDepth bctx fn) (termDepth bctx arg) + 1
  | .ite _ c t e         => max (termDepth bctx c) (max (termDepth bctx t) (termDepth bctx e)) + 1
  | .eq _ e₁ e₂          => max (termDepth bctx e₁) (termDepth bctx e₂) + 1
  | .quant _ _ _ (some τ) tr body =>
      max (monoTyDepth τ) (max (termDepth (τ :: bctx) tr) (termDepth (τ :: bctx) body)) + 1
  | _                     => 0

/-- Each type annotation in an expression is simple, it has a bounded depth, and each of its `ftvar`
    names comes from `tvars`. The parameter `n` falls by 1 at each compound level of the expression,
    which agrees with the fuel that the generator uses. At the level `n + 1`, each intermediate type
    from `genLMonoTy n` has a depth that is not more than `n`, and each subexpression satisfies
    `AllTypesSimple n`. -/
inductive AllTypesSimple (tvars : List TyIdentifier) : Nat → BVarCtx → LExpr' → Prop where
  | boolConst   : AllTypesSimple tvars n bctx (.boolConst genLoc b)
  | intConst    : AllTypesSimple tvars n bctx (.intConst genLoc k)
  | strConst    : AllTypesSimple tvars n bctx (.strConst genLoc s)
  | strConstOf  : AllTypesSimple tvars n bctx (.strConstOf genLoc c s)
  | rationalConst   : (r : Rat) →
                  AllTypesSimple tvars n bctx (.rationalConst genLoc r)
  | bitvecConst : (w : Nat) → (bv : BitVec w) →
                  AllTypesSimple tvars n bctx (.bitvecConst genLoc w bv)
  | bvar      : AllTypesSimple tvars n bctx (.bvar genLoc i)
  | fvar      : AllTypesSimple tvars n bctx (.read genLoc x (some τ))
  | op        : AllTypesSimple tvars n bctx (.op genLoc o (some τ))
  | abs       : τ₁ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars n) →
                AllTypesSimple tvars n (τ₁ :: bctx) body →
                AllTypesSimple tvars (n + 1) bctx (.abs genLoc "" (some τ₁) body)
  | app       : (τ' : LMonoTy) →
                HasTypeA' bctx arg τ' →
                τ' ∈ SPMF.support (genLMonoTy (G := SPMF) tvars n) →
                AllTypesSimple tvars n bctx fn → AllTypesSimple tvars n bctx arg →
                AllTypesSimple tvars (n + 1) bctx (.app genLoc fn arg)
  | ite       : AllTypesSimple tvars n bctx c → AllTypesSimple tvars n bctx t →
                AllTypesSimple tvars n bctx e →
                AllTypesSimple tvars (n + 1) bctx (.ite genLoc c t e)
  | eq        : (τ' : LMonoTy) →
                HasTypeA' bctx e₁ τ' → HasTypeA' bctx e₂ τ' →
                τ' ∈ SPMF.support (genLMonoTy (G := SPMF) tvars n) →
                AllTypesSimple tvars n bctx e₁ → AllTypesSimple tvars n bctx e₂ →
                AllTypesSimple tvars (n + 1) bctx (.eq genLoc e₁ e₂)
  | quant     : τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars n) →
                (τ_tr : LMonoTy) →
                τ_tr ∈ SPMF.support (genLMonoTy (G := SPMF) tvars n) →
                HasTypeA' (τ :: bctx) tr τ_tr →
                AllTypesSimple tvars n (τ :: bctx) tr →
                AllTypesSimple tvars n (τ :: bctx) body →
                AllTypesSimple tvars (n + 1) bctx (.quant genLoc k "" (some τ) tr body)

-- ── termDepth bound for genLExpr ──────────────────────────────────────

open StrataGenerators.IndirSupport in
/-- The `termDepth` of an application spine. The spine adds one level for each argument, above the
    largest depth of the head and of the arguments. Therefore a full application of an operator of the
    arity `k` costs `k` levels, and not one. -/
theorem termDepth_mkApps_le (bctx : BVarCtx) (base : LExpr') (args : List LExpr')
    (d : Nat) (hbase : termDepth bctx base ≤ d)
    (hargs : ∀ a ∈ args, termDepth bctx a ≤ d) :
    termDepth bctx (mkApps base args) ≤ d + args.length := by
  -- The induction is on `args`, and it generalizes the head *and* the bound. After the first
  -- argument, the head is `.app base a` at the bound `d + 1`, and each remaining argument still has the
  -- bound `d`, which is not more than `d + 1`.
  induction args generalizing base d with
  | nil => simpa [mkApps] using hbase
  | cons a rest ih =>
    have hstep : termDepth bctx (LExpr.app genLoc base a) ≤ d + 1 := by
      show max (termDepth bctx base) (termDepth bctx a) + 1 ≤ d + 1
      have := hargs a (by simp)
      omega
    have hrest : ∀ x ∈ rest, termDepth bctx x ≤ d + 1 :=
      fun x hx => Nat.le_trans (hargs x (by simp [hx])) (by omega)
    -- `foldl_cons` gives `mkApps base (a :: rest) = mkApps (.app base a) rest`. The proof rewrites
    -- with that equation and does not unfold `mkApps`, so that the conclusion of the recursive call is
    -- *syntactically* about the same term.
    have hfold : mkApps base (a :: rest) = mkApps (LExpr.app genLoc base a) rest := by
      simp only [mkApps, List.foldl_cons]
    rw [hfold, List.length_cons]
    have hih := ih (LExpr.app genLoc base a) (d + 1) hstep hrest
    -- `hih : … ≤ (d + 1) + rest.length`; the goal is `… ≤ d + (rest.length + 1)`.
    omega

open StrataGenerators.IndirSupport in
/-- The depth budget that the generator needs at the index `depth`, when each level can emit an
    application spine of an arity up to `K`. -/
abbrev genDepthBudget (K depth : Nat) : Nat := depthBudget K depth

/-! ## `termDepth` is bounded by the depth budget

The theorem below is a **soundness** statement: every expression in a generator's support satisfies a
predicate. That is `Basalt`'s `IsSoundFor`, and `Basalt.Walk` proves such a statement by recursion on
the generator's *syntax* — one `@[gen_rule]` lemma per combinator, with `Walk/Match.lean` entering a
`match` alternative by alternative. The proof therefore names no branch of `genLExprBase`: it hands
`walk` one fact per sub-generator and closes the leaves the walk leaves behind by arithmetic.

The facts below are those sub-generator statements. Each is small and each is reused by every arm.
-/

section TermDepthBound

-- `depthBudget`, `opCtxArity`, `le_depthBudget_self` and the two `*_measure_le` lemmas live here.
-- The `open` is a command rather than an `open … in` so that the arm tactics below can name them.
open StrataGenerators.IndirSupport

/-- Generability of a type: that `genLMonoTy` can produce it at some depth. `genLExprBase`'s recursion
    needs this at the type of each recursive call, so it is threaded through the induction. -/
private abbrev GenTy (tvars : List TyIdentifier) (σ : LMonoTy) : Prop :=
  ∃ m, σ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)

/-! ### The variable and operator pools

A leaf from one of these is a `bvar`, a `read` or an `op` node, each of `termDepth` 0 — in *any*
binder context, which is why `bctx` is free of the pool's own context. -/

private theorem pickBVar_termDepth (bc : BVarCtx) (σ : LMonoTy)
    (h : (bvarsOfType bc σ).length > 0) (bctx : BVarCtx) :
    IsSoundFor (pickBVar (G := SPMF) bc σ h) (fun e => termDepth bctx e = 0) := by
  intro e he
  obtain ⟨i, -, rfl⟩ := mem_support_pickBVar_iff.mp he
  rfl

private theorem pickFVar_termDepth (fc : FVarCtx) (σ : LMonoTy)
    (h : (fvarsOfType fc σ).length > 0) (bctx : BVarCtx) :
    IsSoundFor (pickFVar (G := SPMF) fc σ h) (fun e => termDepth bctx e = 0) := by
  intro e he
  obtain ⟨x, -, rfl⟩ := mem_support_pickFVar_iff.mp he
  rfl

private theorem pickOp_termDepth (oc : OpCtx) (σ : LMonoTy)
    (h : (opsOfType oc σ).length > 0) (bctx : BVarCtx) :
    IsSoundFor (pickOp (G := SPMF) oc σ h) (fun e => termDepth bctx e = 0) := by
  intro e he
  obtain ⟨x, -, rfl⟩ := mem_support_pickOp_iff.mp he
  rfl

/-! ### The type draws

`genGenerableTy` and `genAppArgTy` have exactly `genLMonoTy`'s support, so a drawn type is generable
*and* has `monoTyDepth` at most `n`. Both halves are needed: the first feeds the induction hypothesis,
and the second is what the `quant` arm's `termDepth` charges for the binder's type. Passing these as
facts also keeps the walk out of `generableTypesFromCtx`. -/

private theorem genGenerableTy_genTy (fctx : FVarCtx) (octx : OpCtx) (tvars : List TyIdentifier)
    (bc : BVarCtx) (n : Nat) :
    IsSoundFor (genGenerableTy (G := SPMF) fctx octx tvars bc n)
      (fun σ => GenTy tvars σ ∧ monoTyDepth σ ≤ n) :=
  fun σ hσ =>
    have h := (genGenerableTy_support fctx octx tvars bc n σ).mp hσ
    ⟨⟨n, h⟩, genLMonoTy_mem_depth h⟩

private theorem genAppArgTy_genTy (fctx : FVarCtx) (octx : OpCtx) (tvars : List TyIdentifier)
    (bc : BVarCtx) (n : Nat) (τ : LMonoTy) :
    IsSoundFor (genAppArgTy (G := SPMF) fctx octx tvars bc n τ)
      (fun σ => GenTy tvars σ ∧ monoTyDepth σ ≤ n) :=
  fun σ hσ =>
    have h := (genAppArgTy_support fctx octx tvars bc n τ σ).mp hσ
    ⟨⟨n, h⟩, genLMonoTy_mem_depth h⟩

private theorem genLMonoTy_genTy (tvars : List TyIdentifier) (n : Nat) :
    IsSoundFor (genLMonoTy (G := SPMF) tvars n)
      (fun σ => GenTy tvars σ ∧ monoTyDepth σ ≤ n) :=
  fun _ hσ => ⟨⟨n, hσ⟩, genLMonoTy_mem_depth hσ⟩

/-! ### Generability as a rewrite

The induction hypothesis is conditional on its target type being generable, so every use site owes
that condition. Stated as a `simp` rewrite — `True` at a base type, the components' conditions at a
compound one — one `simp_all` discharges every one of them.

Each type comes in two spellings: `LMonoTy.arrow` as `genLExprBase`'s source writes it, and
`.tcons "arrow" [_, _]` as the `norm_*` lemmas leave it. The two are definitionally but not
syntactically equal, and `simp` matches syntactically, so both are here. -/

section generability
variable (tvars : List TyIdentifier)

private theorem genTy_bool : GenTy tvars .bool ↔ True := iff_true_intro genLMonoTy_mem_bool
private theorem genTy_int : GenTy tvars .int ↔ True := iff_true_intro genLMonoTy_mem_int
private theorem genTy_string : GenTy tvars .string ↔ True := iff_true_intro genLMonoTy_mem_string
/-- The string type of every carrier is generable. -/
private theorem genTy_strOf (c : Strata.Str.Carrier) : GenTy tvars (.strOf c) ↔ True :=
  iff_true_intro genLMonoTy_mem_strOf
private theorem genTy_real : GenTy tvars .real ↔ True := iff_true_intro genLMonoTy_mem_real
private theorem genTy_regex : GenTy tvars .regex ↔ True := iff_true_intro genLMonoTy_mem_regex
private theorem genTy_bitvec (w : Nat) : GenTy tvars (.bitvec w) ↔ True :=
  iff_true_intro genLMonoTy_mem_bitvec
private theorem genTy_arrow (a b : LMonoTy) :
    GenTy tvars (.arrow a b) ↔ GenTy tvars a ∧ GenTy tvars b :=
  ⟨genLMonoTy_mem_arrow_inv, fun h => genLMonoTy_mem_arrow h.1 h.2⟩
private theorem genTy_map (a b : LMonoTy) :
    GenTy tvars (.map a b) ↔ GenTy tvars a ∧ GenTy tvars b :=
  ⟨genLMonoTy_mem_map_inv, fun h => genLMonoTy_mem_map h.1 h.2⟩
private theorem genTy_seq (a : LMonoTy) : GenTy tvars (.seq a) ↔ GenTy tvars a :=
  ⟨genLMonoTy_mem_seq_inv, genLMonoTy_mem_seq⟩

private theorem genTy_bool' : GenTy tvars (.tcons "bool" []) ↔ True :=
  iff_true_intro genLMonoTy_mem_bool
private theorem genTy_int' : GenTy tvars (.tcons "int" []) ↔ True :=
  iff_true_intro genLMonoTy_mem_int
private theorem genTy_string' : GenTy tvars (.tcons "string" []) ↔ True :=
  iff_true_intro genLMonoTy_mem_string
private theorem genTy_real' : GenTy tvars (.tcons "real" []) ↔ True :=
  iff_true_intro genLMonoTy_mem_real
private theorem genTy_regex' : GenTy tvars (.tcons "regex" []) ↔ True :=
  iff_true_intro genLMonoTy_mem_regex
private theorem genTy_arrow' (a b : LMonoTy) :
    GenTy tvars (.tcons "arrow" [a, b]) ↔ GenTy tvars a ∧ GenTy tvars b :=
  ⟨genLMonoTy_mem_arrow_inv, fun h => genLMonoTy_mem_arrow h.1 h.2⟩
private theorem genTy_map' (a b : LMonoTy) :
    GenTy tvars (.tcons "Map" [a, b]) ↔ GenTy tvars a ∧ GenTy tvars b :=
  ⟨genLMonoTy_mem_map_inv, fun h => genLMonoTy_mem_map h.1 h.2⟩
private theorem genTy_seq' (a : LMonoTy) :
    GenTy tvars (.tcons "Sequence" [a]) ↔ GenTy tvars a :=
  ⟨genLMonoTy_mem_seq_inv, genLMonoTy_mem_seq⟩

end generability

/-! ### The two arm tactics

`termDepth_arm_zero` and `termDepth_arm_succ` each expose one arm of `genLExprBase`, walk it, and
close the leaves the walk leaves behind. Both are the *same* tactic at every type, which is the point:
no arm needs bespoke reasoning.

`termDepth_arm_succ` takes the induction hypothesis and the two `Indir` facts as arguments because a
`macro` cannot reach a `have` in the caller. -/

/-- Expose `genLExprBase`'s arm at the depth floor, walk it, close the leaves. Every leaf at depth 0
is a constant, a variable, an operator or `default`, each of `termDepth` 0, and the budget there is
0. -/
local macro "termDepth_arm_zero " bctx:term : tactic =>
  `(tactic| (
    try dsimp only
    try simp only [norm_bool, norm_int, norm_string, norm_real, norm_regex, norm_arrow, norm_map,
      norm_seq, genLExprBase]
    rw [IsSoundFor.iff_obs]
    walk_prims [(pickBVar_termDepth _ _ _ $bctx).obs, (pickFVar_termDepth _ _ _ $bctx).obs,
      (pickOp_termDepth _ _ _ $bctx).obs]
    all_goals (first
      | (simp only [termDepth, depthBudget]; omega)
      | (intro a ha; simp only [termDepth, depthBudget] at ha ⊢; omega))))

/-- Expose `genLExprBase`'s arm above the floor, walk it, close the leaves by arithmetic over
`termDepth` and `depthBudget`. `hgen` is the arm's own generability witness: the `IndirPoly` fallback
recurses at the arm's target type. -/
local macro "termDepth_arm_succ " bctx:term ", " ihW:term ", " hIndir:term ", "
    hIndirPoly:term ", " hgen:term : tactic =>
  `(tactic| (
    try dsimp only
    try simp only [norm_bool, norm_int, norm_string, norm_real, norm_regex, norm_arrow, norm_map,
      norm_seq, genLExprBase]
    rw [IsSoundFor.iff_obs]
    walk_prims [(pickBVar_termDepth _ _ _ $bctx).obs, (pickFVar_termDepth _ _ _ $bctx).obs,
      (pickOp_termDepth _ _ _ $bctx).obs, ($ihW _ _).obs,
      (genGenerableTy_genTy _ _ _ _ _).obs, (genAppArgTy_genTy _ _ _ _ _ _).obs,
      (genLMonoTy_genTy _ _).obs, ($hIndir _ _).obs, ($hIndirPoly _ $hgen).obs]
    all_goals (first
      | (simp only [termDepth, depthBudget]; omega)
      | (intros
         simp_all only [termDepth, depthBudget,
           genTy_bool, genTy_int, genTy_string, genTy_strOf, genTy_real, genTy_regex, genTy_bitvec,
           genTy_arrow, genTy_map, genTy_seq,
           genTy_bool', genTy_int', genTy_string', genTy_real', genTy_regex',
           genTy_arrow', genTy_map', genTy_seq',
           and_imp, forall_const, true_implies, and_true, true_and, and_self]
         omega))))

-- This proof runs on the default heartbeat budget, and deliberately carries no `set_option`: the walk
-- is what keeps it there, so an edit that pushes it over should break the build and be looked at
-- rather than be absorbed by a larger number. `#count_heartbeats` reports the current figure.
/-- Every expression `genLExprBase` draws at a generable type has `termDepth` at most
    `depthBudget K depth`, at every binder context; by induction on the depth. -/
private theorem genLExprBase_termDepth_bound_aux (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (K : Nat)
    (hK : 1 ≤ K) (hKops : opCtxArity octx ≤ K) (hKpoly : maxPolyArity ≤ K)
    (hSimpleArgs : ∀ bc σ,
      (∀ (name : String) (argTys : List LMonoTy),
        (name, argTys) ∈ findOpsInCtx octx σ →
        ∀ σ' ∈ argTys, ∃ k, σ' ∈ SPMF.support (genLMonoTy (G := SPMF) tvars k)) ∧
      (∀ (sampledTys : List LMonoTy) (name : String) (argTys : List LMonoTy),
        (name, argTys) ∈ findPolymorphicOps pctx σ
          (generableTypesFromCtx bc fctx octx) sampledTys maxPolyArity →
        ∀ σ' ∈ argTys, ∃ k, σ' ∈ SPMF.support (genLMonoTy (G := SPMF) tvars k))) :
    ∀ depth bctx τ, GenTy tvars τ →
      IsSoundFor (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx depth τ)
        (fun e => termDepth bctx e ≤ depthBudget K depth) := by
  intro depth
  induction depth with
  | zero =>
    intro bctx τ hτ
    -- The five string types share one leaf.
    have hstr : ∀ c, IsSoundFor (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx 0
        (.strOf c))
        (fun e => termDepth bctx e ≤ depthBudget K 0) := by
      intro c
      rw [genLExprBase_strOf_zero fctx octx pctx tvars bctx c]
      dsimp only [genStrCarrierLeaf]
      termDepth_arm_zero bctx
    refine genLMonoTy_mem_cases
      (motive := fun σ => IsSoundFor (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars
          bctx 0 σ)
        (fun e => termDepth bctx e ≤ depthBudget K 0))
      ?bool ?int ?string ?real ?regex ?bitvec ?ftvar ?arrow ?map ?seq ?strOf hτ
    case bool => termDepth_arm_zero bctx
    case int => termDepth_arm_zero bctx
    case string => exact hstr .smt
    case real => termDepth_arm_zero bctx
    case regex => termDepth_arm_zero bctx
    case bitvec => intro w; termDepth_arm_zero bctx
    case ftvar => intro name _; termDepth_arm_zero bctx
    case arrow => intro τ₁ τ₂ _ _; termDepth_arm_zero bctx
    case map => intro τ₁ τ₂ _ _; termDepth_arm_zero bctx
    case seq => intro τ' _; termDepth_arm_zero bctx
    case strOf => intro c _; exact hstr c
  | succ n ih =>
    intro bctx τ hτ
    -- The induction hypothesis with its generability side condition moved into the postcondition. A
    -- `walk` fact may not take a hypothesis, and the condition is owed at the leaf anyway, where the
    -- surrounding type draw has already supplied it.
    have ihW : ∀ bc σ,
        IsSoundFor (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bc n σ)
        (fun e => GenTy tvars σ → termDepth bc e ≤ depthBudget K n) :=
      fun bc σ e he hgen => ih bc σ hgen e he
    -- The `quant` arm charges `monoTyDepth τ'` for the binder's type, and a drawn `τ'` has
    -- `monoTyDepth τ' ≤ n`; this turns that into a bound by the budget.
    have hbud : n ≤ depthBudget K n := le_depthBudget_self K hK n
    -- The measure of an application spine over an `.op` head, which is what both `Indir` rules emit.
    have hspine : ∀ (nm : String) (annot : LMonoTy) (args : List LExpr'),
        (∀ a ∈ args, termDepth bctx a ≤ depthBudget K n) →
        termDepth bctx (mkApps (.op genLoc ⟨nm, ()⟩ (some annot)) args)
          ≤ depthBudget K n + args.length :=
      fun nm annot args hall => termDepth_mkApps_le bctx _ args _ (by simp [termDepth]) hall
    -- The two `Indir` branches, as facts. `genIndir_measure_le` and `genIndirPolyCore_measure_le`
    -- already bound a spine over an abstract measure, the `List.mapM` over the arguments included, so
    -- the walk never has to enter the spine.
    have hIndir : ∀ σ (h : (findOpsInCtx octx σ).length > 0),
        IsSoundFor (genIndir (G := SPMF) octx σ
            (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx n) h)
          (fun e => termDepth bctx e ≤ depthBudget K n + opCtxArity octx) :=
      fun σ h e he =>
        genIndir_measure_le (m := termDepth bctx) (tvars := tvars) octx σ _ (depthBudget K n)
          (hSimpleArgs bctx σ).1 (fun σ' hσ' a ha => ih bctx σ' hσ' a ha) hspine h e he
    have hIndirPoly : ∀ σ, GenTy tvars σ →
        IsSoundFor (genIndirPolyCore (G := SPMF) fctx octx pctx bctx σ
            (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx n)
            (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx n σ) maxPolyArity)
          (fun e => termDepth bctx e ≤ max (depthBudget K n + maxPolyArity) (depthBudget K n)) :=
      fun σ hσ e he =>
        genIndirPolyCore_measure_le (m := termDepth bctx) (tvars := tvars) fctx octx pctx bctx σ
          _ _ maxPolyArity (depthBudget K n) (depthBudget K n) (hSimpleArgs bctx σ).2
          (fun σ' hσ' a ha => ih bctx σ' hσ' a ha) (fun a ha => ih bctx σ hσ a ha) hspine e he
    -- The five string types share one compound case.
    have hstr : ∀ c, GenTy tvars (.strOf c) →
        IsSoundFor (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx (n + 1)
            (.strOf c))
          (fun e => termDepth bctx e ≤ depthBudget K (n + 1)) := by
      intro c hg
      rw [genLExprBase_strOf_succ fctx octx pctx tvars bctx n c]
      dsimp only [genStrCarrierNode, strCarrierChoice]
      termDepth_arm_succ bctx, ihW, hIndir, hIndirPoly, hg
    refine genLMonoTy_mem_cases
      (motive := fun σ => GenTy tvars σ →
        IsSoundFor (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx (n + 1) σ)
          (fun e => termDepth bctx e ≤ depthBudget K (n + 1)))
      ?bool ?int ?string ?real ?regex ?bitvec ?ftvar ?arrow ?map ?seq ?strOf hτ hτ
    case bool => intro hg; termDepth_arm_succ bctx, ihW, hIndir, hIndirPoly, hg
    case int => intro hg; termDepth_arm_succ bctx, ihW, hIndir, hIndirPoly, hg
    case string => exact hstr .smt
    case real => intro hg; termDepth_arm_succ bctx, ihW, hIndir, hIndirPoly, hg
    case regex => intro hg; termDepth_arm_succ bctx, ihW, hIndir, hIndirPoly, hg
    case bitvec => intro w hg; termDepth_arm_succ bctx, ihW, hIndir, hIndirPoly, hg
    case ftvar => intro name _ hg; termDepth_arm_succ bctx, ihW, hIndir, hIndirPoly, hg
    case arrow => intro τ₁ τ₂ _ _ hg; termDepth_arm_succ bctx, ihW, hIndir, hIndirPoly, hg
    case map => intro τ₁ τ₂ _ _ hg; termDepth_arm_succ bctx, ihW, hIndir, hIndirPoly, hg
    case seq => intro τ' _ hg; termDepth_arm_succ bctx, ihW, hIndir, hIndirPoly, hg
    case strOf => intro c _; exact hstr c

open StrataGenerators.IndirSupport in
/-- Every expression `genLExprBase` draws at a generable type has `termDepth` at most
    `depthBudget K depth` (= `depth * K`), for every `K ≥ 1` bounding the operator arities of
    `octx` and `maxPolyArity`. The bound is not `depth`: an application of arity `k` costs `k`, so
    `Int.Add #1 #2` at depth 1 has `termDepth` 2. -/
theorem genLExprBase_termDepth_bound (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx)
    (depth : Nat) (K : Nat)
    (hK : 1 ≤ K) (hKops : opCtxArity octx ≤ K) (hKpoly : maxPolyArity ≤ K)
    -- Each argument type of the two Indir rules must be generable, at each target type. The recursion
    -- bounds the depth of an argument by an application of this theorem at the type of that argument,
    -- and this theorem is indexed by generability.
    --
    -- This is a side condition, and not a theorem. `findOpsInCtx` reads an argument type directly from
    -- an arrow type of `octx`, and `findPolymorphicOps` builds one when it substitutes a sampled type
    -- into a scheme. Nothing in the generator holds either one to a generable type. Therefore an
    -- unusual entry of `octx`, such as a `tcons "Foo"` that the generator does not handle, can make a
    -- rule ask for an argument type that is not generable. `coreMonoOps` and `corePolyOps` fail the
    -- condition: an operator over `Set`, `Triggers` or `TriggerGroup`, such as `Triggers.addGroup`,
    -- takes an argument of one of those types, and the type generator never draws them.
    --
    -- The condition quantifies over the binder context `bc` as well as the target type `σ`. The `abs`
    -- branch and the `quant` branch recurse under an extended binder context, and `bc` goes into
    -- `generableTypesFromCtx`, and therefore into the sampled types of the polymorphic rule.
    (hSimpleArgs : ∀ bc σ,
      (∀ (name : String) (argTys : List LMonoTy),
        (name, argTys) ∈ findOpsInCtx octx σ →
        ∀ σ' ∈ argTys, ∃ k, σ' ∈ SPMF.support (genLMonoTy (G := SPMF) tvars k)) ∧
      (∀ (sampledTys : List LMonoTy) (name : String) (argTys : List LMonoTy),
        (name, argTys) ∈ findPolymorphicOps pctx σ
          (generableTypesFromCtx bc fctx octx) sampledTys maxPolyArity →
        ∀ σ' ∈ argTys, ∃ k, σ' ∈ SPMF.support (genLMonoTy (G := SPMF) tvars k)))
    (τ : LMonoTy) (hτ : ∃ m, τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m))
    (e : LExpr')
    (he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx depth
        τ)) :
    termDepth bctx e ≤ depthBudget K depth :=
  genLExprBase_termDepth_bound_aux fctx octx pctx tvars K hK hKops hKpoly hSimpleArgs
    depth bctx τ hτ e he

end TermDepthBound

-- ── Completeness for genLExpr ─────────────────────────────────────────

/-- An inversion lemma. If `.eq genLoc e₁ e₂` has the type `τ`, then `τ` is `.bool`. -/
private theorem eq_hasType_bool {bctx : BVarCtx} {τ : LMonoTy} {e₁ e₂ : LExpr'}
    (h : HasTypeA' bctx (.eq genLoc e₁ e₂) τ) : τ = .bool := by cases h with | eq _ _ => rfl

/-- An inversion lemma. If `.quant genLoc k name (some qty) tr body` has the type `τ`, then `τ` is
    `.bool`. -/
private theorem quant_hasType_bool {bctx : BVarCtx} {τ : LMonoTy} {k name qty tr body}
    (h : HasTypeA' bctx (.quant genLoc k name (some qty) tr body) τ) : τ = .bool := by
  cases h with | quant _ _ => rfl

/-- A predicate that says two things. Each free-variable name of the expression is in `fctx`, at the
    correct type. Each operator name of the expression is in the factory `F`. -/
def allVarsInCtx (fctx : FVarCtx) (octx : OpCtx) : LExpr' → Prop
  | .boolConst _ _              => True
  | .intConst _ _               => True
  | .bvar _ _                   => True
  | .read _ x (some τ)         => (x.name, τ) ∈ fctx
  | .read _ _ none              => True
  | .op _ o (some τ)           => (o.name, τ) ∈ octx.ops
  | .op _ _ none                => True
  | .abs _ _ _ body             => allVarsInCtx fctx octx body
  | .app _ fn arg               => allVarsInCtx fctx octx fn ∧ allVarsInCtx fctx octx arg
  | .ite _ c t e                =>
    allVarsInCtx fctx octx c ∧ allVarsInCtx fctx octx t ∧ allVarsInCtx fctx octx e
  | .eq _ e₁ e₂                 => allVarsInCtx fctx octx e₁ ∧ allVarsInCtx fctx octx e₂
  | .quant _ _ _ _ tr body      => allVarsInCtx fctx octx tr ∧ allVarsInCtx fctx octx body
  | .const _ _                  => True

/-- A type `σ` is in the support of the sampling step for one type variable inside
    `genIndirPoly`. That step draws a random index into `generableTys`, or it draws a base type with
    `pickBaseType` when the list is empty.

    For an empty list, the side condition is membership in the support of `pickBaseType`, because
    the generator samples any ground base type there. -/
private theorem single_sample_mem (generableTys : List LMonoTy) (σ : LMonoTy)
    (hpos : generableTys.length > 0 → σ ∈ generableTys)
    (hneg : ¬(generableTys.length > 0) →
      σ ∈ SPMF.support (pickBaseType (G := SPMF))) :
    σ ∈ SPMF.support ((fun (_ : Unit) =>
      if hg : generableTys.length > 0 then
        elements generableTys (by apply List.ne_nil_of_length_pos; assumption)
      else pickBaseType) () : SPMF LMonoTy) := by
  by_cases hg : generableTys.length > 0
  · simp only [dite_eq_left hg]
    rw [mem_support_elements_iff]
    exact hpos hg
  · simp only [dite_eq_right hg]
    exact hneg hg

/-- Each element of the sampling step in `genIndirPoly` is a member of `generableTys` when that
    list is not empty, and a base type from `pickBaseType` when it is empty. Therefore a valid list
    of sampled types is in the support of the sampling step. -/
private theorem sampledTys_mem_support (generableTys : List LMonoTy)
    (k : Nat) (sampledTys : List LMonoTy)
    (hLen : sampledTys.length = k)
    (hValid : ∀ σ ∈ sampledTys,
      (generableTys.length > 0 → σ ∈ generableTys) ∧
      (¬(generableTys.length > 0) →
        σ ∈ SPMF.support (pickBaseType (G := SPMF)))) :
    sampledTys ∈ SPMF.support ((List.replicate k ()).mapM (fun _ =>
      if hg : generableTys.length > 0 then
        elements generableTys (by apply List.ne_nil_of_length_pos; assumption)
      else pickBaseType) : SPMF (List LMonoTy)) := by
  induction k generalizing sampledTys with
  | zero =>
    match sampledTys, hLen with
    | [], _ => simp only [List.replicate, List.mapM_nil, SPMF.mem_support_pure_iff]
  | succ k ih =>
    match sampledTys, hLen with
    | a :: rest, hLen' =>
      have hrest : rest.length = k := by simpa using hLen'
      simp only [List.replicate, List.mapM_cons, SPMF.mem_support_bind_iff,
        SPMF.mem_support_pure_iff]
      refine ⟨a, single_sample_mem generableTys a (hValid a (by simp)).1
                  (hValid a (by simp)).2,
              rest, ih rest hrest (fun σ hσ => hValid σ (by simp [hσ])), rfl⟩

/-- A polymorphic operator `name` that `genIndirPolyCore` can draw at the target `τ` with no
    argument applied: some valid list of sampled types makes `findPolymorphicOps` offer the
    operator at the split point 0. The operator node then carries `τ` as its annotation. -/
def PolyLeafAt (maxPolyArity : Nat) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (bctx : BVarCtx)
    (name : String) (τ : LMonoTy) : Prop :=
  ∃ sampledTys : List LMonoTy, sampledTys.length = max maxPolyArity (maxBinders pctx) ∧
    (∀ σ ∈ sampledTys,
      ((generableTypesFromCtx bctx fctx octx).length > 0 →
        σ ∈ generableTypesFromCtx bctx fctx octx) ∧
      (¬((generableTypesFromCtx bctx fctx octx).length > 0) →
        σ ∈ SPMF.support (pickBaseType (G := SPMF)))) ∧
    (name, []) ∈ findPolymorphicOps pctx τ (generableTypesFromCtx bctx fctx octx) sampledTys
        maxPolyArity

/-- An operator node with a type annotation is either an entry of the operator context, or, when
    the depth allows one `genIndirPolyCore` step, a polymorphic leaf at its own annotation. -/
def OpLeafOk (maxPolyArity : Nat) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx) (depth : Nat)
    (bctx : BVarCtx)
    (name : String) (τ : LMonoTy) : Prop :=
  (name, τ) ∈ octx.ops ∨ (1 ≤ depth ∧ PolyLeafAt maxPolyArity fctx octx pctx bctx name τ)

/-- `allVarsInCtx`, where an operator node may also be a polymorphic leaf of `pctx`. The leaf
    needs the generator depth to be positive, and the predicate tracks the depth and the binder
    context as the generator does. -/
def allVarsInCtxP (maxPolyArity : Nat) (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx) :
    Nat → BVarCtx → LExpr' → Prop
  | _, _, .read _ x (some τ)        => (x.name, τ) ∈ fctx
  | d, bctx, .op _ o (some τ)       => OpLeafOk maxPolyArity fctx octx pctx d bctx o.name τ
  | d, bctx, .abs _ _ (some τ₁) body => allVarsInCtxP maxPolyArity fctx octx pctx (d - 1)
      (τ₁ :: bctx) body
  | d, bctx, .abs _ _ none body     => allVarsInCtxP maxPolyArity fctx octx pctx (d - 1) bctx body
  | d, bctx, .app _ fn arg          =>
    allVarsInCtxP maxPolyArity fctx octx pctx (d - 1) bctx fn ∧ allVarsInCtxP maxPolyArity fctx octx
        pctx (d - 1) bctx arg
  | d, bctx, .ite _ c t e           =>
    allVarsInCtxP maxPolyArity fctx octx pctx (d - 1) bctx c ∧ allVarsInCtxP maxPolyArity fctx octx
        pctx (d - 1) bctx t ∧
      allVarsInCtxP maxPolyArity fctx octx pctx (d - 1) bctx e
  | d, bctx, .eq _ e₁ e₂            =>
    allVarsInCtxP maxPolyArity fctx octx pctx (d - 1) bctx e₁ ∧ allVarsInCtxP maxPolyArity fctx octx
        pctx (d - 1) bctx e₂
  | d, bctx, .quant _ _ _ (some τ) tr body =>
    allVarsInCtxP maxPolyArity fctx octx pctx (d - 1) (τ :: bctx) tr ∧
      allVarsInCtxP maxPolyArity fctx octx pctx (d - 1) (τ :: bctx) body
  | d, bctx, .quant _ _ _ none tr body =>
    allVarsInCtxP maxPolyArity fctx octx pctx (d - 1) bctx tr ∧ allVarsInCtxP maxPolyArity fctx octx
        pctx (d - 1) bctx body
  | _, _, _                         => True

/-- A term whose operators and variables are in the contexts, with no polymorphic leaf, satisfies
    the predicate that allows polymorphic leaves, at each depth. -/
theorem allVarsInCtxP_of_allVarsInCtx (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (e : LExpr') (h : allVarsInCtx fctx octx e) :
    ∀ (d : Nat) (bctx : BVarCtx), allVarsInCtxP maxPolyArity fctx octx pctx d bctx e := by
  induction e with
  | const => intros; trivial
  | op m o ty =>
    intro d bctx
    cases ty with
    | none => trivial
    | some τ => exact Or.inl h
  | bvar => intros; trivial
  | read m x ty =>
    intro d bctx
    cases ty with
    | none => trivial
    | some τ => exact h
  | abs m n ty body ih =>
    intro d bctx
    cases ty with
    | none => exact ih h _ _
    | some τ₁ => exact ih h _ _
  | quant m k n ty tr body ih1 ih2 =>
    intro d bctx
    cases ty with
    | none => exact ⟨ih1 h.1 _ _, ih2 h.2 _ _⟩
    | some τ => exact ⟨ih1 h.1 _ _, ih2 h.2 _ _⟩
  | app m fn arg ih1 ih2 => intro d bctx; exact ⟨ih1 h.1 _ _, ih2 h.2 _ _⟩
  | ite m c t f ih1 ih2 ih3 => intro d bctx; exact ⟨ih1 h.1 _ _, ih2 h.2.1 _ _, ih3 h.2.2 _ _⟩
  | eq m a b ih1 ih2 => intro d bctx; exact ⟨ih1 h.1 _ _, ih2 h.2 _ _⟩

/-- At the depth 0 no polymorphic leaf is allowed, so the predicate is `allVarsInCtx`. -/
theorem allVarsInCtx_of_allVarsInCtxP_zero (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (e : LExpr') :
    ∀ (bctx : BVarCtx), allVarsInCtxP maxPolyArity fctx octx pctx 0 bctx e → allVarsInCtx fctx octx
        e := by
  induction e with
  | const m c => intros; cases c <;> exact True.intro
  | op m o ty =>
    intro bctx h
    cases ty with
    | none => exact True.intro
    | some τ =>
      rcases h with h | ⟨h1, _⟩
      · exact h
      · exact absurd h1 (by omega)
  | bvar => intros; exact True.intro
  | read m x ty =>
    intro bctx h
    cases ty with
    | none => exact True.intro
    | some τ => exact h
  | abs m n ty body ih =>
    intro bctx h
    cases ty with
    | none => exact ih _ h
    | some τ₁ => exact ih _ h
  | quant m k n ty tr body ih1 ih2 =>
    intro bctx h
    cases ty with
    | none => exact ⟨ih1 _ h.1, ih2 _ h.2⟩
    | some τ => exact ⟨ih1 _ h.1, ih2 _ h.2⟩
  | app m fn arg ih1 ih2 => intro bctx h; exact ⟨ih1 _ h.1, ih2 _ h.2⟩
  | ite m c t f ih1 ih2 ih3 => intro bctx h; exact ⟨ih1 _ h.1, ih2 _ h.2.1, ih3 _ h.2.2⟩
  | eq m a b ih1 ih2 => intro bctx h; exact ⟨ih1 _ h.1, ih2 _ h.2⟩

open StrataGenerators.IndirSupport in
/-- **The core of `genIndirPoly`, for an entry of `findPolymorphicOps`.** An application of the
    operator of a candidate to arguments drawn from the argument generator is in the support of
    the core, at any target `τ` and any limit on the arity. -/
theorem genIndirPolyCore_mem_support (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (bctx : BVarCtx) (τ : LMonoTy) (genArg : LMonoTy → SPMF LExpr') (fallback : SPMF LExpr')
    (maxPolyArity : Nat) (sampledTys : List LMonoTy)
    (hLen : sampledTys.length = max maxPolyArity (maxBinders pctx))
    (hValid : ∀ σ ∈ sampledTys,
      ((generableTypesFromCtx bctx fctx octx).length > 0 →
        σ ∈ generableTypesFromCtx bctx fctx octx) ∧
      (¬((generableTypesFromCtx bctx fctx octx).length > 0) →
        σ ∈ SPMF.support (pickBaseType (G := SPMF))))
    (name : String) (argTys : List LMonoTy)
    (hEntry : (name, argTys) ∈ findPolymorphicOps pctx τ
      (generableTypesFromCtx bctx fctx octx) sampledTys maxPolyArity)
    (args : List LExpr')
    (hArgs : List.Forall₂ (fun arg σ => arg ∈ SPMF.support (genArg σ)) args argTys) :
    mkApps (.op genLoc ⟨name, ()⟩ (some (argTys.foldr (fun σ acc => LMonoTy.arrow σ acc) τ))) args
      ∈ SPMF.support
        (genIndirPolyCore (G := SPMF) fctx octx pctx bctx τ genArg fallback maxPolyArity) := by
  unfold genIndirPolyCore
  simp only [SPMF.mem_support_bind_iff, SPMF.mem_support_pure_iff, SPMF.mem_support_dite_iff]
  refine ⟨sampledTys, sampledTys_mem_support _ _ _ hLen hValid, ?_⟩
  left
  refine ⟨List.length_pos_of_mem hEntry, (name, argTys), ?_, args, ?_, rfl⟩
  · rw [mem_support_elements_iff]; exact hEntry
  · exact (mem_support_mapM_iff _ argTys args).mpr hArgs

/-- The core of `genIndirPoly` draws a polymorphic leaf of `pctx` at its own annotation, whatever
    the argument generator and the fallback are. -/
theorem genIndirPolyCore_leaf_complete (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (bctx : BVarCtx) (τ : LMonoTy) (genArg : LMonoTy → SPMF LExpr') (fallback : SPMF LExpr') :
    IsCompleteFor (genIndirPolyCore (G := SPMF) fctx octx pctx bctx τ genArg fallback maxPolyArity)
      (fun a => ∃ name, PolyLeafAt maxPolyArity fctx octx pctx bctx name τ ∧
        a = .op genLoc ⟨name, ()⟩ (some τ)) := by
  rintro a ⟨name, ⟨sampledTys, hLen, hValid, hEntry⟩, rfl⟩
  exact genIndirPolyCore_mem_support fctx octx pctx bctx τ genArg fallback maxPolyArity sampledTys
      hLen hValid
    name [] hEntry [] List.Forall₂.nil

-- ── The completeness walk ─────────────────────────────────────────────
--
-- `genLExprBase_complete` unfolds one arm of `genLExprBase`, takes the expression apart, and walks
-- the arm. The walk leaves a disjunction with one disjunct per branch; `pick_or` finds the branch that
-- builds the expression and `close_ex` supplies its witnesses from the hypotheses.

/-- The type generator that reads the context can draw every type that `genLMonoTy` draws. -/
private theorem genGenerableTy_complete (fctx : FVarCtx) (octx : OpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (n : Nat) :
    IsCompleteFor (genGenerableTy (G := SPMF) fctx octx tvars bctx n)
      (· ∈ SPMF.support (genLMonoTy (G := SPMF) tvars n)) :=
  fun _ h => (genGenerableTy_support _ _ _ _ _ _).mpr h

open StrataGenerators.PrimitiveGens in
/-- `Nat.arbitrary` can draw every natural number. -/
private theorem natArbitrary_complete : IsCompleteFor (ArbNat.Nat.arbitrary (G := SPMF)) (fun _ => True) :=
  fun n _ => Nat_arbitrary_support_set n
open StrataGenerators.PrimitiveGens in
/-- `genStrOf c` can draw every string of carrier `c`. The element draw reaches each natural number
    through its geometric branch, and a list that is already below the bound is unchanged by the
    reduction. -/
private theorem genStrOf_complete (c : Strata.Str.Carrier) :
    IsCompleteFor (genStrOf (G := SPMF) c) (fun _ => True) := by
  intro s _
  have hunit : ∀ u : Nat, u ∈ SPMF.support (genCarrierUnit (G := SPMF) c) := by
    intro u
    rw [genCarrierUnit, mem_support_frequency_iff]
    exact ⟨1, fun _ => natArbGeom, by simp, Nat.one_pos, natArbGeom_support_set u⟩
  have hbound : ∀ u ∈ s.val, u < c.bound := Strata.Str.Carrier.wf_iff c s.val |>.mp s.property
  have hmap : s.val.map (· % c.bound) = s.val := by
    conv => rhs; rw [← List.map_id s.val]
    apply List.map_congr_left
    intro u hu
    exact Nat.mod_eq_of_lt (hbound u hu)
  rw [genStrOf, SPMF.mem_support_bind_iff]
  refine ⟨s.val, genShortList_support_set _ _ fun u _ => hunit u, ?_⟩
  rw [SPMF.mem_support_pure_iff]
  apply Strata.Str.StrOf.ext
  rw [Strata.Str.StrOf.val_mk, hmap]

open StrataGenerators.PrimitiveGens in
/-- `genRat` can draw every rational number. -/
private theorem genRat_complete : IsCompleteFor (genRat (G := SPMF)) (fun _ => True) := fun r _ => genRat_support_set r
open StrataGenerators.PrimitiveGens in
/-- `genBiasedBitVec w` can draw every bit vector of width `w`. -/
private theorem genBiasedBitVec_complete (w : Nat) : IsCompleteFor (genBiasedBitVec (G := SPMF) w) (fun _ => True) :=
  fun bv _ => genBiasedBitVec_support_set bv
/-- The empty generator is complete for the postcondition that holds of nothing. -/
private theorem default_complete : IsCompleteFor (default : SPMF LExpr') (fun _ => False) := fun _ h => h.elim
/-- Every integer is `k` or `-1 + -k` for a natural number `k`: the two forms of an integer that
    the integer draw produces, after normalization. -/
private theorem int_cover' (z : Int) : (∃ k : Nat, (k : Int) = z) ∨ ∃ k : Nat, -1 + -(k : Int) = z := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · exact .inl ⟨n, rfl⟩
  · cases n
    · exact .inl ⟨0, rfl⟩
    · rename_i m; exact .inr ⟨m, by push_cast; omega⟩

/-- A string constant of carrier `c` has the string type of `c`, and no other type. -/
private theorem strConstOf_ty {bctx : BVarCtx} {τ : LMonoTy} {c : Strata.Str.Carrier}
    {s : Strata.Str.StrOf c} (h : HasTypeA' bctx (LExpr.strConstOf genLoc c s) τ) :
    τ = LMonoTy.strOf c := by
  cases h
  rfl

open StrataGenerators.PrimitiveGens in
/-- Every string constant of every carrier is in the support of `genLExprBase` at its string
    type, at every depth. -/
private theorem genLExprBase_complete_strConstOf (fctx : FVarCtx) (octx : OpCtx)
    (pctx : PolyOpCtx) (tvars : List TyIdentifier) (bctx : BVarCtx) (n : Nat)
    (c : Strata.Str.Carrier) (s : Strata.Str.StrOf c) :
    LExpr.strConstOf genLoc c s ∈
      SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx n
          (.strOf c)) := by
  have hconst : LExpr.strConstOf genLoc c s ∈ SPMF.support (genStrConstOf (G := SPMF) c) := by
    rw [genStrConstOf, SPMF.mem_support_bind_iff]
    exact ⟨s, genStrOf_complete c s trivial, SPMF.mem_support_pure_iff.mpr rfl⟩
  cases n with
  | zero =>
    rw [genLExprBase_strOf_zero fctx octx pctx tvars bctx c, genStrCarrierLeaf,
      mem_support_oneOf_iff]
    exact ⟨_, List.mem_cons_self .., hconst⟩
  | succ n =>
    rw [genLExprBase_strOf_succ fctx octx pctx tvars bctx n c, genStrCarrierNode,
      strCarrierChoice, mem_support_frequency_iff]
    exact ⟨1, _, List.mem_cons_self .., Nat.one_pos, hconst⟩

/-- A well-typed string constant is in the support of `genLExprBase` at its type, at every
    depth. -/
private theorem genLExprBase_complete_strConst (fctx : FVarCtx) (octx : OpCtx)
    (pctx : PolyOpCtx) (tvars : List TyIdentifier) (bctx : BVarCtx) (n : Nat) (τ : LMonoTy)
    (c : Strata.Str.Carrier) (s : Strata.Str.StrOf c)
    (hwt : HasTypeA' bctx (LExpr.strConstOf genLoc c s) τ) :
    LExpr.strConstOf genLoc c s ∈
      SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx n τ) := by
  obtain rfl := strConstOf_ty hwt
  exact genLExprBase_complete_strConstOf fctx octx pctx tvars bctx n c s

/-- A string type is not the type of booleans. -/
private theorem strOf_ne_bool (c : Strata.Str.Carrier) : LMonoTy.strOf c ≠ LMonoTy.bool := by
  cases c <;> simp [LMonoTy.strOf, strTyName, LMonoTy.bool]

/-- A string type is not a function type. -/
private theorem strOf_ne_arrow (c : Strata.Str.Carrier) (a b : LMonoTy) :
    LMonoTy.strOf c ≠ LMonoTy.arrow a b := by
  cases c <;> simp [LMonoTy.strOf, strTyName, LMonoTy.arrow]

/-- Whether the outermost constructor of a term fixes a type that is not a string type: a
    boolean, integer, rational or bit vector constant, an abstraction, a quantifier or an
    equality. -/
private def notStrHead : LExpr' → Bool
  | .const _ (.intConst _) | .const _ (.boolConst _) | .const _ (.rationalConst _)
  | .const _ (.bitvecConst _ _) => true
  | .abs .. | .quant .. | .eq .. => true
  | _ => false

/-- A term whose outermost constructor fixes a type that is not a string type (`notStrHead`)
    has no string type. -/
private theorem not_hasType_strOf {bctx : BVarCtx} {e : LExpr'} {c : Strata.Str.Carrier}
    (hwt : HasTypeA' bctx e (.strOf c)) (he : notStrHead e = true) : False := by
  generalize hτ : LMonoTy.strOf c = τ at hwt
  cases hwt with
  | const =>
    rename_i k _
    cases k <;> simp_all [notStrHead, LConst.ty, LMonoTy.strOf, LMonoTy.int, LMonoTy.bool,
      LMonoTy.real]
  | abs => exact strOf_ne_arrow _ _ _ hτ
  | quant => exact strOf_ne_bool _ hτ
  | eq => exact strOf_ne_bool _ hτ
  | _ => simp [notStrHead] at he

/-- A type that is the string type of no carrier is not named after a string type. -/
private theorem ne_str_name {τ : LMonoTy} (h : ∀ c, τ = .strOf c → False)
    {n : String} (hτ : τ = .tcons n [])
    (hn : n ∈ ["string", "cpString", "u16String", "u8String", "u32String"]) : False := by
  subst hτ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact h .smt rfl
  · exact h .codePoints rfl
  · exact h .units rfl
  · exact h .bytes rfl
  · exact h .units32 rfl

open Lean Elab Tactic Meta in
/-- Substitute away the second type of a term typed twice, by `HasTypeA_unique`. -/
local elab "unify_types" : tactic => do
  for _ in [0:8] do
    let progress ← withMainContext do
      let hs := (← getLCtx).foldl (fun acc d => if d.isImplementationDetail then acc else acc.push d) #[]
      for h₁ in hs do
        for h₂ in hs do
          if h₁.fvarId == h₂.fvarId then continue
          let some pf ← observing? (mkAppM ``HasTypeA_unique #[h₁.toExpr, h₂.toExpr]) | continue
          let some (_, a, b) := (← inferType pf).eq? | continue
          if ← isDefEq a b then continue
          let some g ← observing? do
            let (fv, g) ← (← (← getMainGoal).assert `hτ (← inferType pf) pf).intro1P
            subst g fv | continue
          replaceMainGoal [g]
          return true
      return false
    unless progress do return

/-- Close an `∃`/`∧` chain whose witnesses are all named by hypotheses, generability by the
    `genLMonoTy_mem_*` lemmas. -/
local macro "close_ex" : tactic => `(tactic| (
  (repeat' first
    | rfl
    | assumption
    | apply genLMonoTy_mem_arrow
    | apply genLMonoTy_mem_map
    | apply genLMonoTy_mem_seq
    | exact genLMonoTy_mem_bool
    | exact genLMonoTy_mem_int
    | exact genLMonoTy_mem_string
    | exact genLMonoTy_mem_strOf
    | exact genLMonoTy_mem_real
    | exact genLMonoTy_mem_regex
    | exact genLMonoTy_mem_bitvec
    | apply genLMonoTy_mem_ftvar
    | apply And.intro
    | apply Exists.intro)
  done))

/-- Close one disjunct of a right-nested disjunction by `close_ex`. -/
local syntax "pick_or" : tactic
local macro_rules
  | `(tactic| pick_or) => `(tactic| first | close_ex | (refine .inl ?_; pick_or) | (refine .inr ?_; pick_or))

set_option hygiene false in
/-- Walk an arm at the depth floor. `hsc` says that the term is no string constant; the string
    constants have their own completeness lemma. -/
local macro "complete_walk_zero " hsc:ident : tactic => `(tactic| (
  rw [SPMF.mem_support_iff_may]
  cases hats <;> (try cases hwt)
  all_goals try (exfalso; exact $hsc ⟨_, _, rfl⟩)
  all_goals try (exfalso; exact not_hasType_strOf hwt rfl)
  all_goals try (exfalso; first
    | exact hArrow _ _ rfl | exact hBool rfl | exact hInt rfl
    | exact hReal rfl | exact hBitvec _ rfl)
  all_goals walk [natArbitrary_complete.obs, (genStrOf_complete _).obs, genRat_complete.obs,
    (genBiasedBitVec_complete _).obs, default_complete.obs]
  all_goals try (exact absurd (HasTypeA_unique hwt (.const rfl)) (by
    simp [LConst.ty, LMonoTy.bool, LMonoTy.int, LMonoTy.string, LMonoTy.strOf, LMonoTy.real,
      LMonoTy.arrow]))
  all_goals simp_all [List.mem_map, bvarsOfType_mem_iff, fvarsOfType_mem_iff, opsOfType_mem_iff,
    ite_prop_iff_or, List.length_pos_iff_exists_mem, allVarsInCtx, LExpr.boolConst, LExpr.intConst,
    LExpr.strConst, LExpr.strConstOf, LExpr.rationalConst, LExpr.bitvecConst, int_cover']
  all_goals first | (cases ‹Bool› <;> simp) | pick_or | aesop (config := { terminal := true })))

/-- Unfold `genLExprBase` at a named type, then walk the arm. -/
local macro "complete_arm_zero " hsc:ident : tactic => `(tactic| (
  simp only [norm_bool, norm_int, norm_real, norm_regex, norm_arrow, norm_map,
    norm_seq, genLExprBase]
  complete_walk_zero $hsc))

set_option hygiene false in
/-- Walk an arm above the depth floor. `hsc` says that the term is no string constant; the
    string constants have their own completeness lemma. -/
local macro "complete_walk_succ " hsc:ident : tactic => `(tactic| (
  rw [SPMF.mem_support_iff_may]
  cases hats <;> (try cases hwt)
  all_goals try (exfalso; exact $hsc ⟨_, _, rfl⟩)
  all_goals try (exfalso; exact not_hasType_strOf hwt rfl)
  all_goals try (exfalso; first
    | exact hArrow _ _ rfl | exact hBool rfl | exact hInt rfl
    | exact hReal rfl | exact hBitvec _ rfl)
  all_goals walk [natArbitrary_complete.obs, (genStrOf_complete _).obs, genRat_complete.obs,
    (genBiasedBitVec_complete _).obs, default_complete.obs, (hC _ _).obs, (hA _).obs, hG.obs,
    (hP _ _).obs]
  all_goals clear hC hA hG hP
  all_goals try (simp only [allVarsInCtxP] at hvars; unfold OpLeafOk at hvars;
                 rcases hvars with hv | ⟨hd, hv⟩)
  all_goals unify_types
  all_goals try (exfalso; have h := LExpr.HasTypeA_to_typeCheck hwt; simp [LExpr.typeCheck, bind, Option.bind] at h; split at h <;> simp_all [LMonoTy.arrow, LMonoTy.bool, LMonoTy.int, LMonoTy.string, LMonoTy.real, LMonoTy.regex, LMonoTy.map, LMonoTy.seq]; done)
  all_goals try (exact absurd (HasTypeA_unique hwt (.const rfl)) (by
    simp [LConst.ty, LMonoTy.bool, LMonoTy.int, LMonoTy.string, LMonoTy.strOf, LMonoTy.real,
      LMonoTy.arrow]))
  all_goals try (exact absurd (eq_hasType_bool hwt) (by simp [LMonoTy.bool, LMonoTy.int, LMonoTy.string, LMonoTy.real, LMonoTy.regex, LMonoTy.arrow, LMonoTy.map, LMonoTy.seq]))
  all_goals try (exact absurd (quant_hasType_bool hwt) (by simp [LMonoTy.bool, LMonoTy.int, LMonoTy.string, LMonoTy.real, LMonoTy.regex, LMonoTy.arrow, LMonoTy.map, LMonoTy.seq]))
  all_goals simp_all [List.mem_map, bvarsOfType_mem_iff, fvarsOfType_mem_iff, opsOfType_mem_iff,
    ite_prop_iff_or, List.length_pos_iff_exists_mem, allVarsInCtxP, emptyNames, termDepth,
    LExpr.boolConst, LExpr.intConst, LExpr.strConst, LExpr.strConstOf, LExpr.rationalConst,
    LExpr.bitvecConst, int_cover']
  all_goals first | (cases ‹Bool› <;> simp) | pick_or | (cases ‹QuantifierKind› <;> pick_or) | aesop (config := { terminal := true })))

/-- Unfold `genLExprBase` at a named type, then walk the arm. -/
local macro "complete_arm_succ " hsc:ident : tactic => `(tactic| (
  simp only [norm_bool, norm_int, norm_real, norm_regex, norm_arrow, norm_map,
    norm_seq, genLExprBase]
  complete_walk_succ $hsc))

set_option maxHeartbeats 1600000 in
/-- `genLExprBase_complete` at the depth floor, where no arm recurses. -/
private theorem genLExprBase_complete_zero (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (τ : LMonoTy)
    (e : LExpr') (hwt : HasTypeA' bctx e τ) (hnames : emptyNames e)
    (hvars : allVarsInCtx fctx octx e) (hats : AllTypesSimple tvars 0 bctx e)
    (hdepth : termDepth bctx e ≤ 0) :
    e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx 0 τ) := by
  by_cases hsc : ∃ c s, e = LExpr.strConstOf genLoc c s
  · obtain ⟨c, s, rfl⟩ := hsc
    exact genLExprBase_complete_strConst fctx octx pctx tvars bctx 0 τ c s hwt
  revert hwt
  refine lmonoTy_cases_other ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?strOf ?other τ
  case strOf =>
    intro c hwt
    rw [genLExprBase_strOf_zero _ _ _ _ _ c]
    unfold genStrCarrierLeaf
    complete_walk_zero hsc
  case other =>
    intro _ hArrow hBool hInt hFtvar hReal hBitvec hRegex hMap hSeq hStrOf hwt
    -- Every arm but the last is for a type that `τ` is not.
    rw [genLExprBase.eq_def]
    split
    all_goals try (exfalso; first
      | omega | exact hArrow _ _ rfl | exact hBool rfl | exact hInt rfl | exact hFtvar _ rfl
      | exact hReal rfl | exact hBitvec _ rfl | exact hRegex rfl | exact hMap _ _ rfl
      | exact hSeq _ rfl | exact ne_str_name hStrOf rfl (by decide))
    all_goals complete_walk_zero hsc
  all_goals (intros; rename_i hwt; complete_arm_zero hsc)

/-- `genLExprBase_complete` above the depth floor at the string type of a carrier, for a term
    that is no string constant. The premises `hC`, `hP` and `hA` say that the smaller-depth
    generator, the polymorphic leaf draw and the argument type draw reach what the walk needs of
    them. -/
private theorem genLExprBase_complete_strOf_succ (fctx : FVarCtx) (octx : OpCtx)
    (pctx : PolyOpCtx) (tvars : List TyIdentifier) (n : Nat) (bctx : BVarCtx)
    (hC : ∀ bctx' σ, IsCompleteFor (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx'
        n σ)
      (fun a => HasTypeA' bctx' a σ ∧ emptyNames a ∧ allVarsInCtxP maxPolyArity fctx octx pctx n
          bctx' a ∧
        AllTypesSimple tvars n bctx' a ∧ termDepth bctx' a ≤ n))
    (hP : ∀ bctx' σ, IsCompleteFor (genIndirPolyCore (G := SPMF) fctx octx pctx bctx' σ
      (genLExprBase maxPolyArity fctx octx pctx tvars bctx' n)
          (genLExprBase maxPolyArity fctx octx pctx tvars bctx' n σ) maxPolyArity)
      (fun a => ∃ name, PolyLeafAt maxPolyArity fctx octx pctx bctx' name σ ∧
        a = .op genLoc ⟨name, ()⟩ (some σ)))
    (hA : ∀ τ, IsCompleteFor (genAppArgTy (G := SPMF) fctx octx tvars bctx n τ)
      (· ∈ SPMF.support (genLMonoTy (G := SPMF) tvars n)))
    (c : Strata.Str.Carrier) (e : LExpr') (hsc : ¬∃ c s, e = LExpr.strConstOf genLoc c s)
    (hwt : HasTypeA' bctx e (.strOf c)) (hnames : emptyNames e)
    (hvars : allVarsInCtxP maxPolyArity fctx octx pctx (n + 1) bctx e)
    (hats : AllTypesSimple tvars (n + 1) bctx e)
    (hdepth : termDepth bctx e ≤ n + 1) :
    e ∈ SPMF.support
      (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx (n + 1) (.strOf c)) := by
  have hG := genGenerableTy_complete fctx octx tvars bctx n
  rw [genLExprBase_strOf_succ fctx octx pctx tvars bctx n c]
  dsimp only [genStrCarrierNode, strCarrierChoice]
  complete_walk_succ hsc

set_option maxHeartbeats 3200000 in
/-- `genLExprBase_complete` above the depth floor, from the statement at the depth below. -/
private theorem genLExprBase_complete_succ (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (n : Nat)
    (ih : ∀ bctx σ e,
      HasTypeA' bctx e σ → emptyNames e → allVarsInCtxP maxPolyArity fctx octx pctx n bctx e →
      AllTypesSimple tvars n bctx e →
      termDepth bctx e ≤ n → e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx
          tvars bctx n σ))
    (bctx : BVarCtx) (τ : LMonoTy)
    (e : LExpr') (hwt : HasTypeA' bctx e τ) (hnames : emptyNames e)
    (hvars : allVarsInCtxP maxPolyArity fctx octx pctx (n + 1) bctx e)
    (hats : AllTypesSimple tvars (n + 1) bctx e)
    (hdepth : termDepth bctx e ≤ n + 1) :
    e ∈ SPMF.support
      (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx (n + 1) τ) := by
  -- The recursive calls, the type draws and their predicates, as completeness facts for the walk.
  have hC : ∀ bctx' σ, IsCompleteFor (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars
      bctx' n σ)
      (fun a => HasTypeA' bctx' a σ ∧ emptyNames a ∧ allVarsInCtxP maxPolyArity fctx octx pctx n
          bctx' a ∧
        AllTypesSimple tvars n bctx' a ∧ termDepth bctx' a ≤ n) :=
    fun bctx' σ a h => ih bctx' σ a h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  have hP : ∀ bctx' σ, IsCompleteFor (genIndirPolyCore (G := SPMF) fctx octx pctx bctx' σ
      (genLExprBase maxPolyArity fctx octx pctx tvars bctx' n)
          (genLExprBase maxPolyArity fctx octx pctx tvars bctx' n σ) maxPolyArity)
      (fun a => ∃ name, PolyLeafAt maxPolyArity fctx octx pctx bctx' name σ ∧
        a = .op genLoc ⟨name, ()⟩ (some σ)) :=
    fun bctx' σ => genIndirPolyCore_leaf_complete fctx octx pctx bctx' σ _ _
  have hA : ∀ τ, IsCompleteFor (genAppArgTy (G := SPMF) fctx octx tvars bctx n τ)
      (· ∈ SPMF.support (genLMonoTy (G := SPMF) tvars n)) :=
    fun τ σ h => (genAppArgTy_support _ _ _ _ _ _ _).mpr h
  have hG := genGenerableTy_complete fctx octx tvars bctx n
  by_cases hsc : ∃ c s, e = LExpr.strConstOf genLoc c s
  · obtain ⟨c, s, rfl⟩ := hsc
    exact genLExprBase_complete_strConst fctx octx pctx tvars bctx (n + 1) τ c s hwt
  revert hwt
  refine lmonoTy_cases_other ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?strOf ?other τ
  case strOf =>
    intro c hwt
    exact genLExprBase_complete_strOf_succ fctx octx pctx tvars n bctx hC hP hA c e hsc hwt
      hnames hvars hats hdepth
  case other =>
    intro _ hArrow hBool hInt hFtvar hReal hBitvec hRegex hMap hSeq hStrOf hwt
    -- Split the arms of `genLExprBase` once, before the walk multiplies the goals by the cases of
    -- `AllTypesSimple`; every arm but the last is for a type that `τ` is not.
    rw [genLExprBase.eq_def]
    split
    all_goals try (exfalso; first
      | omega | exact hArrow _ _ rfl | exact hBool rfl | exact hInt rfl | exact hFtvar _ rfl
      | exact hReal rfl | exact hBitvec _ rfl | exact hRegex rfl | exact hMap _ _ rfl
      | exact hSeq _ rfl | exact ne_str_name hStrOf rfl (by decide))
    all_goals try (obtain rfl := Nat.succ.inj ‹_ = Nat.succ _›)
    all_goals complete_walk_succ hsc
  all_goals (intros; rename_i hwt; complete_arm_succ hsc)

/-- Completeness of `genLExprBase`, where an operator node may also be a polymorphic leaf of
    `pctx` at its own annotation. Each well-typed expression whose `termDepth` is inside the
    depth budget is in the support, at any target type, including a datatype or an abstract type.
    The premise `hdepth` describes the terms that the structural rules reach. -/
theorem genLExprBase_complete_poly (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier)
    (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy)
    (e : LExpr')
    (hwt : HasTypeA' bctx e τ)
    (hnames : emptyNames e)
    (hvars : allVarsInCtxP maxPolyArity fctx octx pctx depth bctx e)
    (hats : AllTypesSimple tvars depth bctx e)
    (hdepth : termDepth bctx e ≤ depth) :
    e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx depth τ) := by
  induction depth generalizing bctx τ e with
  | zero =>
    exact genLExprBase_complete_zero fctx octx pctx tvars bctx τ e hwt hnames
      (allVarsInCtx_of_allVarsInCtxP_zero fctx octx pctx e bctx hvars) hats hdepth
  | succ n ih =>
    exact genLExprBase_complete_succ fctx octx pctx tvars n (fun bctx σ e => ih bctx σ e) bctx τ e
      hwt hnames hvars hats hdepth

/-- Completeness of `genLExprBase`. Each well-typed expression whose `termDepth` is inside the depth
    budget is in the support. The premise `hdepth` describes the terms that the structural rules
    reach. -/
theorem genLExprBase_complete (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier)
    (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy)
    (e : LExpr')
    (hwt : HasTypeA' bctx e τ)
    (hnames : emptyNames e)
    (hvars : allVarsInCtx fctx octx e)
    (hats : AllTypesSimple tvars depth bctx e)
    (hdepth : termDepth bctx e ≤ depth) :
    e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx depth τ) :=
  genLExprBase_complete_poly fctx octx pctx tvars bctx depth τ e hwt hnames
    (allVarsInCtxP_of_allVarsInCtx fctx octx pctx e hvars depth bctx) hats hdepth

open StrataGenerators.PrimitiveGens in
/-- At the string type of every carrier, `genLExprBase` produces some term at every depth and in
    every context: the empty string constant of that carrier is always in its support. Without a
    constant arm, a carrier type with no variables and no operators in scope would have nothing
    to produce. -/
theorem genLExprBase_strOf_support_nonempty (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (n : Nat) (c : Strata.Str.Carrier) :
    (SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx n
        (.strOf c))).Nonempty :=
  ⟨_, genLExprBase_complete_strConstOf fctx octx pctx tvars bctx n c
    (.mk [] (Strata.Str.Carrier.wf_nil c))⟩

-- ── IsSoundAndComplete for genLMonoTy ─────────────────────────────────

/-- `genLMonoTy tvars n` is sound and complete against the decidable filter
    `inGenLMonoTySupport tvars n`. -/
theorem genLMonoTy_isSoundAndComplete {tvars : List TyIdentifier} {n : Nat} :
    IsSoundAndComplete
      (genLMonoTy (G := SPMF) tvars n)
      (fun τ => inGenLMonoTySupport tvars n τ = true) :=
  .intro (fun τ hτ => (genLMonoTy_support tvars n τ).mp hτ)
         (fun τ hτ => (genLMonoTy_support tvars n τ).mpr hτ)

-- ── Quick test ────────────────────────────────────────────────────────

-- This `ToFormat` instance lets the code print a generated `LExpr`. The identifier metadata is
-- `Unit`.
attribute [local instance] unitToFormat

-- Print five random expressions. Two examples of the output are:
-- (if (if #true then #true else #true) then #true else #true)
-- ((λ (bvar:bool) #true) ((λ (bvar:bool) %0) #true))
#guard_msgs(drop warning, drop all) in
#eval (for _ in [:5] do
  IO.println <| Std.format (← genClosedLExpr [] 3) |>.pretty : IO Unit)

-- A draw with a bound variable of the type `ftvar "a"`, which reaches the `ftvar` case.
#guard_msgs(drop warning, drop all) in
#eval (for _ in [:5] do
  IO.println <| Std.format (← genLExpr [] [] [] ["a"] [.ftvar "a"] 3 (.ftvar "a")) |>.pretty : IO Unit)

-- A draw with polymorphic operators, which reaches the IndirPoly rule.
-- id : ∀ a. a → a
-- const : ∀ a b. a → b → a
#guard_msgs(drop warning, drop all) in
#eval (for _ in [:5] do
  let pctx : PolyOpCtx := [
    ("id", .forAll ["a"] (.arrow (.ftvar "a") (.ftvar "a"))),
    ("const", .forAll ["a", "b"] (.arrow (.ftvar "a") (.arrow (.ftvar "b") (.ftvar "a"))))
  ]
  IO.println <| Std.format (← genLExpr [] [] pctx [] [] 3 .bool) |>.pretty : IO Unit)

-- The arity cap filters schemes: at cap 0 the unary `id` gives no candidate at `int`.
/-- info: [] -/
#guard_msgs in
#eval findPolymorphicOps [("id", .forAll ["a"] (.arrow (.ftvar "a") (.ftvar "a")))] .int [.int] [] 0

/-- info: [("id", [Lambda.LMonoTy.tcons "int" []])] -/
#guard_msgs in
#eval findPolymorphicOps [("id", .forAll ["a"] (.arrow (.ftvar "a") (.ftvar "a")))] .int [.int] []
  defaultMaxPolyArity

-- ── Indir rule soundness ─────────────────────────────────────────────

/-- If `argsForResult fullTy τ` is `some args`, then `fullTy` is the arrow type that `args` and `τ`
    build, which is `args.foldr (fun σ acc => .arrow σ acc) τ`. -/
theorem argsForResult_eq (fullTy τ : LMonoTy) (args : List LMonoTy)
    (h : argsForResult fullTy τ = some args) :
    fullTy = args.foldr (fun σ acc => LMonoTy.arrow σ acc) τ := by
  unfold argsForResult at h
  split at h
  · rename_i σ rest
    split at h
    · rename_i args' hrest
      simp at h; subst h
      simp only [List.foldr]
      show LMonoTy.arrow σ rest = LMonoTy.arrow σ (List.foldr _ τ args')
      congr 1
      exact argsForResult_eq rest τ args' hrest
    · simp at h
  · split at h
    · rename_i heq
      have heq' := beq_iff_eq.mp heq
      simp at h; subst h; simp [heq']
    · simp at h
  termination_by sizeOf fullTy

/-- `mkApps` keeps the typing, by one use of the `app` rule for each argument. -/
theorem mkApps_hasType (bctx : BVarCtx) (base : LExpr') (args : List LExpr')
    (argTys : List LMonoTy) (τ : LMonoTy)
    (hbase : HasTypeA' bctx base (argTys.foldr (fun σ acc => LMonoTy.arrow σ acc) τ))
    (hargs : List.Forall₂ (HasTypeA' bctx) args argTys) :
    HasTypeA' bctx (mkApps base args) τ := by
  induction hargs generalizing base with
  | nil => exact hbase
  | cons harg _ ih => exact ih _ (LExpr.HasTypeA.app hbase harg)

-- **The matching completeness of `Constraints.unify` comes from Strata.** The theorem is
-- `Lambda.Constraints_unify_matching_complete`, in `Strata.DL.Lambda.LTyUnifyProps`.
-- `unifyTypes_matching_complete` below uses it directly.

/-- The `unifyTypes` wrapper of the generator is also matching-complete. The proof takes the
    `.ok` and `.error` adapter apart, and it then applies `Constraints_unify_matching_complete`. -/
theorem unifyTypes_matching_complete
    (pat τ : LMonoTy) (S : Lambda.Subst)
    (hdisj  : ∀ v ∈ pat.freeVars, v ∉ τ.freeVars)
    (hmatch : LMonoTy.subst S pat = τ) :
    ∃ Su : Lambda.Subst,
      unifyTypes pat τ = some Su ∧
      LMonoTy.subst Su pat = τ := by
  obtain ⟨si, hunify, hpat⟩ :=
    Constraints_unify_matching_complete pat τ S hdisj hmatch
  exact ⟨si.subst, by simp only [unifyTypes, hunify], hpat⟩

/-- A scope from `z` whose keys are not free in `t` changes nothing. The statement is
    `subst (substScope z ++ Su) t = subst Su t`. The proof uses
    `agree_on_freeVars_implies_subst_eq`. At each free variable of `t`, the new scope gives `none` for
    its `find?`, so both substitutions read the same binding of `Su`.

    The new scope comes as an association list, and `substScope` pushes it, because a scope of a `Subst`
    is a hash map and a list literal cannot write it. `Freshening.find?_substScope_eq_lookup` turns the
    hypothesis about `List.lookup` into the fact about `find?` that the proof needs. -/
theorem subst_substScope_noop (z : List (TyIdentifier × LMonoTy)) (Su : Lambda.Subst)
    (t : LMonoTy) (hz : ∀ v ∈ t.freeVars, z.lookup v = none) :
    LMonoTy.subst (substScope z ++ Su) t = LMonoTy.subst Su t := by
  apply agree_on_freeVars_implies_subst_eq
  intro v hv
  have hnone : Strata.Util.HMap.find? (Strata.Util.HMap.ofList z.reverse) v = none := by
    rw [← Strata.Util.HMaps.find?_single_scope]
    exact (Freshening.find?_substScope_eq_lookup z v).trans (hz v hv)
  simp only [LMonoTy.subst_unfold, substScope, List.cons_append, List.nil_append,
    Strata.Util.HMaps.find?, hnone]

/-- If `v` is free in `t`, and `Su` binds no value to `v`, then `v` is also free in `subst Su t`. The
    proof is by structural induction on `t`.

    The role of this lemma is to show that a sampled type variable in the remaining suffix, which is a
    variable that `Su` leaves open, would also occur in the target type. The disjointness from the
    rename makes that impossible. -/
theorem mem_freeVars_subst_of_find?_none (Su : Lambda.Subst) (t : LMonoTy)
    (v : TyIdentifier) (hv : v ∈ t.freeVars) (hnone : Strata.Util.HMaps.find? Su v = none) :
    v ∈ (LMonoTy.subst Su t).freeVars := by
  induction t with
  | ftvar w =>
    simp only [LMonoTy.freeVars, List.mem_singleton] at hv
    subst hv
    rw [LMonoTy.subst_unfold]
    simp only [hnone, LMonoTy.freeVars, List.mem_singleton]
  | bitvec n => simp only [LMonoTy.freeVars, List.not_mem_nil] at hv
  | tcons name args ih =>
    rw [LMonoTy.subst_unfold]
    have hsub : ∀ (a : LMonoTy), a ∈ args → v ∈ a.freeVars →
        v ∈ LMonoTys.freeVars (args.map (LMonoTy.subst Su)) :=
      fun a ha hva => Freshening.freeVars_mem_of_mem (List.mem_map_of_mem ha) (ih a ha hva)
    have hex : ∃ a ∈ args, v ∈ a.freeVars := by
      clear hsub ih hnone
      induction args with
      | nil =>
        exact absurd hv (by
          rw [show (LMonoTy.tcons name []).freeVars = ([] : List TyIdentifier) from rfl]
          exact List.not_mem_nil)
      | cons hd tl iht =>
        rw [show (LMonoTy.tcons name (hd :: tl)).freeVars
            = hd.freeVars ++ LMonoTys.freeVars tl from rfl] at hv
        rcases List.mem_append.mp hv with h | h
        · exact ⟨hd, List.mem_cons_self, h⟩
        · obtain ⟨a, ha, hva⟩ := iht (by
            rw [show (LMonoTy.tcons name tl).freeVars = LMonoTys.freeVars tl from rfl]; exact h)
          exact ⟨a, List.mem_cons_of_mem _ ha, hva⟩
    obtain ⟨a, ha, hva⟩ := hex
    exact hsub a ha hva

/-- **Two matchers of the same pattern agree at each variable of that pattern.**

    This is the converse of `agree_on_freeVars_implies_subst_eq`. A substitution is a homomorphism.
    Therefore two substitutions that send `t` to the *same* type must send each variable of `t` to the
    same type. The proof is by structural induction on `t`, and the `tcons` case uses
    `List.map_inj_left` on the argument lists.

    This lemma gives the **uniqueness of a matcher**, which `SchemeInstAt` needs. It says nothing about
    most generality, and it needs no theory of a unifier. Two matchers of the same matching problem
    must agree at each variable of the pattern. That fact is what reconciles the unifier output `Su` of
    the generator with the matcher `Sm` of a caller, at each *determined* variable, and it needs no
    result about a most general unifier. -/
theorem subst_agree_of_subst_eq {S₁ S₂ : Lambda.Subst} (t : LMonoTy)
    (h : LMonoTy.subst S₁ t = LMonoTy.subst S₂ t) :
    ∀ v ∈ t.freeVars, LMonoTy.subst S₁ (.ftvar v) = LMonoTy.subst S₂ (.ftvar v) := by
  induction t with
  | ftvar w =>
    intro v hv
    simp only [LMonoTy.freeVars, List.mem_singleton] at hv
    subst hv
    exact h
  | bitvec n => intro v hv; simp only [LMonoTy.freeVars, List.not_mem_nil] at hv
  | tcons name args ih =>
    intro v hv
    rw [LMonoTy.subst_unfold, LMonoTy.subst_unfold] at h
    simp only [LMonoTy.tcons.injEq, true_and] at h
    obtain ⟨a, ha, hva⟩ :=
      Freshening.exists_of_freeVars_mem (show v ∈ LMonoTys.freeVars args from hv)
    exact ih a ha (List.map_inj_left.mp h a ha) v hva

/-- **A sample does no harm to `guard2`.**

    The generator extends the substitution `Su` of the unifier with a scope. That scope binds each
    *open* renamed variable, which is a variable of `findFreeTyVars freshBoundVars Su`, to a random
    sample. `Su` is a matcher for the suffix, and it is not known to be most general.

    The extension does not change the remaining suffix. Such a variable in the suffix would also occur
    in `subst Su leftoverSuffix`, which is `τ`, because `Su` leaves the variable open. The hypothesis
    `hdisjBV` says that each renamed bound variable is not free in `τ`, so that is impossible.
    Therefore the extended substitution still sends the suffix to `τ` itself. This fact is what lets the
    sampling case discharge `guard2` from the conclusion of the matching theorem. -/
theorem extended_subst_guard2 (freshBoundVars : List TyIdentifier) (Su : Lambda.Subst)
    (sampledTys : List LMonoTy) (leftoverSuffix τ : LMonoTy)
    (hSu : LMonoTy.subst Su leftoverSuffix = τ)
    (hdisjBV : ∀ v ∈ freshBoundVars, v ∉ τ.freeVars) :
    LMonoTy.subst (substScope ((findFreeTyVars freshBoundVars Su).zip sampledTys) ++ Su)
      leftoverSuffix = τ := by
  rw [subst_substScope_noop]
  · exact hSu
  · intro v hv
    -- `lookup v = none`. A lookup that gives a value would make `v` a key of the `zip`, and `v` would
    -- then be a renamed bound variable that `Su` leaves open.
    rcases hlk : ((findFreeTyVars freshBoundVars Su).zip sampledTys).lookup v with _ | t
    · rfl
    exfalso
    have hvin : v ∈ findFreeTyVars freshBoundVars Su :=
      (List.of_mem_zip (Freshening.lookup_mem _ _ _ hlk)).1
    unfold findFreeTyVars at hvin
    rw [List.mem_filter] at hvin
    obtain ⟨hbv, hfind⟩ := hvin
    have hnone : Strata.Util.HMaps.find? Su v = none := by simpa using hfind
    have hmemτ : v ∈ (LMonoTy.subst Su leftoverSuffix).freeVars :=
      mem_freeVars_subst_of_find?_none Su leftoverSuffix v hv hnone
    rw [hSu] at hmemτ
    exact hdisjBV v hbv hmemτ

/-- **The bridge from `Sm` to `Su` on the applied prefix.**

    The generator instantiates the applied prefix with its own unifier output, extended by the samples.
    A caller who reasons from the typing judgment instantiates the prefix with a matcher `Sm`. This
    lemma says that the two agree, if the split point is **determined**. The hypothesis `hdet` gives
    that condition: each type variable of the applied prefix also occurs in the remaining suffix.

    Under `hdet`, each prefix variable `v` has two properties:
    - `Su` determines `v`. If it did not, then `v` would also occur in `subst Su suffix`, which is `τ`,
      and the disjointness from the rename makes that impossible. Therefore the scope of the samples
      never applies to the prefix.
    - `Sm v` equals `Su v`, because `Sm` and `Su` are matchers of the *same* matching problem, and they
      therefore agree at each variable of the suffix.

    The proof needs no most general unifier and no limit on the domain of `Su`. The determinacy
    condition is the exact boundary of the statement. At a split point where a variable of the scheme is
    absent from the remaining suffix, the generator picks the instance of that variable by a *random
    sample*, and no theorem can force the sample to agree with the choice of `Sm`. To reach that case
    from a premise at the level of the specification, a proof needs either a limit on the domain of
    `Su`, in the form `keys Su ⊆ FV(suffix) ∪ FV(τ)`, or an existentially bound list of sampled types.
    Strata proves the domain limit inside its own unification proof, and its public theorem does not
    give it. Read the note on `SchemeInstAt`. -/
theorem extended_subst_prefix_of_determined (schemeArgTys : List LMonoTy)
    (retTy τ : LMonoTy) (k : Nat) (Sm Su : Lambda.Subst)
    (freshBoundVars : List TyIdentifier) (sampledTys : List LMonoTy)
    (hdisjSuffix : ∀ v ∈ ((schemeArgTys.drop k).foldr
      (fun σ acc => LMonoTy.arrow σ acc) retTy).freeVars, v ∉ τ.freeVars)
    (hmatch : LMonoTy.subst Sm
      ((schemeArgTys.drop k).foldr (fun σ acc => LMonoTy.arrow σ acc) retTy) = τ)
    (hSu : LMonoTy.subst Su
      ((schemeArgTys.drop k).foldr (fun σ acc => LMonoTy.arrow σ acc) retTy) = τ)
    (hdet : ∀ σ ∈ schemeArgTys.take k, ∀ v ∈ σ.freeVars,
      v ∈ ((schemeArgTys.drop k).foldr
        (fun σ acc => LMonoTy.arrow σ acc) retTy).freeVars) :
    (schemeArgTys.take k).map (LMonoTy.subst Sm)
      = (schemeArgTys.take k).map (LMonoTy.subst
          (substScope ((findFreeTyVars freshBoundVars Su).zip sampledTys) ++ Su)) := by
  -- The two matchers agree at each free variable of the remaining suffix.
  have hagree : ∀ v ∈ ((schemeArgTys.drop k).foldr
      (fun σ acc => LMonoTy.arrow σ acc) retTy).freeVars,
      LMonoTy.subst Sm (.ftvar v) = LMonoTy.subst Su (.ftvar v) :=
    subst_agree_of_subst_eq _ (hmatch.trans hSu.symm)
  -- `Su` determines each variable of the suffix. An open one would also occur in
  -- `subst Su suffix`, which is `τ`, and the disjointness from the rename makes that impossible.
  have hdetermined : ∀ v ∈ ((schemeArgTys.drop k).foldr
      (fun σ acc => LMonoTy.arrow σ acc) retTy).freeVars,
      Strata.Util.HMaps.find? Su v ≠ none := by
    intro v hv hnone
    exact hdisjSuffix v hv (hSu ▸ mem_freeVars_subst_of_find?_none Su _ v hv hnone)
  apply List.map_congr_left
  intro σ hσ
  -- The scope of the samples never applies to a prefix type. Its keys are the variables that `Su`
  -- leaves open, and `Su` determines each prefix variable.
  have hnoop : LMonoTy.subst
      (substScope ((findFreeTyVars freshBoundVars Su).zip sampledTys) ++ Su) σ
      = LMonoTy.subst Su σ := by
    apply subst_substScope_noop
    intro v hv
    rcases hlk : ((findFreeTyVars freshBoundVars Su).zip sampledTys).lookup v with _ | t
    · rfl
    exfalso
    have hvin : v ∈ findFreeTyVars freshBoundVars Su :=
      (List.of_mem_zip (Freshening.lookup_mem _ _ _ hlk)).1
    unfold findFreeTyVars at hvin
    rw [List.mem_filter] at hvin
    exact hdetermined v (hdet σ hσ v hv) (by simpa using hvin.2)
  rw [hnoop]
  exact agree_on_freeVars_implies_subst_eq (fun v hv => hagree v (hdet σ hσ v hv))

/-- **The forward construction of a candidate of `findPolymorphicOps`.**

    This lemma is the existence direction of `findPolymorphicOps_instanceR`. From a scheme in `pctx`, a
    split point `k`, the results of the rename and of the decomposition, and the two guards of the
    `do` block as hypotheses, the pair `(name, concreteArgTys)` is a member of `findPolymorphicOps`. The
    proof only follows the `flatMap`, the `filterMap` and the two guards. The caller discharges the two
    guard hypotheses with `unifyTypes_matching_complete`. -/
theorem findPolymorphicOps_complete
    (pctx : PolyOpCtx) (τ : LMonoTy) (generableTys sampledTys : List LMonoTy)
    (name : String) (boundVars : List TyIdentifier) (monoTy : LMonoTy)
    (hmem : (name, LTy.forAll boundVars monoTy) ∈ pctx)
    (freshBoundVars : List TyIdentifier) (freshMonoTy : LMonoTy)
    (argTys : List LMonoTy) (retTy : LMonoTy) (subst : Lambda.Subst)
    (concreteArgTys : List LMonoTy) (k : Nat) (maxPolyArity : Nat)
    (hfresh : freshenBoundVars boundVars monoTy
      ((LMonoTy.freeVars τ ++ generableTys.flatMap LMonoTy.freeVars).eraseDups)
      = (freshBoundVars, freshMonoTy))
    (hdec : decomposeArrow freshMonoTy = (argTys, retTy))
    (harity : argTys.length ≤ maxPolyArity)
    (hk : k < argTys.length + 1)
    (hunify : unifyTypes
      ((argTys.drop k).foldr (fun σ acc => LMonoTy.arrow σ acc) retTy) τ = some subst)
    (hguard1 : (findFreeTyVars freshBoundVars subst).isEmpty = true
      ∨ (generableTys ≠ []))
    (hguard2 : LMonoTy.subst (substScope ((findFreeTyVars freshBoundVars subst).zip sampledTys) ++ subst)
      ((argTys.drop k).foldr (fun σ acc => LMonoTy.arrow σ acc) retTy) = τ)
    (hcat : concreteArgTys = (argTys.take k).map
      (LMonoTy.subst (substScope ((findFreeTyVars freshBoundVars subst).zip sampledTys) ++ subst))) :
    (name, concreteArgTys) ∈ findPolymorphicOps pctx τ generableTys sampledTys maxPolyArity := by
  unfold findPolymorphicOps
  rw [List.mem_flatMap]
  refine ⟨(name, LTy.forAll boundVars monoTy), hmem, ?_⟩
  simp only [hfresh, hdec]
  rw [ite_eq_right (by omega), List.mem_filterMap]
  refine ⟨k, List.mem_range.mpr hk, ?_⟩
  -- Discharge the `do` block over `Option`. First resolve the bind of the unification, and then both
  -- guards.
  rw [hunify]
  simp only [bind, Option.bind, guard, pure]
  rw [ite_eq_left (by
    rcases hguard1 with h | h
    · simp [h]
    · simp [List.isEmpty_iff, h])]
  rw [ite_eq_left (by rw [beq_iff_eq]; exact hguard2)]
  rw [hcat]

/-- The inversion of `mkApps_hasType`. A well-typed application spine `mkApps base args : τ` gives a
    list of argument types `argTys`. Then `base` has the curried arrow type `argTys.foldr arrow τ`, and
    each argument is well-typed at its own type in `argTys`.

    `isPolyApp_of_hasType` uses this lemma to recover, from a typing derivation, the concrete argument
    types that `findPolymorphicOps` gave. The `.app` rule of the typing judgment removes one arrow for
    each applied argument, and the induction builds `argTys` from the outermost argument. -/
theorem mkApps_hasType_inv (bctx : BVarCtx) (base : LExpr') (args : List LExpr')
    (τ : LMonoTy)
    (hwt : HasTypeA' bctx (mkApps base args) τ) :
    ∃ argTys : List LMonoTy,
      HasTypeA' bctx base (argTys.foldr (fun σ acc => LMonoTy.arrow σ acc) τ) ∧
      List.Forall₂ (HasTypeA' bctx) args argTys := by
  induction args generalizing base with
  | nil =>
    -- `mkApps base [] = base`, so `base` has the type `τ`, and there is no arrow to remove.
    exact ⟨[], hwt, .nil⟩
  | cons a as ih =>
    -- `mkApps base (a :: as) = mkApps (.app genLoc base a) as`.
    obtain ⟨argTys', hbase', hargs'⟩ := ih (.app genLoc base a) hwt
    -- Invert the application at the head. Then `base` has the type `aty → (argTys'.foldr arrow τ)`,
    -- and `a` has the type `aty`. The type `aty` stays implicit, and unification finds it from `hfn`
    -- against the goal.
    cases hbase' with
    | app hfn harg => exact ⟨_ :: argTys', hfn, .cons harg hargs'⟩

/-- `argTys.foldr arrow τ` is injective in `argTys` **when the two lists have the same length**. It is
    not injective without that condition, because `[a].foldr arrow (b → c)` and `[a, b].foldr arrow c`
    are the same type.

    `isPolyApp_of_hasType` uses this lemma to identify the argument types from the typing derivation
    with the concrete argument types that `findPolymorphicOps` gives. Both lists fold to the same
    annotation, and both have the length of the argument list. -/
theorem foldr_arrow_inj_of_length_eq (as bs : List LMonoTy) (τ : LMonoTy)
    (hlen : as.length = bs.length)
    (heq : as.foldr (fun σ acc => LMonoTy.arrow σ acc) τ
         = bs.foldr (fun σ acc => LMonoTy.arrow σ acc) τ) :
    as = bs := by
  induction as generalizing bs with
  | nil => cases bs with
    | nil => rfl
    | cons b bs => simp at hlen
  | cons a as ih => cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.foldr_cons] at heq
      -- The goal is `arrow a (…) = arrow b (…)`, and `arrow` is `tcons "arrow" [·, ·]`. Unfold it, and
      -- then the injectivity of `tcons` splits the goal into the head and the tail.
      simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true,
        true_and] at heq
      obtain ⟨hhd, htl⟩ := heq
      subst hhd
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [ih bs hlen htl]

/-- If `findOpsInCtx octx τ` holds `(name, argTys)`, then `octx.ops` holds
    `(name, argTys.foldr arrow τ)`, and `argTys` has one element or more. -/
private theorem findOpsInCtx_mem {octx : OpCtx} {τ : LMonoTy}
    {name : String} {argTys : List LMonoTy}
    (h : (name, argTys) ∈ findOpsInCtx octx τ) :
    (name, argTys.foldr (fun σ acc => LMonoTy.arrow σ acc) τ) ∈ octx.ops ∧ argTys ≠ [] := by
  simp only [findOpsInCtx, List.mem_filterMap] at h
  obtain ⟨⟨n, ty⟩, hmem, hfilt⟩ := h
  simp only at hfilt
  split at hfilt
  · rename_i arg args hargs
    simp only [Option.some.injEq, Prod.mk.injEq] at hfilt
    obtain ⟨rfl, rfl⟩ := hfilt
    refine ⟨?_, List.cons_ne_nil _ _⟩
    have heq := argsForResult_eq ty τ (arg :: args) hargs
    rw [heq] at hmem
    exact hmem
  · simp at hfilt

-- ── Well-kindedness of the generated types ──────────────────────────

/-- The arities that a context must register for the twelve type constructors that a generable type
    can name; the five string types share one field. Each type that the generators build is
    generable, so this predicate is the whole content of the `signatureWellKinded` field of the
    typing specification of a function and of a procedure. Such a field asks that each type of the
    signature is well-kinded in the context `C`, which means that each type constructor is applied
    at the arity that `C.knownTypes` records for it.

    A bitvector needs no entry, because `.bitvec n` is its own `LMonoTy` constructor and it gives no
    pair to `getTypeConsArities`. `coreContextSimpleTyArities` discharges this predicate for the Strata
    Core context. -/
structure SimpleTyArities (C : LContext CoreLParams) : Prop where
  bool : C.knownTypes["bool"]? = some 0
  int : C.knownTypes["int"]? = some 0
  strings : ∀ c, C.knownTypes[strTyName c]? = some 0
  real : C.knownTypes["real"]? = some 0
  regex : C.knownTypes["regex"]? = some 0
  arrow : C.knownTypes["arrow"]? = some 2
  map : C.knownTypes["Map"]? = some 2
  seq : C.knownTypes["Sequence"]? = some 1

/-- **A generable type is well-kinded in each context that registers the arities.** The proof is by
    induction on the type. Each constructor gives exactly one pair to `getTypeConsArities`, at its own
    arity, together with the pairs of its arguments. -/
theorem genLMonoTy_mem_wellKindedTy {C : LContext CoreLParams} (hC : SimpleTyArities C)
    {tvars : List TyIdentifier} :
    ∀ {ty : LMonoTy},
      (∃ m, ty ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) →
      C.WellKindedTy ty := by
  intro ty hTy
  -- The hypothesis is an `∃`, so `induction … using` cannot see the target. A `refine` against the
  -- eliminator can see it.
  refine genLMonoTy_mem_rec (motive := fun ty => C.WellKindedTy ty)
    ?bool ?int ?string ?real ?regex ?bitvec ?ftvar ?arrow ?map ?seq ?strOf hTy
  all_goals unfold LContext.WellKindedTy LMonoTy.WellKinded
  case bool | int | string | real | regex =>
    intro ref n hn
    simp only [LMonoTy.bool, LMonoTy.int, LMonoTy.string, LMonoTy.real, LMonoTy.regex,
      getTypeConsArities, List.flatMap_nil, List.length_nil, List.mem_singleton,
      Prod.mk.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    first
      | exact hC.bool | exact hC.int | exact hC.strings .smt | exact hC.real | exact hC.regex
  case strOf =>
    intro c _ ref n hn
    simp only [LMonoTy.strOf, getTypeConsArities, List.flatMap_nil, List.length_nil,
      List.mem_singleton, Prod.mk.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact hC.strings c
  case bitvec => intro w ref n hn; simp [getTypeConsArities] at hn
  case ftvar => intro name _ ref n hn; simp [getTypeConsArities] at hn
  case arrow =>
    intro τ₁ τ₂ _ _ ih₁ ih₂ ref n hn
    simp only [LMonoTy.arrow, getTypeConsArities, List.length_cons, List.length_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append,
      Prod.mk.injEq] at hn
    rcases hn with ⟨rfl, rfl⟩ | hn | hn
    · exact hC.arrow
    · exact ih₁ ref n hn
    · exact ih₂ ref n hn
  case map =>
    intro τ₁ τ₂ _ _ ih₁ ih₂ ref n hn
    simp only [LMonoTy.map, getTypeConsArities, List.length_cons, List.length_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append,
      Prod.mk.injEq] at hn
    rcases hn with ⟨rfl, rfl⟩ | hn | hn
    · exact hC.map
    · exact ih₁ ref n hn
    · exact ih₂ ref n hn
  case seq =>
    intro τ _ ih ref n hn
    simp only [LMonoTy.seq, getTypeConsArities, List.length_cons, List.length_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      Prod.mk.injEq] at hn
    rcases hn with ⟨rfl, rfl⟩ | hn
    · exact hC.seq
    · exact ih ref n hn

-- ── The support of `genKnownTy` ─────────────────────────────────────

/-- A type constructor name is nullary in the list that `genKnownLeaf` filters
    exactly when `kt` registers it at arity 0. -/
private theorem mem_nullary_iff (kt : Lambda.KnownTypes) (name : String) :
    name ∈ ((Std.HashMap.toList kt).filter (·.2 == 0)).map Prod.fst ↔ kt[name]? = some 0 := by
  constructor
  · intro h
    obtain ⟨⟨n, k⟩, hfilt, rfl⟩ := List.mem_map.mp h
    obtain ⟨hmem, hk⟩ := List.mem_filter.mp hfilt
    simp only [beq_iff_eq] at hk
    have hget := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem
    rw [hk] at hget
    exact hget
  · intro h
    refine List.mem_map.mpr ⟨(name, 0), List.mem_filter.mpr ⟨?_, by simp⟩, rfl⟩
    exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h

/-- `genKnownLeaf` draws exactly the bitvectors, the type variables of `tvars`
    and the nullary type constructors of `kt`. -/
private theorem mem_support_genKnownLeaf_iff (kt : Lambda.KnownTypes) (tvars : List TyIdentifier)
    (τ : LMonoTy) :
    τ ∈ SPMF.support (genKnownLeaf (G := SPMF) kt tvars) ↔
      (∃ w, τ = .bitvec w) ∨ (∃ a ∈ tvars, τ = .ftvar a) ∨
        ∃ name, kt[name]? = some 0 ∧ τ = .tcons name [] := by
  unfold genKnownLeaf
  rw [mem_support_oneOf_iff (List.cons_ne_nil _ _)]
  have hnull := mem_nullary_iff kt
  generalize ((Std.HashMap.toList kt).filter (·.2 == 0)).map Prod.fst = nullary at hnull ⊢
  by_cases htv : tvars.length > 0 <;> by_cases hn : nullary ≠ []
  · have hne : tvars ≠ [] := List.ne_nil_of_length_pos htv
    simp only [htv, hn, dite_true, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, ne_eq, not_false_eq_true,
      mem_support_map_iff, mem_support_elements_iff hn]
    constructor
    · rintro (h | h | ⟨a, ha, rfl⟩)
      · exact Or.inl (pickBitvecWidth_mem _ h)
      · obtain ⟨name, hm, rfl⟩ := pickTyVar_mem tvars htv τ h
        exact Or.inr (Or.inl ⟨name, hm, rfl⟩)
      · exact Or.inr (Or.inr ⟨a, (hnull a).mp ha, rfl⟩)
    · rintro (⟨w, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨name, hk, rfl⟩)
      · exact Or.inl (pickBitvecWidth_complete w)
      · exact Or.inr (Or.inl (pickTyVar_complete tvars htv a ha))
      · exact Or.inr (Or.inr ⟨name, (hnull name).mpr hk, rfl⟩)
  · have hnil : nullary = [] := not_not.mp hn
    simp only [htv, hn, dite_true, dite_false, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro (h | h)
      · exact Or.inl (pickBitvecWidth_mem _ h)
      · obtain ⟨name, hm, rfl⟩ := pickTyVar_mem tvars htv τ h
        exact Or.inr (Or.inl ⟨name, hm, rfl⟩)
    · rintro (⟨w, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨name, hk, rfl⟩)
      · exact Or.inl (pickBitvecWidth_complete w)
      · exact Or.inr (pickTyVar_complete tvars htv a ha)
      · have hin := (hnull name).mpr hk
        rw [hnil] at hin
        exact absurd hin List.not_mem_nil
  · have hnilT : tvars = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [htv, hn, dite_true, dite_false, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, ne_eq, not_false_eq_true, mem_support_map_iff,
      mem_support_elements_iff hn, List.nil_append]
    constructor
    · rintro (h | ⟨a, ha, rfl⟩)
      · exact Or.inl (pickBitvecWidth_mem _ h)
      · exact Or.inr (Or.inr ⟨a, (hnull a).mp ha, rfl⟩)
    · rintro (⟨w, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨name, hk, rfl⟩)
      · exact Or.inl (pickBitvecWidth_complete w)
      · rw [hnilT] at ha
        exact absurd ha List.not_mem_nil
      · exact Or.inr ⟨name, (hnull name).mpr hk, rfl⟩
  · have hnilT : tvars = [] := List.length_eq_zero_iff.mp (by omega)
    have hnil : nullary = [] := not_not.mp hn
    simp only [htv, hn, dite_false, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left,
      List.append_nil]
    constructor
    · intro h
      exact Or.inl (pickBitvecWidth_mem _ h)
    · rintro (⟨w, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨name, hk, rfl⟩)
      · exact pickBitvecWidth_complete w
      · rw [hnilT] at ha
        exact absurd ha List.not_mem_nil
      · have hin := (hnull name).mpr hk
        rw [hnil] at hin
        exact absurd hin List.not_mem_nil

/-- At size `n + 1`, `genKnownTy` draws a leaf, or a type constructor of `kt`
    other than `bitvec` applied to as many arguments as its arity, each drawn
    at size `n`. -/
private theorem mem_support_genKnownTy_succ_iff (kt : Lambda.KnownTypes)
    (tvars : List TyIdentifier) (n : Nat) (τ : LMonoTy) :
    τ ∈ SPMF.support (genKnownTy (G := SPMF) kt tvars (n + 1)) ↔
      τ ∈ SPMF.support (genKnownLeaf (G := SPMF) kt tvars) ∨
        ∃ name args, kt[name]? = some args.length ∧ args ≠ [] ∧ name ≠ "bitvec" ∧
          (∀ a ∈ args, a ∈ SPMF.support (genKnownTy (G := SPMF) kt tvars n)) ∧
          τ = .tcons name args := by
  have hcomp : ∀ name k, (name, k) ∈ (Std.HashMap.toList kt).filter
      (fun kc => kc.2 != 0 && kc.1 != "bitvec") ↔
      kt[name]? = some k ∧ k ≠ 0 ∧ name ≠ "bitvec" := by
    intro name k
    simp only [List.mem_filter, Std.HashMap.mem_toList_iff_getElem?_eq_some, Bool.and_eq_true,
      bne_iff_ne, ne_eq, and_assoc]
  rw [genKnownTy.eq_2]
  split
  · rename_i hne
    rw [mem_support_frequency_iff]
    constructor
    · rintro ⟨w, g, hg, _, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg
      rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inl hmem
      · simp only [mem_support_bind_iff, mem_support_pure_iff, mem_support_vectorOf_iff] at hmem
        obtain ⟨kc, hkc, args, ⟨hlen, hargs⟩, rfl⟩ := hmem
        rw [mem_support_elements_iff hne] at hkc
        have hk : kt[kc.1]? = some kc.2 ∧ kc.2 ≠ 0 ∧ kc.1 ≠ "bitvec" := (hcomp kc.1 kc.2).mp hkc
        refine Or.inr ⟨kc.1, args, ?_, ?_, hk.2.2, hargs, rfl⟩
        · rw [hlen]; exact hk.1
        · intro hnil
          rw [hnil] at hlen
          exact hk.2.1 hlen.symm
    · rintro (hleaf | ⟨name, args, hk, hargs0, hbv, hargs, rfl⟩)
      · exact ⟨2, _, List.mem_cons_self, by omega, hleaf⟩
      · refine ⟨1, _, List.mem_cons_of_mem _ List.mem_cons_self, by omega, ?_⟩
        simp only [mem_support_bind_iff, mem_support_pure_iff, mem_support_vectorOf_iff]
        have hlen0 : args.length ≠ 0 := fun h => hargs0 (List.length_eq_zero_iff.mp h)
        exact ⟨(name, args.length), (mem_support_elements_iff hne).mpr
          ((hcomp name args.length).mpr ⟨hk, hlen0, hbv⟩), args, ⟨rfl, hargs⟩, rfl⟩
  · rename_i hnil
    have hnil' : (Std.HashMap.toList kt).filter
        (fun kc => kc.2 != 0 && kc.1 != "bitvec") = [] := not_not.mp hnil
    constructor
    · intro h
      exact Or.inl h
    · rintro (hleaf | ⟨name, args, hk, hargs0, hbv, _, _⟩)
      · exact hleaf
      · have hlen0 : args.length ≠ 0 := fun h => hargs0 (List.length_eq_zero_iff.mp h)
        have hin := (hcomp name args.length).mpr ⟨hk, hlen0, hbv⟩
        rw [hnil'] at hin
        exact absurd hin List.not_mem_nil

/-- A leaf that `genKnownLeaf` draws is also drawn by `genKnownTy` at every
    size. -/
private theorem genKnownLeaf_mem_genKnownTy (kt : Lambda.KnownTypes)
    (tvars : List TyIdentifier) {τ : LMonoTy}
    (h : τ ∈ SPMF.support (genKnownLeaf (G := SPMF) kt tvars)) (n : Nat) :
    τ ∈ SPMF.support (genKnownTy (G := SPMF) kt tvars n) := by
  cases n with
  | zero => exact h
  | succ n => exact (mem_support_genKnownTy_succ_iff kt tvars n τ).mpr (Or.inl h)

/-- A type that `genKnownTy` draws at one size is drawn at every larger size. -/
theorem genKnownTy_mem_mono (kt : Lambda.KnownTypes) (tvars : List TyIdentifier) {m m' : Nat}
    (hle : m ≤ m') {τ : LMonoTy}
    (h : τ ∈ SPMF.support (genKnownTy (G := SPMF) kt tvars m)) :
    τ ∈ SPMF.support (genKnownTy (G := SPMF) kt tvars m') := by
  have hstep : ∀ k τ, τ ∈ SPMF.support (genKnownTy (G := SPMF) kt tvars k) →
      τ ∈ SPMF.support (genKnownTy (G := SPMF) kt tvars (k + 1)) := by
    intro k
    induction k with
    | zero => exact fun τ h => genKnownLeaf_mem_genKnownTy kt tvars h 1
    | succ k ih =>
      intro τ h
      rcases (mem_support_genKnownTy_succ_iff kt tvars k τ).mp h with
        hleaf | ⟨name, args, hk, hne, hbv, hargs, rfl⟩
      · exact genKnownLeaf_mem_genKnownTy kt tvars hleaf (k + 2)
      · exact (mem_support_genKnownTy_succ_iff kt tvars (k + 1) _).mpr
          (Or.inr ⟨name, args, hk, hne, hbv, fun a ha => ih a (hargs a ha), rfl⟩)
  induction hle with
  | refl => exact h
  | step _ ih => exact hstep _ _ ih

/-- A type that `genKnownTy kt tvars` draws mentions only type variables of
    `tvars` and is well-kinded: each type constructor in it is applied at the
    arity that `kt` registers. It never applies `bitvec` to arguments: a
    bitvector appears only as `.bitvec w`. -/
theorem genKnownTy_sound (kt : Lambda.KnownTypes) (tvars : List TyIdentifier) :
    ∀ (n : Nat) (τ : LMonoTy), τ ∈ SPMF.support (genKnownTy (G := SPMF) kt tvars n) →
      allFtvarsIn tvars τ ∧ LMonoTy.WellKinded (fun name => kt[name]?) τ ∧
        ∀ k, ("bitvec", k + 1) ∉ getTypeConsArities τ := by
  have hleaf : ∀ τ, τ ∈ SPMF.support (genKnownLeaf (G := SPMF) kt tvars) →
      allFtvarsIn tvars τ ∧ LMonoTy.WellKinded (fun name => kt[name]?) τ ∧
        ∀ k, ("bitvec", k + 1) ∉ getTypeConsArities τ := by
    intro τ h
    -- A bitvector and a type variable have no type constructor, so no arities.
    have hnone : ∀ t : LMonoTy, ((∃ w, t = .bitvec w) ∨ ∃ a, t = .ftvar a) →
        ∀ (ref : String) (k : Nat), (ref, k) ∉ getTypeConsArities t := by
      rintro t (⟨w, rfl⟩ | ⟨a, rfl⟩) ref k hmem <;>
        simp only [getTypeConsArities, List.not_mem_nil] at hmem
    rcases (mem_support_genKnownLeaf_iff kt tvars τ).mp h with
      ⟨w, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨name, hk, rfl⟩
    · have hfvw : allFtvarsIn tvars (.bitvec w) := by simp only [allFtvarsIn]
      have hnw := hnone _ (Or.inl ⟨w, rfl⟩)
      exact ⟨hfvw, fun ref k hmem => absurd hmem (hnw ref k),
        fun k hmem => hnw "bitvec" (k + 1) hmem⟩
    · have hfva : allFtvarsIn tvars (.ftvar a) := by simpa only [allFtvarsIn] using ha
      have hna := hnone _ (Or.inr ⟨a, rfl⟩)
      exact ⟨hfva, fun ref k hmem => absurd hmem (hna ref k),
        fun k hmem => hna "bitvec" (k + 1) hmem⟩
    · have hfvc : allFtvarsIn tvars (.tcons name []) := by
        simp only [allFtvarsIn, List.not_mem_nil, false_imp_iff, implies_true]
      refine ⟨hfvc, ?_, ?_⟩
      · intro ref k hmem
        simp only [getTypeConsArities, List.flatMap_nil, List.length_nil, List.mem_singleton,
          Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        exact hk
      · intro k hmem
        simp only [getTypeConsArities, List.flatMap_nil, List.length_nil, List.mem_singleton,
          Prod.mk.injEq] at hmem
        omega
  intro n
  induction n with
  | zero => exact hleaf
  | succ n ih =>
    intro τ h
    rcases (mem_support_genKnownTy_succ_iff kt tvars n τ).mp h with
      hl | ⟨name, args, hk, _, hbv, hargs, rfl⟩
    · exact hleaf τ hl
    · have hfvt : allFtvarsIn tvars (.tcons name args) := by
        simp only [allFtvarsIn]
        exact fun a ha => (ih a (hargs a ha)).1
      refine ⟨hfvt, ?_, ?_⟩
      · intro ref k hmem
        simp only [getTypeConsArities, List.mem_cons, Prod.mk.injEq, List.mem_flatMap] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨a, ha, hmem⟩
        · exact hk
        · exact (ih a (hargs a ha)).2.1 ref k hmem
      · intro k hmem
        simp only [getTypeConsArities, List.mem_cons, Prod.mk.injEq, List.mem_flatMap] at hmem
        rcases hmem with ⟨hname, _⟩ | ⟨a, ha, hmem⟩
        · exact hbv hname.symm
        · exact (ih a (hargs a ha)).2.2 k hmem

/-- Every type over `tvars` that is well-kinded for `kt` and never applies
    `bitvec` to arguments is drawn by `genKnownTy kt tvars` at every size above
    its `sizeOf`. -/
theorem genKnownTy_complete (kt : Lambda.KnownTypes) (tvars : List TyIdentifier) :
    ∀ (s : Nat) (τ : LMonoTy), sizeOf τ < s → allFtvarsIn tvars τ →
      LMonoTy.WellKinded (fun name => kt[name]?) τ →
      (∀ k, ("bitvec", k + 1) ∉ getTypeConsArities τ) →
      τ ∈ SPMF.support (genKnownTy (G := SPMF) kt tvars s) := by
  intro s
  induction s with
  | zero =>
    intro τ hs
    exact absurd hs (Nat.not_lt_zero _)
  | succ s ih =>
    intro τ hs hfv hwk hnobv
    have hleaf : ∀ t, ((∃ w, t = .bitvec w) ∨ (∃ a ∈ tvars, t = .ftvar a) ∨
        ∃ name, kt[name]? = some 0 ∧ t = .tcons name []) →
        t ∈ SPMF.support (genKnownTy (G := SPMF) kt tvars (s + 1)) := fun t ht =>
      genKnownLeaf_mem_genKnownTy kt tvars ((mem_support_genKnownLeaf_iff kt tvars t).mpr ht) _
    match τ with
    | .bitvec w => exact hleaf _ (Or.inl ⟨w, rfl⟩)
    | .ftvar a =>
      have ha : a ∈ tvars := by simpa only [allFtvarsIn] using hfv
      exact hleaf _ (Or.inr (Or.inl ⟨a, ha, rfl⟩))
    | .tcons name [] =>
      have hmemArity : (name, 0) ∈ getTypeConsArities (.tcons name []) := by
        simp only [getTypeConsArities, List.flatMap_nil, List.length_nil, List.mem_singleton]
      have hk : kt[name]? = some 0 := hwk name 0 hmemArity
      exact hleaf _ (Or.inr (Or.inr ⟨name, hk, rfl⟩))
    | .tcons name (a :: rest) =>
      have hmemArity :
          (name, (a :: rest).length) ∈ getTypeConsArities (.tcons name (a :: rest)) := by
        simp only [getTypeConsArities, List.mem_cons, true_or]
      have hk : kt[name]? = some (a :: rest).length := hwk name _ hmemArity
      have hbv : name ≠ "bitvec" := by
        intro hname
        refine hnobv rest.length ?_
        rw [← hname]
        simp [getTypeConsArities]
      refine (mem_support_genKnownTy_succ_iff kt tvars s _).mpr
        (Or.inr ⟨name, a :: rest, hk, List.cons_ne_nil _ _, hbv, ?_, rfl⟩)
      intro b hb
      have hsize : sizeOf b < s := by
        have hlt := List.sizeOf_lt_of_mem hb
        simp only [LMonoTy.tcons.sizeOf_spec] at hs
        omega
      have hfvb : allFtvarsIn tvars b := by
        simp only [allFtvarsIn] at hfv
        exact hfv b hb
      refine ih b hsize hfvb ?_ ?_
      · intro ref k hmem
        refine hwk ref k ?_
        simp only [getTypeConsArities, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨b, List.mem_cons.mp hb, hmem⟩
      · intro k hmem
        refine hnobv k ?_
        simp only [getTypeConsArities, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨b, List.mem_cons.mp hb, hmem⟩

namespace StrataGenerators.Function

/-- `allFtvarsIn tvars τ` says that each free type variable of `τ` comes from `tvars`. This theorem
    states the same claim through `LMonoTy.freeVars`, which is the form that `noUndeclaredVars`
    uses. -/
theorem allFtvarsIn_freeVars {tvars : List TyIdentifier} {τ : LMonoTy}
    (h : allFtvarsIn tvars τ) : ∀ v ∈ LMonoTy.freeVars τ, v ∈ tvars := by
  induction τ with
  | ftvar f =>
    intro v hv
    simp only [LMonoTy.freeVars, List.mem_singleton] at hv
    subst hv
    unfold allFtvarsIn at h
    exact h
  | bitvec n =>
    intro v hv
    simp [LMonoTy.freeVars] at hv
  | tcons name args ih =>
    intro v hv
    simp only [LMonoTy.freeVars] at hv
    -- `allFtvarsIn tvars (.tcons name args)` unfolds to one claim for each argument.
    have hargs : ∀ a ∈ args, allFtvarsIn tvars a := by unfold allFtvarsIn at h; exact h
    -- Reduce membership in `LMonoTys.freeVars` to an element that holds `v`.
    obtain ⟨ty, hty_mem, hv_ty⟩ := Freshening.exists_of_freeVars_mem hv
    exact ih ty hty_mem (hargs ty hty_mem) v hv_ty

/-- If every free type variable of `τ` is in `tvars`, then
    `allFtvarsIn tvars τ` holds. -/
theorem allFtvarsIn_of_freeVars {tvars : List TyIdentifier} {τ : LMonoTy}
    (h : ∀ v ∈ LMonoTy.freeVars τ, v ∈ tvars) : allFtvarsIn tvars τ := by
  induction τ with
  | ftvar f =>
    simp only [allFtvarsIn]
    exact h f (by simp only [LMonoTy.freeVars, List.mem_singleton])
  | bitvec n => simp only [allFtvarsIn]
  | tcons name args ih =>
    simp only [allFtvarsIn]
    intro a ha
    refine ih a ha fun v hv => h v ?_
    simp only [LMonoTy.freeVars]
    exact Freshening.freeVars_mem_of_mem ha hv

/-- A type that `genLMonoTy` can make is an instance of a known type in each context that registers
    the built-in type constructors at their arities. -/
theorem genLMonoTy_mem_knownInstance {C : LContext CoreLParams} (hC : SimpleTyArities C)
    {tvars : List TyIdentifier} {ty : LMonoTy}
    (h : ∃ m, ty ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) :
    LMonoTy.knownInstance ty C.knownTypes = true := by
  -- A constructor registered at the arity it is applied at, over known arguments, is known.
  have htcons : ∀ (nm : String) (args : List LMonoTy), C.knownTypes[nm]? = some args.length →
      LMonoTys.knownInstances args C.knownTypes = true →
      LMonoTy.knownInstance (.tcons nm args) C.knownTypes = true := by
    intro nm args hnm hargs
    simp only [LMonoTy.knownInstance, Bool.and_eq_true]
    refine ⟨?_, hargs⟩
    simp only [KnownTypes.contains, Identifiers.contains, KnownType.arity, hnm]
    simp
  have hnil : LMonoTys.knownInstances [] C.knownTypes = true := by
    simp only [LMonoTys.knownInstances]
  refine genLMonoTy_mem_rec (motive := fun ty => LMonoTy.knownInstance ty C.knownTypes = true)
    ?bool ?int ?string ?real ?regex ?bitvec ?ftvar ?arrow ?map ?seq ?strOf h
  case bool => exact htcons "bool" [] hC.bool hnil
  case int => exact htcons "int" [] hC.int hnil
  case string => exact htcons "string" [] (hC.strings .smt) hnil
  case strOf => intro c _; exact htcons (strTyName c) [] (hC.strings c) hnil
  case real => exact htcons "real" [] hC.real hnil
  case regex => exact htcons "regex" [] hC.regex hnil
  case bitvec => intro w; simp only [LMonoTy.knownInstance]
  case ftvar => intro name _; simp only [LMonoTy.knownInstance]
  case arrow =>
    intro τ₁ τ₂ _ _ ih₁ ih₂
    refine htcons "arrow" [τ₁, τ₂] hC.arrow ?_
    simp only [LMonoTys.knownInstances, ih₁, ih₂, ite_true]
  case map =>
    intro τ₁ τ₂ _ _ ih₁ ih₂
    refine htcons "Map" [τ₁, τ₂] hC.map ?_
    simp only [LMonoTys.knownInstances, ih₁, ih₂, ite_true]
  case seq =>
    intro τ _ ih
    refine htcons "Sequence" [τ] hC.seq ?_
    simp only [LMonoTys.knownInstances, ih, ite_true]

/-- `bool` is registered in every context that registers the built-in types. -/
theorem knownInstance_bool {C : LContext CoreLParams} (hC : SimpleTyArities C) :
    LMonoTy.knownInstance .bool C.knownTypes = true :=
  genLMonoTy_mem_knownInstance (tvars := []) hC genLMonoTy_mem_bool

/-- `int` is registered in every context that registers the built-in types. -/
theorem knownInstance_int {C : LContext CoreLParams} (hC : SimpleTyArities C) :
    LMonoTy.knownInstance .int C.knownTypes = true :=
  genLMonoTy_mem_knownInstance (tvars := []) hC genLMonoTy_mem_int

end StrataGenerators.Function

-- ── How a declaration changes the context ──────────────────────────

/-- A declaration of a new type constructor keeps the function table. -/
theorem addKnownTypeWithError_functions {C C' : LContext CoreLParams} {k : KnownType}
    {f : Strata.Message} (h : C.addKnownTypeWithError k f = .ok C') :
    C'.functions = C.functions := by
  dsimp only [LContext.addKnownTypeWithError, bind, Except.instMonad, Except.bind] at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    subst h
    rfl

/-- A declaration of a function does not change the table of the known types. -/
@[simp] theorem addFactoryFunction_knownTypes {C : LContext CoreLParams}
    (fn : LFunc CoreLParams) : (C.addFactoryFunction fn).knownTypes = C.knownTypes := by
  simp only [LContext.addFactoryFunction]; split <;> rfl

-- ── `Map.values` under `insert` ──────────────────────────────────────

theorem Map.values_eq_map_snd {α β : Type} (m : Map α β) : m.values = m.map Prod.snd := by
  induction m with
  | nil => rfl
  | cons p m ih => cases p; simp [Map.values, ih]

/-- An `insert` adds the new value only to the values of a map. -/
theorem mem_values_insert {α β : Type} [DecidableEq α] (m : Map α β) (a : α) (b : β) {v : β}
    (h : v ∈ (Map.insert m a b).values) : v = b ∨ v ∈ m.values :=
  List.mem_cons.mp (Map.insert_values m h)

-- ── The same closure results, for `LContext.WellKindedTy` ───────────
--
-- One route to the `WellKindedTy` obligation of the `init` rules goes through generability, which is
-- the type vocabulary of the *generator*, and it then applies `genLMonoTy_mem_wellKindedTy`. That route
-- stops as soon as a context holds a type that the generator did not build. The most important such
-- type is the `tcons` of a datatype, which a generated block of datatypes gives to `octx` through the
-- operators of its constructors. That type is well-kinded in the context that registers the block, and
-- the type generator cannot give it.
--
-- `LContext.WellKindedTy` is itself closed under each operation that a generator performs on a type of
-- the context. Therefore the results below are the ones to state the discipline of the statement
-- generators against. They give the generability forms through `genLMonoTy_mem_wellKindedTy`, and they
-- stay true at the level of a program.

/-- `C.WellKindedTy` reads `C.knownTypes` only. Therefore it stays true after each extension of the
    table of the known types that keeps the existing entries. -/
theorem wellKindedTy_mono {C C' : LContext CoreLParams}
    (h : ∀ (n : String) (k : Nat), C.knownTypes[n]? = some k → C'.knownTypes[n]? = some k)
    {ty : LMonoTy} (hty : C.WellKindedTy ty) : C'.WellKindedTy ty :=
  fun ref n hn => h ref n (hty ref n hn)

/-- The arity pairs of the result type of an `arrow` are also arity pairs of the arrow. -/
theorem wellKindedTy_arrow_right {C : LContext CoreLParams} {a b : LMonoTy}
    (h : C.WellKindedTy (.arrow a b)) : C.WellKindedTy b := by
  intro ref n hn
  refine h ref n ?_
  simp only [LMonoTy.arrow, getTypeConsArities, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr hn)

/-- Each syntactic subtype of a well-kinded type is well-kinded. `syntacticSubtypes` goes into the two
    components of an `arrow` only, and the arity pairs of those components are also arity pairs of the
    arrow. -/
theorem wellKindedTy_syntacticSubtypes {C : LContext CoreLParams} :
    ∀ (ty : LMonoTy), C.WellKindedTy ty → ∀ σ ∈ syntacticSubtypes ty, C.WellKindedTy σ := by
  intro ty
  induction ty using syntacticSubtypes.induct with
  | case1 a b ih₁ ih₂ =>
    intro hty σ hσ
    simp only [syntacticSubtypes, List.mem_cons, List.mem_append] at hσ
    have harities : ∀ ref n, (ref, n) ∈ getTypeConsArities a ∨ (ref, n) ∈ getTypeConsArities b →
        (ref, n) ∈ getTypeConsArities (LMonoTy.tcons "arrow" [a, b]) := by
      intro ref n hn
      simp only [getTypeConsArities, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append]
      exact Or.inr hn
    rcases hσ with rfl | hσ | hσ
    · exact hty
    · exact ih₁ (fun ref n hn => hty ref n (harities ref n (Or.inl hn))) σ hσ
    · exact ih₂ (fun ref n hn => hty ref n (harities ref n (Or.inr hn))) σ hσ
  | case2 ty _ =>
    intro hty σ hσ
    simp only [syntacticSubtypes, List.mem_singleton] at hσ
    exact hσ ▸ hty

/-- `addNewTypes` keeps well-kindedness. It adds the result type of an `arrow` that the list already
    holds, and nothing else. -/
theorem wellKindedTy_addNewTypes {C : LContext CoreLParams} (fuel : Nat) (tys : List LMonoTy)
    (hAll : ∀ σ ∈ tys, C.WellKindedTy σ) :
    ∀ σ ∈ addNewTypes fuel tys, C.WellKindedTy σ := by
  induction fuel generalizing tys with
  | zero => simpa [addNewTypes] using hAll
  | succ n ih =>
    simp only [addNewTypes]
    split
    · exact hAll
    · apply ih
      intro σ hσ
      rcases List.mem_append.mp hσ with hOld | hNew
      · exact hAll σ hOld
      · simp only [List.mem_filterMap] at hNew
        obtain ⟨ty, hty_mem, hty_eq⟩ := hNew
        split at hty_eq
        · rename_i argTy retTy
          split at hty_eq
          · simp only [Option.some.injEq] at hty_eq; subst hty_eq
            exact wellKindedTy_arrow_right (hAll _ hty_mem)
          · simp at hty_eq
        · simp at hty_eq

/-- **Each type that the call generator can sample is well-kinded in `C`**, if each type in the variable
    contexts and in the operator context is. `generableTypesFromCtx` takes a syntactic subtype of a type
    of the context, and the result type of an `arrow`, and nothing else. `C.WellKindedTy` is closed under
    both operations. This lemma is the `WellKindedTy` form of `generableTypesFromCtx_simple`, and it also
    holds when the constructor operators of a datatype block are in `octx`. -/
theorem generableTypesFromCtx_wellKinded {C : LContext CoreLParams}
    (bctx : BVarCtx) (fctx : FVarCtx) (octx : OpCtx)
    (hBctx : ∀ τ ∈ bctx, C.WellKindedTy τ)
    (hFctx : ∀ p ∈ fctx, C.WellKindedTy p.2)
    (hOctx : ∀ p ∈ octx.ops, C.WellKindedTy p.2) :
    ∀ σ ∈ generableTypesFromCtx bctx fctx octx, C.WellKindedTy σ := by
  intro σ hσ
  unfold generableTypesFromCtx at hσ
  refine wellKindedTy_addNewTypes _ _ ?_ σ hσ
  intro τ hτ
  rw [dedupTys_eq] at hτ
  have hτ' := List.mem_eraseDups.mp hτ
  rw [List.mem_flatMap] at hτ'
  obtain ⟨ty, hty_mem, hty_sub⟩ := hτ'
  have hty_wk : C.WellKindedTy ty := by
    have hty_mem' := hty_mem
    simp only [List.mem_append, List.mem_map] at hty_mem'
    rcases hty_mem' with (hb | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · exact hBctx ty hb
    · exact hFctx p hp
    · exact hOctx p hp
  exact wellKindedTy_syntacticSubtypes ty hty_wk τ hty_sub

/-- **`LMonoTy.subst` keeps well-kindedness** when each type in the range of the substitution is
    well-kinded. A substitution rewrites an `ftvar`, which gives no arity pair, and it leaves each type
    constructor at its original number of arguments. -/
theorem subst_wellKinded {C : LContext CoreLParams} (S : Lambda.Subst)
    (hSubst : ∀ v t, Strata.Util.HMaps.find? S v = some t → C.WellKindedTy t) :
    ∀ (ty : LMonoTy), C.WellKindedTy ty → C.WellKindedTy (LMonoTy.subst S ty) := by
  intro ty
  induction ty with
  | ftvar f =>
    intro _
    simp only [LMonoTy.subst_unfold]
    split
    · exact hSubst _ _ ‹_›
    · intro ref n hn; simp [getTypeConsArities] at hn
  | bitvec n =>
    intro _
    simp only [LMonoTy.subst_unfold]
    intro ref m hm; simp [getTypeConsArities] at hm
  | tcons name args ih =>
    intro hty
    rw [LMonoTy.subst_tcons, LMonoTys.subst_eq_map]
    intro ref n hn
    simp only [getTypeConsArities, List.length_map, List.mem_cons, List.mem_flatMap,
      List.mem_map] at hn
    rcases hn with hhead | ⟨_, ⟨a, ha, rfl⟩, hn⟩
    · exact hty ref n (by simp only [getTypeConsArities, List.mem_cons]; exact Or.inl hhead)
    · refine ih a ha (fun ref' n' hn' => hty ref' n' ?_) ref n hn
      simp only [getTypeConsArities, List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨a, ha, hn'⟩

/-- **The soundness of the monomorphic Indir rule**, for an arbitrary argument generator. The hypothesis
    `hArg` says that `genArg σ` gives a term of the type `σ` only. Then the full application that
    `genIndir` builds has the type `τ`.

    The statement holds for an arbitrary `genArg`, because `genLExpr` instantiates it *two* ways. At the
    depth floor it uses `genLExprBase`, and above the floor it uses `genLExpr` itself, so that a factory
    application can nest. -/
theorem genIndir_sound (octx : OpCtx) (bctx : BVarCtx) (τ : LMonoTy)
    (genArg : LMonoTy → SPMF LExpr')
    (hArg : ∀ σ a, a ∈ SPMF.support (genArg σ) → HasTypeA' bctx a σ)
    (h : (findOpsInCtx octx τ).length > 0)
    (e : LExpr')
    (he : e ∈ SPMF.support (genIndir (G := SPMF) octx τ genArg h)) :
    HasTypeA' bctx e τ :=
  StrataGenerators.IndirSupport.genIndir_hasType octx bctx τ genArg hArg h e he

/-- The soundness of `genIndirPoly`. Each generated expression is well-typed.

    The proof uses one structural fact: `genIndirPoly` gives either the `genLExprBase` fallback, when no
    candidate matches, or a spine `mkApps (.op genLoc ⟨name, ()⟩ (some fullArrowTy)) args`, where
    `fullArrowTy` is `concreteArgTys.foldr arrow τ`.

    For the spine, the proof has three steps:
    - `HasTypeA.op` reads the annotation, and it gives the type `fullArrowTy` to the `.op` node.
    - `genArg` generates each argument at a concrete type, and the hypothesis `hArg` gives the type of
      that argument. At the depth floor the caller discharges `hArg` with the soundness of
      `genLExprBase`. Above the floor it uses the inductive hypothesis of the soundness of `genLExpr`,
      and that is what makes a *nested* factory application sound.
    - `mkApps_hasType` folds the applications, and the result type is `τ`.

    The fallback branch goes to `genLExprBase` at the same depth, so the soundness of `genLExprBase`
    discharges it directly, for each `genArg`. -/
theorem genIndirPoly_sound (fctx : FVarCtx) (octx : OpCtx)
    (pctx : PolyOpCtx) (tvars : List TyIdentifier)
    (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy)
    (maxPolyArity : Nat)
    (genArg : LMonoTy → SPMF LExpr')
    (hArg : ∀ σ a, a ∈ SPMF.support (genArg σ) → HasTypeA' bctx a σ)
    (e : LExpr')
    (he : e ∈ SPMF.support
      (genIndirPoly (G := SPMF) fctx octx pctx tvars bctx depth τ maxPolyArity genArg)) :
    HasTypeA' bctx e τ := by
  -- `genIndirPoly` is the wrapper around `genIndirPolyCore`, so the result for an arbitrary argument
  -- generator applies directly. `hArg` gives the soundness of `genArg`, and the fallback is
  -- `genLExprBase` at the same depth, which `genLExprBase_sound` handles.
  exact StrataGenerators.IndirSupport.genIndirPolyCore_hasType fctx octx pctx bctx τ
    genArg _ maxPolyArity hArg
    (fun a ha => genLExprBase_sound fctx octx pctx tvars bctx depth τ a ha) e he

/-- The soundness of `genLExpr`. Each generated expression is well-typed. The proof joins the soundness
    of the Indir rule and of the IndirPoly rule with the soundness of `genLExprBase`. -/
theorem genLExpr_sound (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (depth : Nat)
    (τ : LMonoTy) (maxPolyArity : Nat)
    (e : LExpr')
    (he : e ∈ SPMF.support
      (genLExpr (G := SPMF) fctx octx pctx tvars bctx depth τ maxPolyArity)) :
    HasTypeA' bctx e τ := by
  -- The induction is on the depth index: each *argument* of an Indir rule comes from `genLExpr` at
  -- the smaller index, so its soundness is the inductive hypothesis. At the floor it is `genLExprBase`.
  revert e
  show IsSoundFor _ (HasTypeA' bctx · τ)
  induction depth generalizing τ with
  | zero =>
    have hArg := fun σ => genLExprBase_sound (maxPolyArity := maxPolyArity) fctx octx pctx tvars
        bctx 0 σ
    have hI : ∀ h, IsSoundFor (genIndir (G := SPMF) octx τ _ h) _ := genIndir_sound octx bctx τ _ hArg
    have hP :
        IsSoundFor (genIndirPoly (G := SPMF) fctx octx pctx tvars bctx 0 τ maxPolyArity _) _ :=
      genIndirPoly_sound fctx octx pctx tvars bctx 0 τ _ _ hArg
    rw [IsSoundFor.iff_obs]; unfold genLExpr; dsimp only [id]
    walk [(genLExprBase_sound_aux fctx octx pctx tvars 0 bctx τ).obs, (hI _).obs, hP.obs]
    all_goals assumption
  | succ n ih =>
    have hI : ∀ h, IsSoundFor (genIndir (G := SPMF) octx τ _ h) _ := genIndir_sound octx bctx τ _ ih
    have hP : IsSoundFor
        (genIndirPoly (G := SPMF) fctx octx pctx tvars bctx (n + 1) τ maxPolyArity _) _ :=
      genIndirPoly_sound fctx octx pctx tvars bctx _ τ _ _ ih
    rw [IsSoundFor.iff_obs]; unfold genLExpr; dsimp only [id]
    walk [(genLExprBase_sound_aux fctx octx pctx tvars _ bctx τ).obs, (hI _).obs, hP.obs]
    all_goals assumption

-- ── No-free-variables guarantees for the empty fvar context ────────────

namespace Lambda.LExpr

private theorem fvarsOfType_subset_keys (fctx : FVarCtx) (τ : LMonoTy) (name : String)
    (h : name ∈ fvarsOfType fctx τ) :
    (⟨name, ()⟩ : Lambda.Identifier Unit) ∈ fctx.map (fun p => (⟨p.1, ()⟩ : Lambda.Identifier Unit)) := by
  simp only [fvarsOfType, List.mem_filterMap] at h
  obtain ⟨⟨x, ty⟩, hmem, hif⟩ := h
  simp only at hif
  split at hif
  · rename_i heq
    simp at hif; subst hif
    exact List.mem_map.mpr ⟨(x, ty), hmem, rfl⟩
  · simp at hif

private theorem getVars_fvar_subset (fctx : FVarCtx) (τ : LMonoTy) (name : String)
    (h : name ∈ fvarsOfType fctx τ) :
    LExpr.getVars (LExpr.read genLoc ⟨name, ()⟩ (some τ) : LExpr') ⊆
      fctx.map (fun p => (⟨p.1, ()⟩ : Lambda.Identifier Unit)) := by
  intro y hy
  simp only [LExpr.getVars_read, LocShape.vars_identifier, LocShape.children_identifier,
    List.flatMap_nil, List.append_nil, List.mem_singleton] at hy
  subst hy
  exact fvarsOfType_subset_keys fctx τ name h

/-- Each free variable of a leaf at a string type comes from the context `fctx`. -/
private theorem genStrCarrierLeaf_fvars_subset (fctx : FVarCtx) (octx : OpCtx) (bctx : BVarCtx)
    (c : Strata.Str.Carrier) (e : LExpr')
    (he : e ∈ SPMF.support (genStrCarrierLeaf (G := SPMF) fctx octx bctx c)) :
    LExpr.getVars e ⊆ fctx.map (fun p => (⟨p.1, ()⟩ : Lambda.Identifier Unit)) := by
  simp only [genStrCarrierLeaf, genStrConstOf, mem_support_oneOf_iff, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    SPMF.mem_support_bind_iff, SPMF.mem_support_pure_iff, SPMF.mem_support_dite_iff] at he
  rcases he with ⟨_, _, rfl⟩ | ((⟨_, h⟩ | ⟨_, ⟨_, _, rfl⟩⟩) | ((⟨_, h⟩ | ⟨_, ⟨_, _, rfl⟩⟩) |
    (⟨_, h⟩ | ⟨_, ⟨_, _, rfl⟩⟩)))
  · simp [LExpr.strConstOf]
  · rw [mem_support_pickBVar_iff] at h; obtain ⟨_, _, rfl⟩ := h; simp
  · simp [LExpr.strConstOf]
  · rw [mem_support_pickFVar_iff] at h; obtain ⟨name, hmem, rfl⟩ := h
    exact getVars_fvar_subset fctx _ name hmem
  · simp [LExpr.strConstOf]
  · rw [mem_support_pickOp_iff] at h; obtain ⟨_, _, rfl⟩ := h; simp
  · simp [LExpr.strConstOf]

/-- Each free variable of a compound term at a string type comes from the context `fctx`, given
    that each argument term does. -/
private theorem genStrCarrierNode_fvars_subset (fctx : FVarCtx) (octx : OpCtx)
    (pctx : PolyOpCtx) (tvars : List TyIdentifier) (bctx : BVarCtx) (n : Nat)
    (c : Strata.Str.Carrier) (genArg : LMonoTy → SPMF LExpr')
    (hArg : ∀ σ a, a ∈ SPMF.support (genArg σ) →
      LExpr.getVars a ⊆ fctx.map (fun p => (⟨p.1, ()⟩ : Lambda.Identifier Unit)))
    (e : LExpr')
    (he : e ∈ SPMF.support
      (genStrCarrierNode (G := SPMF) fctx octx pctx tvars bctx n c strCarrierChoice genArg
          maxPolyArity)) :
    LExpr.getVars e ⊆ fctx.map (fun p => (⟨p.1, ()⟩ : Lambda.Identifier Unit)) := by
  dsimp only [genStrCarrierNode, strCarrierChoice] at he
  rw [mem_support_frequency_iff] at he
  obtain ⟨_, g, hg, _, he⟩ := he
  simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hg
  rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ <;>
    simp only [genStrConstOf, genApp, genIte, SPMF.mem_support_bind_iff,
      SPMF.mem_support_pure_iff, SPMF.mem_support_dite_iff] at he
  · obtain ⟨_, _, rfl⟩ := he; simp [LExpr.strConstOf]
  · obtain ⟨_, _, _, harg, _, hfn, rfl⟩ := he
    simp only [LExpr.getVars]
    exact List.append_subset.mpr ⟨hArg _ _ hfn, hArg _ _ harg⟩
  · obtain ⟨_, hcd, _, ht, _, he', rfl⟩ := he
    simp only [LExpr.getVars]
    exact List.append_subset.mpr
      ⟨List.append_subset.mpr ⟨hArg _ _ hcd, hArg _ _ ht⟩, hArg _ _ he'⟩
  · rcases he with ⟨_, h⟩ | ⟨_, ⟨_, _, rfl⟩⟩
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨_, _, rfl⟩ := h; simp
    · simp [LExpr.strConstOf]
  · rcases he with ⟨_, h⟩ | ⟨_, ⟨_, _, rfl⟩⟩
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name, hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name hmem
    · simp [LExpr.strConstOf]
  · rcases he with ⟨_, h⟩ | ⟨_, ⟨_, _, rfl⟩⟩
    · rw [mem_support_pickOp_iff] at h; obtain ⟨_, _, rfl⟩ := h; simp
    · simp [LExpr.strConstOf]
  · rcases he with ⟨_, he⟩ | ⟨_, he⟩
    · exact StrataGenerators.IndirSupport.genIndir_getVars_subset octx _ _ _ hArg _ e he
    · exact hArg _ e he
  · exact StrataGenerators.IndirSupport.genIndirPolyCore_getVars_subset fctx octx pctx bctx _ _ _
      _ _ hArg (fun a ha => hArg _ a ha) e he

set_option maxHeartbeats 1600000 in
set_option linter.unusedSimpArgs false in
/-- Each free variable of an expression in the support of `genLExprBase` comes from the context `fctx`.
    The only source of a free variable is `pickFVar`, which draws each name from `fctx`.

    In an Indir branch, the head is an `.op` node and holds no free variable, and each argument comes
    from `genLExprBase` at the smaller depth. The recursive call of this theorem therefore bounds the
    free variables of each argument. The IndirPoly branch is the same, and it includes the fallback. -/
theorem genLExprBase_fvars_subset (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx) (tvars : List TyIdentifier)
    (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy) (e : LExpr')
    (he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx depth
        τ)) :
    LExpr.getVars e ⊆ fctx.map (fun p => (⟨p.1, ()⟩ : Lambda.Identifier Unit)) := by
  rw [genLExprBase.eq_def] at he
  split at he
  case h_1 τ₁ τ₂ =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx 0
        (.arrow τ₁ τ₂)) := by
      rw [genLExprBase.eq_def]; exact he
    rw [norm_arrow] at he
    simp only [mem_support_pure_iff, genLExprBase, mem_support_oneOf_iff, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, mem_support_oneOf_pair_iff, SPMF.mem_support_dite_iff, mem_support_bot_iff] at he
    rcases he with (⟨_, h⟩ | ⟨_, h⟩) | ((⟨hf, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩))
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · exact h.elim
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name, hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name hmem
    · exact h.elim
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · exact h.elim
  case h_3 =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx
        0 .bool) := by
      rw [genLExprBase.eq_def]; exact he
    rw [norm_bool] at he
    simp only [mem_support_pure_iff, genLExprBase, mem_support_oneOf_iff, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, mem_support_oneOf_pair_iff, SPMF.mem_support_dite_iff] at he
    rcases he with (rfl | rfl) | ((⟨_, h⟩ | ⟨_, rfl | rfl⟩) | ((⟨hf, h⟩ | ⟨_, rfl | rfl⟩) | (⟨_, h⟩ | ⟨_, rfl | rfl⟩)))
    · simp [LExpr.getVars, LExpr.boolConst]
    · simp [LExpr.getVars, LExpr.boolConst]
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · simp [LExpr.getVars, LExpr.boolConst]
    · simp [LExpr.getVars, LExpr.boolConst]
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name, hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name hmem
    · simp [LExpr.getVars, LExpr.boolConst]
    · simp [LExpr.getVars, LExpr.boolConst]
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · simp [LExpr.getVars, LExpr.boolConst]
    · simp [LExpr.getVars, LExpr.boolConst]
  case h_5 =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx
        0 .int) := by
      rw [genLExprBase.eq_def]; exact he
    rw [norm_int] at he
    simp only [genLExprBase, mem_support_oneOf_iff, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, mem_support_oneOf_pair_iff, SPMF.mem_support_bind_iff, SPMF.mem_support_pure_iff,
      SPMF.mem_support_dite_iff] at he
    rcases he with (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) | ((⟨_, h⟩ | ⟨_, ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩⟩) | ((⟨hf, h⟩ | ⟨_, ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩⟩) | (⟨_, h⟩ | ⟨_, ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩⟩)))
    · simp [LExpr.getVars, LExpr.intConst]
    · simp [LExpr.getVars, LExpr.intConst]
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · simp [LExpr.getVars, LExpr.intConst]
    · simp [LExpr.getVars, LExpr.intConst]
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name, hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name hmem
    · simp [LExpr.getVars, LExpr.intConst]
    · simp [LExpr.getVars, LExpr.intConst]
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · simp [LExpr.getVars, LExpr.intConst]
    · simp [LExpr.getVars, LExpr.intConst]
  case h_11 =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx
        0 .real) := by
      rw [genLExprBase.eq_def]; exact he
    rw [norm_real] at he
    simp only [genLExprBase, mem_support_oneOf_iff, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, mem_support_oneOf_pair_iff, SPMF.mem_support_bind_iff, SPMF.mem_support_pure_iff,
      SPMF.mem_support_dite_iff] at he
    rcases he with ⟨r, _, rfl⟩ | ((⟨_, h⟩ | ⟨_, ⟨r, _, rfl⟩⟩) | ((⟨hf, h⟩ | ⟨_, ⟨r, _, rfl⟩⟩) | (⟨_, h⟩ | ⟨_, ⟨r, _, rfl⟩⟩)))
    · simp [LExpr.getVars, LExpr.rationalConst]
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · simp [LExpr.getVars, LExpr.rationalConst]
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name, hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name hmem
    · simp [LExpr.getVars, LExpr.rationalConst]
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · simp [LExpr.getVars, LExpr.rationalConst]
  case h_13 n =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx 0
        (.bitvec n)) := by
      rw [genLExprBase.eq_def]; exact he
    simp only [genLExprBase, mem_support_oneOf_iff, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, mem_support_oneOf_pair_iff, SPMF.mem_support_bind_iff, SPMF.mem_support_pure_iff,
      SPMF.mem_support_dite_iff] at he
    rcases he with ⟨k, _, rfl⟩ | ((⟨_, h⟩ | ⟨_, ⟨k, _, rfl⟩⟩) | ((⟨hf, h⟩ | ⟨_, ⟨k, _, rfl⟩⟩) | (⟨_, h⟩ | ⟨_, ⟨k, _, rfl⟩⟩)))
    · simp [LExpr.getVars, LExpr.bitvecConst]
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · simp [LExpr.getVars, LExpr.bitvecConst]
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name, hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name hmem
    · simp [LExpr.getVars, LExpr.bitvecConst]
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · simp [LExpr.getVars, LExpr.bitvecConst]
  case h_4 n =>
    -- bool, depth n+1
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx
        (n + 1) .bool) := by
      rw [genLExprBase.eq_def]; exact he
    rw [norm_bool] at he
    have hfreq : e ∈ SPMF.support (frequency
      ([ (1, fun () => genBoolConst (G := SPMF)),
         (1, fun () => genApp (genAppArgTy fctx octx tvars bctx n .bool)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) .bool),
         (2, fun () => genIte (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .bool)
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .bool)
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .bool)),
         (2, fun () => genEq (genGenerableTy fctx octx tvars bctx n)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n)),
         (2, fun () => genQuant .all (genGenerableTy fctx octx tvars bctx n)
           (fun τ' => genLExprBase maxPolyArity fctx octx pctx tvars (τ' :: bctx) n)
           (fun τ' => genLExprBase maxPolyArity fctx octx pctx tvars (τ' :: bctx) n .bool)),
         (2, fun () => genQuant .exist (genGenerableTy fctx octx tvars bctx n)
           (fun τ' => genLExprBase maxPolyArity fctx octx pctx tvars (τ' :: bctx) n)
           (fun τ' => genLExprBase maxPolyArity fctx octx pctx tvars (τ' :: bctx) n .bool)),
         (2, fun () =>
           if hv : (bvarsOfType bctx .bool).length > 0 then pickBVar bctx .bool hv
           else genBoolConst),
         (2, fun () =>
           if hf : (fvarsOfType fctx .bool).length > 0 then pickFVar fctx .bool hf
           else genBoolConst),
         (2, fun () =>
           if ho : (opsOfType octx .bool).length > 0 then pickOp octx .bool ho
           else genBoolConst),
         (4, fun () =>
           if hi : (findOpsInCtx octx .bool).length > 0
           then genIndir octx .bool (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) hi
           else genLExprBase maxPolyArity fctx octx pctx tvars bctx n .bool),
         (4, fun () =>
           genIndirPolyCore fctx octx pctx bctx .bool
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .bool) maxPolyArity) ]
      ) (by show 0 < 1+1+2+2+2+2+2+2+2+4+4; omega)) := he
    rw [mem_support_frequency_iff] at hfreq
    obtain ⟨_, g, hg, _, he⟩ := hfreq
    simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hg
    rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp only [genBoolConst, genApp, genIte, genEq, genQuant, mem_support_oneOf_pair_iff, SPMF.mem_support_bind_iff,
      SPMF.mem_support_pure_iff, SPMF.mem_support_dite_iff] at he
    · rcases he with rfl | rfl <;> simp [LExpr.getVars, LExpr.boolConst]
    · obtain ⟨τ', hτ'm, arg, harg, fn, hfn, rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hfn,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ harg⟩
    · obtain ⟨c, hc, t, ht, e', he', rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨List.append_subset.mpr
          ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hc,
           genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ ht⟩,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ he'⟩
    · obtain ⟨τ', hτ'm, e₁, he₁, e₂, he₂, rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ he₁,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ he₂⟩
    · obtain ⟨τ', hτ'm, τ_tr, hτ_tr_m, tr, htr, body, hbody, rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨genLExprBase_fvars_subset fctx octx pctx tvars (τ' :: bctx) n _ _ htr,
         genLExprBase_fvars_subset fctx octx pctx tvars (τ' :: bctx) n _ _ hbody⟩
    · obtain ⟨τ', hτ'm, τ_tr, hτ_tr_m, tr, htr, body, hbody, rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨genLExprBase_fvars_subset fctx octx pctx tvars (τ' :: bctx) n _ _ htr,
         genLExprBase_fvars_subset fctx octx pctx tvars (τ' :: bctx) n _ _ hbody⟩
    · rcases he with ⟨_, h⟩ | ⟨_, rfl | rfl⟩
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · simp [LExpr.getVars, LExpr.boolConst]
      · simp [LExpr.getVars, LExpr.boolConst]
    · rcases he with ⟨hf, h⟩ | ⟨_, rfl | rfl⟩
      · rw [mem_support_pickFVar_iff] at h; obtain ⟨name, hmem, rfl⟩ := h
        exact getVars_fvar_subset fctx _ name hmem
      · simp [LExpr.getVars, LExpr.boolConst]
      · simp [LExpr.getVars, LExpr.boolConst]
    · rcases he with ⟨_, h⟩ | ⟨_, rfl | rfl⟩
      · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
      · simp [LExpr.getVars, LExpr.boolConst]
      · simp [LExpr.getVars, LExpr.boolConst]
    -- The Indir branch.
    · rcases he with ⟨_, he⟩ | ⟨_, he⟩
      · exact StrataGenerators.IndirSupport.genIndir_getVars_subset octx _ _ _
          (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha) _ e he
      · exact genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ e he
    -- The IndirPoly branch.
    · exact StrataGenerators.IndirSupport.genIndirPolyCore_getVars_subset fctx octx pctx bctx _ _ _ _ _
        (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha)
        (fun a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ a ha) e he
  case h_6 n =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx
        (n + 1) .int) := by
      rw [genLExprBase.eq_def]; exact he
    rw [norm_int] at he
    have hfreq : e ∈ SPMF.support (frequency
      ([ (1, fun () => genIntConst (G := SPMF)),
         (1, fun () => genApp (genAppArgTy fctx octx tvars bctx n .int)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) .int),
         (2, fun () => genIte (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .bool)
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .int)
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .int)),
         (2, fun () =>
           if hv : (bvarsOfType bctx .int).length > 0 then pickBVar bctx .int hv
           else genIntConst),
         (2, fun () =>
           if hf : (fvarsOfType fctx .int).length > 0 then pickFVar fctx .int hf
           else genIntConst),
         (2, fun () =>
           if ho : (opsOfType octx .int).length > 0 then pickOp octx .int ho
           else genIntConst),
         (4, fun () =>
           if hi : (findOpsInCtx octx .int).length > 0
           then genIndir octx .int (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) hi
           else genLExprBase maxPolyArity fctx octx pctx tvars bctx n .int),
         (4, fun () =>
           genIndirPolyCore fctx octx pctx bctx .int
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .int) maxPolyArity) ]
      ) (by show 0 < 1+1+2+2+2+2+4+4; omega)) := he
    rw [mem_support_frequency_iff] at hfreq
    obtain ⟨_, g, hg, _, he⟩ := hfreq
    simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hg
    rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp only [genIntConst, genApp, genIte, mem_support_oneOf_pair_iff, SPMF.mem_support_bind_iff,
      SPMF.mem_support_pure_iff, SPMF.mem_support_dite_iff] at he
    · rcases he with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩ <;> simp [LExpr.getVars, LExpr.intConst]
    · obtain ⟨τ', hτ'm, arg, harg, fn, hfn, rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hfn,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ harg⟩
    · obtain ⟨c, hc, t, ht, e', he', rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨List.append_subset.mpr
          ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hc,
           genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ ht⟩,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ he'⟩
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩⟩
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · simp [LExpr.getVars, LExpr.intConst]
      · simp [LExpr.getVars, LExpr.intConst]
    · rcases he with ⟨hf, h⟩ | ⟨_, ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩⟩
      · rw [mem_support_pickFVar_iff] at h; obtain ⟨name, hmem, rfl⟩ := h
        exact getVars_fvar_subset fctx _ name hmem
      · simp [LExpr.getVars, LExpr.intConst]
      · simp [LExpr.getVars, LExpr.intConst]
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩⟩
      · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
      · simp [LExpr.getVars, LExpr.intConst]
      · simp [LExpr.getVars, LExpr.intConst]
    -- The Indir branch.
    · rcases he with ⟨_, he⟩ | ⟨_, he⟩
      · exact StrataGenerators.IndirSupport.genIndir_getVars_subset octx _ _ _
          (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha) _ e he
      · exact genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ e he
    -- The IndirPoly branch.
    · exact StrataGenerators.IndirSupport.genIndirPolyCore_getVars_subset fctx octx pctx bctx _ _ _ _ _
        (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha)
        (fun a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ a ha) e he
  case h_12 n =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx
        (n + 1) .real) := by
      rw [genLExprBase.eq_def]; exact he
    rw [norm_real] at he
    have hfreq : e ∈ SPMF.support (frequency
      ([ (1, fun () => genRealConst (G := SPMF)),
         (1, fun () => genApp (genAppArgTy fctx octx tvars bctx n .real)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) .real),
         (2, fun () => genIte (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .bool)
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .real)
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .real)),
         (2, fun () =>
           if hv : (bvarsOfType bctx .real).length > 0 then pickBVar bctx .real hv
           else genRealConst),
         (2, fun () =>
           if hf : (fvarsOfType fctx .real).length > 0 then pickFVar fctx .real hf
           else genRealConst),
         (2, fun () =>
           if ho : (opsOfType octx .real).length > 0 then pickOp octx .real ho
           else genRealConst),
         (4, fun () =>
           if hi : (findOpsInCtx octx .real).length > 0
           then genIndir octx .real (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) hi
           else genLExprBase maxPolyArity fctx octx pctx tvars bctx n .real),
         (4, fun () =>
           genIndirPolyCore fctx octx pctx bctx .real
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .real) maxPolyArity) ]
      ) (by show 0 < 1+1+2+2+2+2+4+4; omega)) := he
    rw [mem_support_frequency_iff] at hfreq
    obtain ⟨_, g, hg, _, he⟩ := hfreq
    simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hg
    rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp only [genRealConst, genApp, genIte, mem_support_oneOf_pair_iff, SPMF.mem_support_bind_iff,
      SPMF.mem_support_pure_iff, SPMF.mem_support_dite_iff] at he
    · obtain ⟨r, _, rfl⟩ := he; simp [LExpr.getVars, LExpr.rationalConst]
    · obtain ⟨τ', hτ'm, arg, harg, fn, hfn, rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hfn,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ harg⟩
    · obtain ⟨c, hc, t, ht, e', he', rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨List.append_subset.mpr
          ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hc,
           genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ ht⟩,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ he'⟩
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨r, _, rfl⟩⟩
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · simp [LExpr.getVars, LExpr.rationalConst]
    · rcases he with ⟨hf, h⟩ | ⟨_, ⟨r, _, rfl⟩⟩
      · rw [mem_support_pickFVar_iff] at h; obtain ⟨name, hmem, rfl⟩ := h
        exact getVars_fvar_subset fctx _ name hmem
      · simp [LExpr.getVars, LExpr.rationalConst]
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨r, _, rfl⟩⟩
      · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
      · simp [LExpr.getVars, LExpr.rationalConst]
    -- The Indir branch.
    · rcases he with ⟨_, he⟩ | ⟨_, he⟩
      · exact StrataGenerators.IndirSupport.genIndir_getVars_subset octx _ _ _
          (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha) _ e he
      · exact genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ e he
    -- The IndirPoly branch.
    · exact StrataGenerators.IndirSupport.genIndirPolyCore_getVars_subset fctx octx pctx bctx _ _ _ _ _
        (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha)
        (fun a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ a ha) e he
  case h_14 m n =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx
        (m + 1) (.bitvec n)) := by
      rw [genLExprBase.eq_def]; exact he
    simp only [genLExprBase] at he
    have hfreq : e ∈ SPMF.support (frequency
      ([ (1, fun () => genBitvecConst (G := SPMF) n),
         (1, fun () => genApp (genAppArgTy fctx octx tvars bctx m (.bitvec n))
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx m) (.bitvec n)),
         (2, fun () => genIte (genLExprBase maxPolyArity fctx octx pctx tvars bctx m .bool)
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx m (.bitvec n))
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx m (.bitvec n))),
         (2, fun () =>
           if hv : (bvarsOfType bctx (.bitvec n)).length > 0 then pickBVar bctx (.bitvec n) hv
           else genBitvecConst n),
         (2, fun () =>
           if hf : (fvarsOfType fctx (.bitvec n)).length > 0 then pickFVar fctx (.bitvec n) hf
           else genBitvecConst n),
         (2, fun () =>
           if ho : (opsOfType octx (.bitvec n)).length > 0 then pickOp octx (.bitvec n) ho
           else genBitvecConst n),
         (4, fun () =>
           if hi : (findOpsInCtx octx (.bitvec n)).length > 0
           then genIndir octx (.bitvec n) (genLExprBase maxPolyArity fctx octx pctx tvars bctx m) hi
           else genLExprBase maxPolyArity fctx octx pctx tvars bctx m (.bitvec n)),
         (4, fun () =>
           genIndirPolyCore fctx octx pctx bctx (.bitvec n)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx m)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx m (.bitvec n)) maxPolyArity) ]
      ) (by show 0 < 1+1+2+2+2+2+4+4; omega)) := he
    rw [mem_support_frequency_iff] at hfreq
    obtain ⟨_, g, hg, _, he⟩ := hfreq
    simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hg
    rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp only [genBitvecConst, genApp, genIte, SPMF.mem_support_bind_iff,
      SPMF.mem_support_pure_iff, SPMF.mem_support_dite_iff] at he
    · obtain ⟨k, _, rfl⟩ := he; simp [LExpr.getVars, LExpr.bitvecConst]
    · obtain ⟨τ', hτ'm, arg, harg, fn, hfn, rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx m _ _ hfn,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx m _ _ harg⟩
    · obtain ⟨c, hc, t, ht, e', he', rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨List.append_subset.mpr
          ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx m _ _ hc,
           genLExprBase_fvars_subset fctx octx pctx tvars bctx m _ _ ht⟩,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx m _ _ he'⟩
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨k, _, rfl⟩⟩
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · simp [LExpr.getVars, LExpr.bitvecConst]
    · rcases he with ⟨hf, h⟩ | ⟨_, ⟨k, _, rfl⟩⟩
      · rw [mem_support_pickFVar_iff] at h; obtain ⟨name, hmem, rfl⟩ := h
        exact getVars_fvar_subset fctx _ name hmem
      · simp [LExpr.getVars, LExpr.bitvecConst]
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨k, _, rfl⟩⟩
      · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
      · simp [LExpr.getVars, LExpr.bitvecConst]
    -- The Indir branch.
    · rcases he with ⟨_, he⟩ | ⟨_, he⟩
      · exact StrataGenerators.IndirSupport.genIndir_getVars_subset octx _ _ _
          (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx m σ a ha) _ e he
      · exact genLExprBase_fvars_subset fctx octx pctx tvars bctx m _ e he
    -- The IndirPoly branch.
    · exact StrataGenerators.IndirSupport.genIndirPolyCore_getVars_subset fctx octx pctx bctx _ _ _ _ _
        (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx m σ a ha)
        (fun a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx m _ a ha) e he
  case h_2 n τ₁ τ₂ =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx
        (n + 1) (.arrow τ₁ τ₂)) := by
      rw [genLExprBase.eq_def]; exact he
    rw [norm_arrow] at he
    have hfreq : e ∈ SPMF.support (frequency
      ([ (4, fun () => genAbs (G := SPMF) (genLExprBase maxPolyArity fctx octx pctx tvars
          (τ₁ :: bctx) n τ₂) τ₁),
         (1, fun () => genApp (genAppArgTy fctx octx tvars bctx n (.arrow τ₁ τ₂))
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) (.arrow τ₁ τ₂)),
         (2, fun () => genIte (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .bool)
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n (.arrow τ₁ τ₂))
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n
                                (.arrow τ₁ τ₂))),
         (2, fun () =>
           if hv : (bvarsOfType bctx (.arrow τ₁ τ₂)).length > 0 then pickBVar bctx (.arrow τ₁ τ₂) hv
           else genAbs (genLExprBase maxPolyArity fctx octx pctx tvars (τ₁ :: bctx) n τ₂) τ₁),
         (2, fun () =>
           if hf : (fvarsOfType fctx (.arrow τ₁ τ₂)).length > 0 then pickFVar fctx (.arrow τ₁ τ₂) hf
           else genAbs (genLExprBase maxPolyArity fctx octx pctx tvars (τ₁ :: bctx) n τ₂) τ₁),
         (2, fun () =>
           if ho : (opsOfType octx (.arrow τ₁ τ₂)).length > 0 then pickOp octx (.arrow τ₁ τ₂) ho
           else genAbs (genLExprBase maxPolyArity fctx octx pctx tvars (τ₁ :: bctx) n τ₂) τ₁),
         (4, fun () =>
           if hi : (findOpsInCtx octx (.arrow τ₁ τ₂)).length > 0
           then genIndir octx (.arrow τ₁ τ₂) (genLExprBase maxPolyArity fctx octx pctx tvars bctx n)
               hi
           else genLExprBase maxPolyArity fctx octx pctx tvars bctx n (.arrow τ₁ τ₂)),
         (4, fun () =>
           genIndirPolyCore fctx octx pctx bctx (.arrow τ₁ τ₂)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n (.arrow τ₁ τ₂)) maxPolyArity) ]
      ) (by show 0 < 4+1+2+2+2+2+4+4; omega)) := he
    rw [mem_support_frequency_iff] at hfreq
    obtain ⟨_, g, hg, _, he⟩ := hfreq
    simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hg
    rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp only [genAbs, genApp, genIte, SPMF.mem_support_bind_iff,
      SPMF.mem_support_pure_iff, SPMF.mem_support_dite_iff] at he
    · obtain ⟨body, hbody, rfl⟩ := he
      simp only [LExpr.getVars]
      exact genLExprBase_fvars_subset fctx octx pctx tvars (τ₁ :: bctx) n _ _ hbody
    · obtain ⟨τ', hτ'm, arg, harg, fn, hfn, rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hfn,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ harg⟩
    · obtain ⟨c, hc, t, ht, e', he', rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨List.append_subset.mpr
          ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hc,
           genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ ht⟩,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ he'⟩
    · rcases he with ⟨_, h⟩ | ⟨_, body, hbody, rfl⟩
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · simp only [LExpr.getVars]
        exact genLExprBase_fvars_subset fctx octx pctx tvars (τ₁ :: bctx) n _ _ hbody
    · rcases he with ⟨hf, h⟩ | ⟨_, body, hbody, rfl⟩
      · rw [mem_support_pickFVar_iff] at h; obtain ⟨name, hmem, rfl⟩ := h
        exact getVars_fvar_subset fctx _ name hmem
      · simp only [LExpr.getVars]
        exact genLExprBase_fvars_subset fctx octx pctx tvars (τ₁ :: bctx) n _ _ hbody
    · rcases he with ⟨_, h⟩ | ⟨_, body, hbody, rfl⟩
      · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
      · simp only [LExpr.getVars]
        exact genLExprBase_fvars_subset fctx octx pctx tvars (τ₁ :: bctx) n _ _ hbody
    -- The Indir branch.
    · rcases he with ⟨_, he⟩ | ⟨_, he⟩
      · exact StrataGenerators.IndirSupport.genIndir_getVars_subset octx _ _ _
          (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha) _ e he
      · exact genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ e he
    -- The IndirPoly branch.
    · exact StrataGenerators.IndirSupport.genIndirPolyCore_getVars_subset fctx octx pctx bctx _ _ _ _ _
        (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha)
        (fun a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ a ha) e he
  case h_7 name =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx 0
        (.ftvar name)) := by
      rw [genLExprBase.eq_def]; exact he
    simp only [mem_support_pure_iff, genLExprBase, mem_support_oneOf_iff, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, mem_support_oneOf_pair_iff, SPMF.mem_support_dite_iff,
               mem_support_bot_iff] at he
    rcases he with (⟨_, h⟩ | ⟨_, ⟨hf, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩) |
      ((⟨hf, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩) |
       (⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨hf, h⟩ | ⟨_, h⟩⟩⟩))
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name' hmem
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · exact absurd h (by simp)
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name' hmem
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · exact absurd h (by simp)
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name' hmem
    · exact absurd h (by simp)
  case h_8 n name =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx
        (n + 1) (.ftvar name)) := by
      rw [genLExprBase.eq_def]; exact he
    simp only [genLExprBase] at he
    have hfreq : e ∈ SPMF.support (frequency
      ([ (1, fun () => genApp (G := SPMF) (genAppArgTy fctx octx tvars bctx n (.ftvar name))
          (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) (.ftvar name)),
         (2, fun () => genIte (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .bool)
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n (.ftvar name))
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n
                                (.ftvar name))),
         (2, fun () =>
           if hv : (bvarsOfType bctx (.ftvar name)).length > 0 then pickBVar bctx (.ftvar name) hv
           else if hf : (fvarsOfType fctx (.ftvar name)).length > 0 then pickFVar fctx (.ftvar name) hf
           else if ho : (opsOfType octx (.ftvar name)).length > 0 then pickOp octx (.ftvar name) ho
           else default),
         (2, fun () =>
           if hf : (fvarsOfType fctx (.ftvar name)).length > 0 then pickFVar fctx (.ftvar name) hf
           else if hv : (bvarsOfType bctx (.ftvar name)).length > 0 then pickBVar bctx (.ftvar name) hv
           else default),
         (2, fun () =>
           if ho : (opsOfType octx (.ftvar name)).length > 0 then pickOp octx (.ftvar name) ho
           else if hv : (bvarsOfType bctx (.ftvar name)).length > 0 then pickBVar bctx (.ftvar name) hv
           else default),
         (4, fun () =>
           if hi : (findOpsInCtx octx (.ftvar name)).length > 0
           then genIndir octx (.ftvar name)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) hi
           else genLExprBase maxPolyArity fctx octx pctx tvars bctx n (.ftvar name)),
         (4, fun () =>
           genIndirPolyCore fctx octx pctx bctx (.ftvar name)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n (.ftvar name)) maxPolyArity) ]
      ) (by show 0 < 1+2+2+2+2+4+4; omega)) := he
    rw [mem_support_frequency_iff] at hfreq
    obtain ⟨_, g, hg, _, he⟩ := hfreq
    simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hg
    rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp only [genApp, genIte, SPMF.mem_support_bind_iff,
      SPMF.mem_support_pure_iff, SPMF.mem_support_dite_iff, mem_support_bot_iff] at he
    · obtain ⟨τ', hτ'm, arg, harg, fn, hfn, rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hfn,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ harg⟩
    · obtain ⟨c, hc, t, ht, e', he', rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨List.append_subset.mpr
          ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hc,
           genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ ht⟩,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ he'⟩
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨hf, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
        exact getVars_fvar_subset fctx _ name' hmem
      · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
      · exact absurd h (by simp)
    · rcases he with ⟨hf, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
        exact getVars_fvar_subset fctx _ name' hmem
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · exact absurd h (by simp)
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · exact absurd h (by simp)
    -- The Indir branch.
    · rcases he with ⟨_, he⟩ | ⟨_, he⟩
      · exact StrataGenerators.IndirSupport.genIndir_getVars_subset octx _ _ _
          (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha) _ e he
      · exact genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ e he
    -- The IndirPoly branch.
    · exact StrataGenerators.IndirSupport.genIndirPolyCore_getVars_subset fctx octx pctx bctx _ _ _ _ _
        (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha)
        (fun a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ a ha) e he
  case h_15 =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx
        0 .regex) := by
      rw [genLExprBase.eq_def]; exact he
    simp only [mem_support_pure_iff, genLExprBase, mem_support_oneOf_iff, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, mem_support_oneOf_pair_iff, SPMF.mem_support_dite_iff,
               mem_support_bot_iff] at he
    rcases he with (⟨_, h⟩ | ⟨_, ⟨hf, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩) |
      ((⟨hf, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩) |
       (⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨hf, h⟩ | ⟨_, h⟩⟩⟩))
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name' hmem
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · exact absurd h (by simp)
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name' hmem
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · exact absurd h (by simp)
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name' hmem
    · exact absurd h (by simp)
  case h_16 n =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx
        (n + 1) .regex) := by
      rw [genLExprBase.eq_def]; exact he
    simp only [genLExprBase] at he
    have hfreq : e ∈ SPMF.support (frequency
      ([ (1, fun () => genApp (G := SPMF) (genAppArgTy fctx octx tvars bctx n .regex)
          (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) .regex),
         (2, fun () => genIte (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .bool)
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .regex)
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .regex)),
         (2, fun () =>
           if hv : (bvarsOfType bctx .regex).length > 0 then pickBVar bctx .regex hv
           else if hf : (fvarsOfType fctx .regex).length > 0 then pickFVar fctx .regex hf
           else if ho : (opsOfType octx .regex).length > 0 then pickOp octx .regex ho
           else default),
         (2, fun () =>
           if hf : (fvarsOfType fctx .regex).length > 0 then pickFVar fctx .regex hf
           else if hv : (bvarsOfType bctx .regex).length > 0 then pickBVar bctx .regex hv
           else default),
         (2, fun () =>
           if ho : (opsOfType octx .regex).length > 0 then pickOp octx .regex ho
           else if hv : (bvarsOfType bctx .regex).length > 0 then pickBVar bctx .regex hv
           else default),
         (4, fun () =>
           if hi : (findOpsInCtx octx .regex).length > 0
           then genIndir octx .regex (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) hi
           else genLExprBase maxPolyArity fctx octx pctx tvars bctx n .regex),
         (4, fun () =>
           genIndirPolyCore fctx octx pctx bctx .regex
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .regex) maxPolyArity) ]
      ) (by show 0 < 1+2+2+2+2+4+4; omega)) := he
    rw [mem_support_frequency_iff] at hfreq
    obtain ⟨_, g, hg, _, he⟩ := hfreq
    simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hg
    rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp only [genApp, genIte, SPMF.mem_support_bind_iff,
      SPMF.mem_support_pure_iff, SPMF.mem_support_dite_iff, mem_support_bot_iff] at he
    · obtain ⟨τ', hτ'm, arg, harg, fn, hfn, rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hfn,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ harg⟩
    · obtain ⟨c, hc, t, ht, e', he', rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨List.append_subset.mpr
          ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hc,
           genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ ht⟩,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ he'⟩
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨hf, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
        exact getVars_fvar_subset fctx _ name' hmem
      · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
      · exact absurd h (by simp)
    · rcases he with ⟨hf, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
        exact getVars_fvar_subset fctx _ name' hmem
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · exact absurd h (by simp)
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · exact absurd h (by simp)
    -- The Indir branch.
    · rcases he with ⟨_, he⟩ | ⟨_, he⟩
      · exact StrataGenerators.IndirSupport.genIndir_getVars_subset octx _ _ _
          (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha) _ e he
      · exact genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ e he
    -- The IndirPoly branch.
    · exact StrataGenerators.IndirSupport.genIndirPolyCore_getVars_subset fctx octx pctx bctx _ _ _ _ _
        (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha)
        (fun a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ a ha) e he
  case h_17 τ₁ τ₂ =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx 0
        (.map τ₁ τ₂)) := by
      rw [genLExprBase.eq_def]; exact he
    simp only [mem_support_pure_iff, genLExprBase, mem_support_oneOf_iff, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, mem_support_oneOf_pair_iff, SPMF.mem_support_dite_iff,
               mem_support_bot_iff] at he
    rcases he with (⟨_, h⟩ | ⟨_, ⟨hf, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩) |
      ((⟨hf, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩) |
       (⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨hf, h⟩ | ⟨_, h⟩⟩⟩))
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name' hmem
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · exact absurd h (by simp)
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name' hmem
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · exact absurd h (by simp)
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name' hmem
    · exact absurd h (by simp)
  case h_18 n τ₁ τ₂ =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx
        (n + 1) (.map τ₁ τ₂)) := by
      rw [genLExprBase.eq_def]; exact he
    simp only [genLExprBase] at he
    have hfreq : e ∈ SPMF.support (frequency
      ([ (1, fun () => genApp (G := SPMF) (genAppArgTy fctx octx tvars bctx n (.map τ₁ τ₂))
          (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) (.map τ₁ τ₂)),
         (2, fun () => genIte (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .bool)
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n (.map τ₁ τ₂))
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n (.map τ₁ τ₂))),
         (2, fun () =>
           if hv : (bvarsOfType bctx (.map τ₁ τ₂)).length > 0 then pickBVar bctx (.map τ₁ τ₂) hv
           else if hf : (fvarsOfType fctx (.map τ₁ τ₂)).length > 0 then pickFVar fctx (.map τ₁ τ₂) hf
           else if ho : (opsOfType octx (.map τ₁ τ₂)).length > 0 then pickOp octx (.map τ₁ τ₂) ho
           else default),
         (2, fun () =>
           if hf : (fvarsOfType fctx (.map τ₁ τ₂)).length > 0 then pickFVar fctx (.map τ₁ τ₂) hf
           else if hv : (bvarsOfType bctx (.map τ₁ τ₂)).length > 0 then pickBVar bctx (.map τ₁ τ₂) hv
           else default),
         (2, fun () =>
           if ho : (opsOfType octx (.map τ₁ τ₂)).length > 0 then pickOp octx (.map τ₁ τ₂) ho
           else if hv : (bvarsOfType bctx (.map τ₁ τ₂)).length > 0 then pickBVar bctx (.map τ₁ τ₂) hv
           else default),
         (4, fun () =>
           if hi : (findOpsInCtx octx (.map τ₁ τ₂)).length > 0
           then genIndir octx (.map τ₁ τ₂)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) hi
           else genLExprBase maxPolyArity fctx octx pctx tvars bctx n (.map τ₁ τ₂)),
         (4, fun () =>
           genIndirPolyCore fctx octx pctx bctx (.map τ₁ τ₂)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n (.map τ₁ τ₂)) maxPolyArity) ]
      ) (by show 0 < 1+2+2+2+2+4+4; omega)) := he
    rw [mem_support_frequency_iff] at hfreq
    obtain ⟨_, g, hg, _, he⟩ := hfreq
    simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hg
    rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp only [genApp, genIte, SPMF.mem_support_bind_iff,
      SPMF.mem_support_pure_iff, SPMF.mem_support_dite_iff, mem_support_bot_iff] at he
    · obtain ⟨τ', hτ'm, arg, harg, fn, hfn, rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hfn,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ harg⟩
    · obtain ⟨c, hc, t, ht, e', he', rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨List.append_subset.mpr
          ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hc,
           genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ ht⟩,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ he'⟩
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨hf, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
        exact getVars_fvar_subset fctx _ name' hmem
      · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
      · exact absurd h (by simp)
    · rcases he with ⟨hf, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
        exact getVars_fvar_subset fctx _ name' hmem
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · exact absurd h (by simp)
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · exact absurd h (by simp)
    -- The Indir branch.
    · rcases he with ⟨_, he⟩ | ⟨_, he⟩
      · exact StrataGenerators.IndirSupport.genIndir_getVars_subset octx _ _ _
          (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha) _ e he
      · exact genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ e he
    -- The IndirPoly branch.
    · exact StrataGenerators.IndirSupport.genIndirPolyCore_getVars_subset fctx octx pctx bctx _ _ _ _ _
        (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha)
        (fun a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ a ha) e he
  case h_19 τ =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx 0
        (.seq τ)) := by
      rw [genLExprBase.eq_def]; exact he
    simp only [mem_support_pure_iff, genLExprBase, mem_support_oneOf_iff, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, mem_support_oneOf_pair_iff, SPMF.mem_support_dite_iff,
               mem_support_bot_iff] at he
    rcases he with (⟨_, h⟩ | ⟨_, ⟨hf, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩) |
      ((⟨hf, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩) |
       (⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨hf, h⟩ | ⟨_, h⟩⟩⟩))
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name' hmem
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · exact absurd h (by simp)
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name' hmem
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · exact absurd h (by simp)
    · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
    · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
    · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
      exact getVars_fvar_subset fctx _ name' hmem
    · exact absurd h (by simp)
  case h_20 n τ =>
    replace he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx
        (n + 1) (.seq τ)) := by
      rw [genLExprBase.eq_def]; exact he
    simp only [genLExprBase] at he
    have hfreq : e ∈ SPMF.support (frequency
      ([ (1, fun () => genApp (G := SPMF) (genAppArgTy fctx octx tvars bctx n (.seq τ))
          (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) (.seq τ)),
         (2, fun () => genIte (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .bool)
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n (.seq τ))
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n (.seq τ))),
         (2, fun () =>
           if hv : (bvarsOfType bctx (.seq τ)).length > 0 then pickBVar bctx (.seq τ) hv
           else if hf : (fvarsOfType fctx (.seq τ)).length > 0 then pickFVar fctx (.seq τ) hf
           else if ho : (opsOfType octx (.seq τ)).length > 0 then pickOp octx (.seq τ) ho
           else default),
         (2, fun () =>
           if hf : (fvarsOfType fctx (.seq τ)).length > 0 then pickFVar fctx (.seq τ) hf
           else if hv : (bvarsOfType bctx (.seq τ)).length > 0 then pickBVar bctx (.seq τ) hv
           else default),
         (2, fun () =>
           if ho : (opsOfType octx (.seq τ)).length > 0 then pickOp octx (.seq τ) ho
           else if hv : (bvarsOfType bctx (.seq τ)).length > 0 then pickBVar bctx (.seq τ) hv
           else default),
         (4, fun () =>
           if hi : (findOpsInCtx octx (.seq τ)).length > 0
           then genIndir octx (.seq τ) (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) hi
           else genLExprBase maxPolyArity fctx octx pctx tvars bctx n (.seq τ)),
         (4, fun () =>
           genIndirPolyCore fctx octx pctx bctx (.seq τ)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n (.seq τ)) maxPolyArity) ]
      ) (by show 0 < 1+2+2+2+2+4+4; omega)) := he
    rw [mem_support_frequency_iff] at hfreq
    obtain ⟨_, g, hg, _, he⟩ := hfreq
    simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hg
    rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp only [genApp, genIte, SPMF.mem_support_bind_iff,
      SPMF.mem_support_pure_iff, SPMF.mem_support_dite_iff, mem_support_bot_iff] at he
    · obtain ⟨τ', hτ'm, arg, harg, fn, hfn, rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hfn,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ harg⟩
    · obtain ⟨c, hc, t, ht, e', he', rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨List.append_subset.mpr
          ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hc,
           genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ ht⟩,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ he'⟩
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨hf, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
        exact getVars_fvar_subset fctx _ name' hmem
      · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
      · exact absurd h (by simp)
    · rcases he with ⟨hf, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
        exact getVars_fvar_subset fctx _ name' hmem
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · exact absurd h (by simp)
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars]
      · rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars]
      · exact absurd h (by simp)
    -- The Indir branch.
    · rcases he with ⟨_, he⟩ | ⟨_, he⟩
      · exact StrataGenerators.IndirSupport.genIndir_getVars_subset octx _ _ _
          (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha) _ e he
      · exact genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ e he
    -- The IndirPoly branch.
    · exact StrataGenerators.IndirSupport.genIndirPolyCore_getVars_subset fctx octx pctx bctx _ _ _ _ _
        (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha)
        (fun a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ a ha) e he
  case h_9 | h_21 | h_22 | h_23 | h_24 =>
    exact genStrCarrierLeaf_fvars_subset fctx octx bctx _ e he
  case h_10 n | h_25 _ _ n | h_26 _ _ n | h_27 _ _ n | h_28 _ _ n =>
    exact genStrCarrierNode_fvars_subset fctx octx pctx tvars bctx n _ _
      (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha) e he
  case h_29 =>
    -- Other type constructors at depth 0: the three context leaves. A bound-variable
    -- leaf and an operator leaf have no free variables, and the name of a
    -- free-variable leaf comes from `fctx`.
    simp only [mem_support_pure_iff, mem_support_oneOf_iff, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, mem_support_oneOf_pair_iff, SPMF.mem_support_dite_iff,
               mem_support_bot_iff] at he
    rcases he with (⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩) |
      ((⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩) |
       (⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩))
    all_goals first
      | (rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars])
      | (rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars])
      | (rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
         exact getVars_fvar_subset fctx _ name' hmem)
      | exact absurd h (by simp)
  -- Name all 17 binders of the matcher, with `n` third. See the same case of
  -- `genLExprBase_sound`.
  case h_30 _ _ n _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    -- The same three leaves at depth `n + 1`, and the Indir and IndirPoly branches.
    -- The head of each spine is an `.op` node, which has no free variables. Each
    -- argument comes from `genLExprBase … n`, so this theorem's own recursive call
    -- bounds the free variables of the spine.
    have hfreq : e ∈ SPMF.support (frequency (G := SPMF)
      ([ (1, fun () => genApp (G := SPMF) (genAppArgTy fctx octx tvars bctx n τ)
                      (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) τ),
         (2, fun () => genIte (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .bool)
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n τ)
                              (genLExprBase maxPolyArity fctx octx pctx tvars bctx n τ)),
         (2, fun () =>
           if hv : (bvarsOfType bctx τ).length > 0 then pickBVar bctx τ hv
           else if hf : (fvarsOfType fctx τ).length > 0 then pickFVar fctx τ hf
           else if ho : (opsOfType octx τ).length > 0 then pickOp octx τ ho
           else default),
         (2, fun () =>
           if hf : (fvarsOfType fctx τ).length > 0 then pickFVar fctx τ hf
           else if hv : (bvarsOfType bctx τ).length > 0 then pickBVar bctx τ hv
           else if ho : (opsOfType octx τ).length > 0 then pickOp octx τ ho
           else default),
         (2, fun () =>
           if ho : (opsOfType octx τ).length > 0 then pickOp octx τ ho
           else if hv : (bvarsOfType bctx τ).length > 0 then pickBVar bctx τ hv
           else if hf : (fvarsOfType fctx τ).length > 0 then pickFVar fctx τ hf
           else default),
         (4, fun () =>
           if hi : (findOpsInCtx octx τ).length > 0
           then genIndir octx τ (genLExprBase maxPolyArity fctx octx pctx tvars bctx n) hi
           else genLExprBase maxPolyArity fctx octx pctx tvars bctx n τ),
         (4, fun () =>
           genIndirPolyCore fctx octx pctx bctx τ
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n)
             (genLExprBase maxPolyArity fctx octx pctx tvars bctx n τ) maxPolyArity) ]
      ) (by show 0 < 1+2+2+2+2+4+4; omega)) := he
    rw [mem_support_frequency_iff] at hfreq
    obtain ⟨_, g, hg, _, he⟩ := hfreq
    simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hg
    rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp only [genApp, genIte, SPMF.mem_support_bind_iff, mem_support_pure_iff,
      mem_support_oneOf_pair_iff, SPMF.mem_support_dite_iff, mem_support_bot_iff] at he
    · obtain ⟨τ', hτ'm, arg, harg, fn, hfn, rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hfn,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ harg⟩
    · obtain ⟨c, hc, t, ht, e', he', rfl⟩ := he
      simp only [LExpr.getVars]
      exact List.append_subset.mpr
        ⟨List.append_subset.mpr
          ⟨genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ hc,
           genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ ht⟩,
         genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ _ he'⟩
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩
      all_goals first
        | (rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars])
        | (rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars])
        | (rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
           exact getVars_fvar_subset fctx _ name' hmem)
        | exact absurd h (by simp)
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩
      all_goals first
        | (rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars])
        | (rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars])
        | (rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
           exact getVars_fvar_subset fctx _ name' hmem)
        | exact absurd h (by simp)
    · rcases he with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩
      all_goals first
        | (rw [mem_support_pickBVar_iff] at h; obtain ⟨i, _, rfl⟩ := h; simp [LExpr.getVars])
        | (rw [mem_support_pickOp_iff] at h; obtain ⟨nm, _, rfl⟩ := h; simp [LExpr.getVars])
        | (rw [mem_support_pickFVar_iff] at h; obtain ⟨name', hmem, rfl⟩ := h
           exact getVars_fvar_subset fctx _ name' hmem)
        | exact absurd h (by simp)
    · rcases he with ⟨_, he⟩ | ⟨_, he⟩
      · exact StrataGenerators.IndirSupport.genIndir_getVars_subset octx _ _ _
          (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha) _ e he
      · exact genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ e he
    · exact StrataGenerators.IndirSupport.genIndirPolyCore_getVars_subset fctx octx pctx bctx
        _ _ _ _ _
        (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n σ a ha)
        (fun a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx n _ a ha) e he
  termination_by depth
  decreasing_by all_goals omega

set_option maxHeartbeats 1600000 in
/-- With an empty context of free variables, each expression in the support of `genLExprBase` holds no
    free variable. This is a special case of `genLExprBase_fvars_subset`. -/
theorem genLExprBase_no_fvars (octx : OpCtx) (pctx : PolyOpCtx) (tvars : List TyIdentifier)
    (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy) (e : LExpr')
    (he : e ∈ SPMF.support
      (genLExprBase (G := SPMF) maxPolyArity [] octx pctx tvars bctx depth τ)) :
    LExpr.getVars e = [] := by
  have h := genLExprBase_fvars_subset [] octx pctx tvars bctx depth τ e he
  simpa using List.subset_nil.mp h

private theorem mkApps_fvars_subset (base : LExpr') (args : List LExpr')
    (keys : List (Lambda.Identifier Unit))
    (hbase : LExpr.getVars base ⊆ keys) (hargs : ∀ a ∈ args, LExpr.getVars a ⊆ keys) :
    LExpr.getVars (mkApps base args) ⊆ keys := by
  induction args generalizing base with
  | nil => simpa [mkApps] using hbase
  | cons a rest ih =>
    simp only [mkApps, List.foldl_cons]
    apply ih
    · simp only [LExpr.getVars]
      exact List.append_subset.mpr ⟨hbase, hargs a (by simp)⟩
    · intro x hx; exact hargs x (by simp [hx])

private theorem mkApps_no_fvars (base : LExpr') (args : List LExpr')
    (hbase : LExpr.getVars base = []) (hargs : ∀ a ∈ args, LExpr.getVars a = []) :
    LExpr.getVars (mkApps base args) = [] := by
  have h := mkApps_fvars_subset base args []
    (by rw [hbase])
    (by intro a ha; rw [hargs a ha])
  simpa using List.subset_nil.mp h

/-- Each free variable of each argument that `mapM genArg` gives comes from `fctx`, if the hypothesis
    `hArg` says the same about each `genArg σ`.

    The statement holds for an arbitrary `genArg`, for the same reason as the soundness of `genIndir`.
    `genLExpr` instantiates it with `genLExprBase` at the depth floor, and with itself at the smaller
    depth index above the floor. -/
private theorem mapM_genArg_fvars_subset (fctx : FVarCtx)
    (genArg : LMonoTy → SPMF LExpr')
    (hArg : ∀ σ a, a ∈ SPMF.support (genArg σ) →
      LExpr.getVars a ⊆ fctx.map (fun p => (⟨p.1, ()⟩ : Lambda.Identifier Unit)))
    (argTys : List LMonoTy) (args : List LExpr')
    (hargs : args ∈ SPMF.support (List.mapM (m := SPMF) genArg argTys)) :
    ∀ a ∈ args, LExpr.getVars a ⊆ fctx.map (fun p => (⟨p.1, ()⟩ : Lambda.Identifier Unit)) := by
  induction argTys generalizing args with
  | nil =>
    simp only [List.mapM_nil, SPMF.mem_support_pure_iff] at hargs
    subst hargs; intro a ha; simp at ha
  | cons σ rest ih =>
    simp only [List.mapM_cons, SPMF.mem_support_bind_iff, SPMF.mem_support_pure_iff] at hargs
    obtain ⟨x, hx, tl, htl, rfl⟩ := hargs
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hrest
    · exact hArg σ a hx
    · exact ih tl htl a hrest

/-- Each free variable of each argument that `mapM (genLExprBase maxPolyArity fctx …)` gives comes
    from `fctx`. This is a special case of `mapM_genArg_fvars_subset`. -/
private theorem mapM_genLExprBase_fvars_subset (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier)
    (bctx : BVarCtx) (depth : Nat) (argTys : List LMonoTy) (args : List LExpr')
    (hargs : args ∈ SPMF.support (List.mapM (m := SPMF)
      (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx depth) argTys)) :
    ∀ a ∈ args, LExpr.getVars a ⊆ fctx.map (fun p => (⟨p.1, ()⟩ : Lambda.Identifier Unit)) :=
  mapM_genArg_fvars_subset fctx _
    (fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx depth σ a ha) argTys args hargs

/-- With an empty context of free variables, each argument that
    `mapM (genLExprBase maxPolyArity [] …)` gives holds no free variable. -/
private theorem mapM_genLExprBase_no_fvars (octx : OpCtx) (pctx : PolyOpCtx) (tvars : List TyIdentifier)
    (bctx : BVarCtx) (depth : Nat) (argTys : List LMonoTy) (args : List LExpr')
    (hargs : args ∈ SPMF.support (List.mapM (m := SPMF)
      (genLExprBase (G := SPMF) maxPolyArity [] octx pctx tvars bctx depth) argTys)) :
    ∀ a ∈ args, LExpr.getVars a = [] := by
  intro a ha
  have h := mapM_genLExprBase_fvars_subset [] octx pctx tvars bctx depth argTys args hargs a ha
  simpa using List.subset_nil.mp h

/-- Each free variable of an expression in the support of `genIndirPoly` comes from the context
    `fctx`. -/
theorem genIndirPoly_fvars_subset (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier)
    (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy) (maxPolyArity : Nat)
    (genArg : LMonoTy → SPMF LExpr')
    (hArg : ∀ σ a, a ∈ SPMF.support (genArg σ) →
      LExpr.getVars a ⊆ fctx.map (fun p => (⟨p.1, ()⟩ : Lambda.Identifier Unit)))
    (e : LExpr')
    (he : e ∈ SPMF.support
      (genIndirPoly (G := SPMF) fctx octx pctx tvars bctx depth τ maxPolyArity genArg)) :
    LExpr.getVars e ⊆ fctx.map (fun p => (⟨p.1, ()⟩ : Lambda.Identifier Unit)) := by
  -- As in the soundness proof, `genIndirPoly` is the wrapper around `genIndirPolyCore`, so the lemma for
  -- an arbitrary argument generator applies. `genLExprBase_fvars_subset` discharges the fallback.
  exact StrataGenerators.IndirSupport.genIndirPolyCore_getVars_subset fctx octx pctx bctx τ _
    genArg _ maxPolyArity hArg
    (fun a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx depth τ a ha) e he

/-- With an empty context of free variables, each expression in the support of `genIndirPoly` holds no
    free variable. -/
theorem genIndirPoly_no_fvars (octx : OpCtx) (pctx : PolyOpCtx) (tvars : List TyIdentifier)
    (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy) (maxPolyArity : Nat)
    (genArg : LMonoTy → SPMF LExpr')
    (hArg : ∀ σ a, a ∈ SPMF.support (genArg σ) → LExpr.getVars a = [])
    (e : LExpr')
    (he : e ∈ SPMF.support
      (genIndirPoly (G := SPMF) [] octx pctx tvars bctx depth τ maxPolyArity genArg)) :
    LExpr.getVars e = [] := by
  have h := genIndirPoly_fvars_subset [] octx pctx tvars bctx depth τ maxPolyArity genArg
    (fun σ a ha => by rw [hArg σ a ha]; exact List.nil_subset _) e he
  simpa using List.subset_nil.mp h

/-- Each free variable of an expression in the support of `genLExpr` comes from the context `fctx`. -/
theorem genLExpr_fvars_subset (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier)
    (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy) (e : LExpr')
    (he : e ∈ SPMF.support (genLExpr (G := SPMF) fctx octx pctx tvars bctx depth τ maxPolyArity)) :
    LExpr.getVars e ⊆ fctx.map (fun p => (⟨p.1, ()⟩ : Lambda.Identifier Unit)) := by
  -- The induction is on the depth index, as in the soundness proof. Each argument of an Indir rule comes
  -- from `genLExpr` at `n`, so the inductive hypothesis is the `hArg` that the two lemmas above need.
  induction depth generalizing τ e with
  | zero =>
    have hArg : ∀ σ a, a ∈ SPMF.support
        (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx 0 σ) →
        LExpr.getVars a ⊆ fctx.map (fun p => (⟨p.1, ()⟩ : Lambda.Identifier Unit)) :=
      fun σ a ha => genLExprBase_fvars_subset fctx octx pctx tvars bctx 0 σ a ha
    unfold genLExpr at he
    simp only [SPMF.mem_support_dite_iff] at he
    rcases he with ⟨hpos, he⟩ | ⟨_, he⟩
    · rw [mem_support_frequency_iff] at he
      obtain ⟨_, g, hg, _, he⟩ := he
      simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hg
      rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact genLExprBase_fvars_subset fctx octx pctx tvars bctx 0 τ e he
      rw [mem_support_oneOf_pair_iff] at he
      rcases he with he | he
      · unfold genIndir at he
        simp only [SPMF.mem_support_bind_iff, SPMF.mem_support_pure_iff] at he
        obtain ⟨entry, hentry_mem, args, hargs, rfl⟩ := he
        exact mkApps_fvars_subset _ args _
          (by simp only [LExpr.getVars]; exact List.nil_subset _)
          (mapM_genArg_fvars_subset fctx _ hArg _ args hargs)
      · exact genIndirPoly_fvars_subset fctx octx pctx tvars bctx 0 τ _ _ hArg e he
    · rw [mem_support_oneOf_pair_iff] at he
      rcases he with he | he
      · exact genLExprBase_fvars_subset fctx octx pctx tvars bctx 0 τ e he
      · exact genIndirPoly_fvars_subset fctx octx pctx tvars bctx 0 τ _ _ hArg e he
  | succ n ih =>
    have hArg : ∀ σ a, a ∈ SPMF.support
        (genLExpr (G := SPMF) fctx octx pctx tvars bctx n σ maxPolyArity) →
        LExpr.getVars a ⊆ fctx.map (fun p => (⟨p.1, ()⟩ : Lambda.Identifier Unit)) :=
      fun σ a ha => ih σ a ha
    unfold genLExpr at he
    simp only [SPMF.mem_support_dite_iff] at he
    rcases he with ⟨hpos, he⟩ | ⟨_, he⟩
    · rw [mem_support_frequency_iff] at he
      obtain ⟨_, g, hg, _, he⟩ := he
      simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false] at hg
      rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact genLExprBase_fvars_subset fctx octx pctx tvars bctx (n + 1) τ e he
      rw [mem_support_oneOf_pair_iff] at he
      rcases he with he | he
      · unfold genIndir at he
        simp only [SPMF.mem_support_bind_iff, SPMF.mem_support_pure_iff] at he
        obtain ⟨entry, hentry_mem, args, hargs, rfl⟩ := he
        exact mkApps_fvars_subset _ args _
          (by simp only [LExpr.getVars]; exact List.nil_subset _)
          (mapM_genArg_fvars_subset fctx _ hArg _ args hargs)
      · exact genIndirPoly_fvars_subset fctx octx pctx tvars bctx (n + 1) τ _ _ hArg e he
    · rw [mem_support_oneOf_pair_iff] at he
      rcases he with he | he
      · exact genLExprBase_fvars_subset fctx octx pctx tvars bctx (n + 1) τ e he
      · exact genIndirPoly_fvars_subset fctx octx pctx tvars bctx (n + 1) τ _ _ hArg e he

/-- With an empty context of free variables, each expression in the support of `genLExpr` holds no free
    variable. -/
theorem genLExpr_no_fvars (octx : OpCtx) (pctx : PolyOpCtx) (tvars : List TyIdentifier)
    (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy) (e : LExpr')
    (he : e ∈ SPMF.support
      (genLExpr (G := SPMF) [] octx pctx tvars bctx depth τ maxPolyArity)) :
    LExpr.getVars e = [] := by
  have h := genLExpr_fvars_subset [] octx pctx tvars bctx depth τ e he
  simpa using List.subset_nil.mp h

end Lambda.LExpr

-- ── Completeness for genIndirPoly and genLExpr ─────────────────────────

/-- The completeness of `genIndirPoly`. Take an expression of the form
    `mkApps (.op genLoc ⟨name, ()⟩ (some fullArrowTy)) args`, where `(name, concreteArgTys)` is a
    valid entry of `findPolymorphicOps` at some list of sampled types, and each argument is in the
    support of `genLExprBase`. Then the expression is in the support of `genIndirPoly`. -/
theorem genIndirPoly_complete (fctx : FVarCtx) (octx : OpCtx)
    (pctx : PolyOpCtx) (tvars : List TyIdentifier)
    (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy)
    (maxPolyArity : Nat)
    (sampledTys : List LMonoTy)
    (hSampledLen : sampledTys.length = max maxPolyArity (maxBinders pctx))
    (hSampledValid : ∀ σ ∈ sampledTys,
      ((generableTypesFromCtx bctx fctx octx).length > 0 →
        σ ∈ generableTypesFromCtx bctx fctx octx) ∧
      (¬((generableTypesFromCtx bctx fctx octx).length > 0) →
        σ ∈ SPMF.support (pickBaseType (G := SPMF))))
    (name : String) (concreteArgTys : List LMonoTy)
    (hEntry : (name, concreteArgTys) ∈ findPolymorphicOps pctx τ
      (generableTypesFromCtx bctx fctx octx) sampledTys maxPolyArity)
    (genArg : LMonoTy → SPMF LExpr')
    (args : List LExpr')
    (hArgs : List.Forall₂ (fun arg σ => arg ∈ SPMF.support (genArg σ)) args concreteArgTys) :
    let fullArrowTy := concreteArgTys.foldr (fun σ acc => LMonoTy.arrow σ acc) τ
    mkApps (.op genLoc ⟨name, ()⟩ (some fullArrowTy)) args ∈
      SPMF.support
        (genIndirPoly (G := SPMF) fctx octx pctx tvars bctx depth τ maxPolyArity
          genArg) := by
  -- `genIndirPoly` is a wrapper, so the proof also unfolds the core, which holds the `mapM` of the
  -- samples and the `dite` over the candidates.
  unfold genIndirPoly genIndirPolyCore
  simp only [SPMF.mem_support_bind_iff, SPMF.mem_support_pure_iff, SPMF.mem_support_dite_iff]
  -- The list of sampled types is the witness for the `mapM` of the samples.
  refine ⟨sampledTys, sampledTys_mem_support _ _ _ hSampledLen hSampledValid, ?_⟩
  -- Take the branch of the `dite` for a list of candidates that is not empty.
  have hOpsPos : (findPolymorphicOps pctx τ (generableTypesFromCtx bctx fctx octx)
      sampledTys maxPolyArity).length > 0 :=
    List.length_pos_of_mem hEntry
  left
  refine ⟨hOpsPos, ?_⟩
  -- `elements` draws the candidate, so give `(name, concreteArgTys)` as the entry that it draws, and
  -- then the arguments and the two equations.
  refine ⟨(name, concreteArgTys), ?_, args, ?_, ?_⟩
  · -- (name, concreteArgTys) ∈ elements ops _
    rw [mem_support_elements_iff]
    exact hEntry
  · -- args ∈ concreteArgTys.mapM genArg
    exact (mem_support_mapM_iff genArg concreteArgTys args).mpr hArgs
  · -- The expression equals mkApps ...
    rfl

/-- **The support of the base generator is a part of the support of `genLExpr`, at the same depth.**

    `genLExpr` offers `genLExprBase … depth τ` as a branch in *both* arms of its `dite`. It has the
    weight 1 in the `frequency` list when there is a monomorphic Indir candidate, and it is the left part
    of the two-branch `oneOf` in the other arm. Therefore `genLExpr` can give each term that the base generator can
    give, and there is no side condition on the depth or on the context.

    This fact lets the premise for each argument of `isPolyApp_of_hasType` be the plain bundle for the
    completeness of `genLExprBase`, although `genLExpr` draws each argument from *itself* at the smaller
    index. The bundle is keyed to the argument budget `depth - 1`, and not to `depth`. -/
theorem genLExprBase_mem_genLExpr (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy)
    (maxPolyArity : Nat) (e : LExpr')
    (he : e ∈ SPMF.support (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx depth
        τ)) :
    e ∈ SPMF.support
      (genLExpr (G := SPMF) fctx octx pctx tvars bctx depth τ maxPolyArity) := by
  unfold genLExpr
  simp only [SPMF.mem_support_dite_iff]
  by_cases hops : (findOpsInCtx octx τ).length > 0
  · refine Or.inl ⟨hops, ?_⟩
    rw [mem_support_frequency_iff]
    exact ⟨1, _, List.mem_cons_self, by omega, he⟩
  · exact Or.inr ⟨hops, mem_support_oneOf_pair_iff.mpr (Or.inl he)⟩

/-- **The bridge for the argument position.**

    `genLExpr` draws each argument of an Indir rule from `genLExprBase` at the depth 0 when it is at the
    depth floor, and from *itself* at `n` above the floor. This lemma proves membership in that generator,
    which the argument clause of `IsPolyApp` states, from the ordinary bundle for the completeness of
    `genLExprBase`. The bundle must be keyed to the **argument budget** `depth - 1`, and not to `depth`.

    The value `depth - 1` is exact. An argument of a factory application does get one unit of depth less
    than the application itself, because the node of the spine takes one unit. At the floor, `depth - 1`
    is 0, and the argument generator is the base generator. Above the floor,
    `genLExprBase_mem_genLExpr` lifts the output of the base generator into `genLExpr` at `n`, and that is
    where a nested factory application becomes reachable. -/
theorem mem_genArg_of_baseComplete (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (depth : Nat) (σ : LMonoTy)
    (maxPolyArity : Nat)
    (arg : LExpr')
    (hwt : HasTypeA' bctx arg σ)
    (hnames : emptyNames arg)
    (hvars : allVarsInCtx fctx octx arg)
    (hats : AllTypesSimple tvars (depth - 1) bctx arg)
    (hdepth : termDepth bctx arg ≤ depth - 1) :
    arg ∈ SPMF.support ((match (motive := Nat → LMonoTy → SPMF LExpr') depth with
           | 0 => genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx 0
           | n + 1 => fun σ' =>
               genLExpr (G := SPMF) fctx octx pctx tvars bctx n σ' maxPolyArity) σ) := by
  cases depth with
  | zero =>
    exact genLExprBase_complete fctx octx pctx tvars bctx 0 σ arg hwt hnames hvars hats hdepth
  | succ n =>
    simp only [Nat.succ_sub_one] at hats hdepth
    exact genLExprBase_mem_genLExpr fctx octx pctx tvars bctx n σ maxPolyArity arg
      (genLExprBase_complete fctx octx pctx tvars bctx n σ arg hwt hnames hvars hats hdepth)

/-- The expression is a valid application of a polymorphic operator that `genIndirPoly` can reach. There
    are sampled types, an operator entry of `pctx` that unifies with the target type, and arguments that
    are each in the support of `genLExprBase`. -/
def IsPolyApp (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy)
    (maxPolyArity : Nat) (e : LExpr') : Prop :=
  ∃ (sampledTys : List LMonoTy) (name : String)
    (concreteArgTys : List LMonoTy) (args : List LExpr'),
    -- The number of samples that `genIndirPoly` draws.
    sampledTys.length = max maxPolyArity (maxBinders pctx) ∧
    (∀ σ ∈ sampledTys,
      ((generableTypesFromCtx bctx fctx octx).length > 0 →
        σ ∈ generableTypesFromCtx bctx fctx octx) ∧
      (¬((generableTypesFromCtx bctx fctx octx).length > 0) →
        σ ∈ SPMF.support (pickBaseType (G := SPMF)))) ∧
    (name, concreteArgTys) ∈ findPolymorphicOps pctx τ
      (generableTypesFromCtx bctx fctx octx) sampledTys maxPolyArity ∧
    -- Each argument comes from the generator that `genLExpr` uses in the argument position at this
    -- depth. That generator is `genLExprBase` at the depth 0 at the floor, and `genLExpr` at `n` above
    -- the floor. The second case is the one that admits a *nested* factory application.
    List.Forall₂ (fun arg σ =>
      arg ∈ SPMF.support ((match (motive := Nat → LMonoTy → SPMF LExpr') depth with
             | 0 => genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx 0
             | n + 1 => fun σ' =>
                 genLExpr (G := SPMF) fctx octx pctx tvars bctx n σ' maxPolyArity) σ))
      args concreteArgTys ∧
    e = mkApps (.op genLoc ⟨name, ()⟩
      (some (concreteArgTys.foldr (fun σ acc => LMonoTy.arrow σ acc) τ))) args

/-- **The backward direction for the polymorphic case, at the level of the specification.**

    This theorem derives `IsPolyApp` from the *typing judgment* for a full or partial application spine
    over a polymorphic operator. It takes one explicit side condition, `hEntry`, which says that the
    unification search of the generator gives the matching entry of `findPolymorphicOps`.

    The hypothesis `hEntry` therefore holds the one ingredient about unification, which is that the
    `unify` of Strata succeeds at the split point. The proof *derives* each other part from `HasTypeA'`,
    in three steps:

    - The **argument types** come from an inversion of the application spine with
      `mkApps_hasType_inv`. The derivation forces the annotation of the operator to be
      `argTys.foldr arrow τ`, and it gives the type of each argument.
    - The proof **identifies** those argument types with the `concreteArgTys` of the entry, through the
      injectivity of `foldr arrow` at an equal length. Both lists fold to the *same* annotation on the
      `.op` node, and both have the length of the argument list.
    - The **generability of each argument**, which is the fourth part of `IsPolyApp`, comes from the type
      of that argument through the completeness of `genLExprBase`. This step is why the theorem needs
      `HasTypeA'`.

    The premises about the recursive completeness of each argument, which are the same bundle that the
    completeness of `genLExprBase` needs, are true hypotheses. The generability of an argument does not
    follow from its type alone. -/
theorem isPolyApp_of_hasType (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy)
    (name : String) (annot : LMonoTy) (args : List LExpr')
    -- The expression is a spine over an `.op` node that holds the annotation `annot`.
    (hwt : HasTypeA' bctx (mkApps (.op genLoc ⟨name, ()⟩ (some annot)) args) τ)
    -- The side condition about unification. The search of the generator over the split points finds this
    -- operator at the argument types that the typing derivation gives.
    (sampledTys : List LMonoTy) (concreteArgTys : List LMonoTy)
    (hLen : sampledTys.length = max maxPolyArity (maxBinders pctx))
    (hValid : ∀ σ ∈ sampledTys,
      ((generableTypesFromCtx bctx fctx octx).length > 0 →
        σ ∈ generableTypesFromCtx bctx fctx octx) ∧
      (¬((generableTypesFromCtx bctx fctx octx).length > 0) →
        σ ∈ SPMF.support (pickBaseType (G := SPMF))))
    (hEntry : (name, concreteArgTys) ∈ findPolymorphicOps pctx τ
      (generableTypesFromCtx bctx fctx octx) sampledTys maxPolyArity)
    (hAnnot : annot = concreteArgTys.foldr (fun σ acc => LMonoTy.arrow σ acc) τ)
    (hArgLen : args.length = concreteArgTys.length)
    -- The premises about the recursive completeness of each argument. There is one bundle for the
    -- completeness of `genLExprBase` for each argument, keyed by position against `concreteArgTys`.
    --
    -- The depth budget here is `depth - 1`, and not `depth`. `genLExpr` is recursive, so each argument
    -- comes from the generator at the *smaller* index. An argument of a factory application therefore has
    -- one unit of depth less than the application itself, because the node of the spine takes one unit.
    (hArgsComplete : List.Forall₂
      (fun arg _ => emptyNames arg ∧ allVarsInCtx fctx octx arg ∧
        AllTypesSimple tvars (depth - 1) bctx arg ∧ termDepth bctx arg ≤ depth - 1)
      args concreteArgTys) :
    IsPolyApp fctx octx pctx tvars bctx depth τ maxPolyArity
      (mkApps (.op genLoc ⟨name, ()⟩ (some annot)) args) := by
  -- Invert the spine, which gives the argument types `argTys` and the type of each argument.
  obtain ⟨argTys, hbase, hargsTyped⟩ := mkApps_hasType_inv bctx _ args τ hwt
  -- The `.op` node has the type of its annotation, so `annot` is `argTys.foldr arrow τ`.
  cases hbase with
  | op =>
    -- Identify the `argTys` from the typing derivation with the `concreteArgTys` of the entry. Both fold
    -- with `τ` to `annot`, and both have the length of the argument list.
    have hlenTyped : args.length = argTys.length := hargsTyped.length_eq
    have hArgTysEq : argTys = concreteArgTys := by
      apply foldr_arrow_inj_of_length_eq argTys concreteArgTys τ
      · omega
      · rw [← hAnnot]
    subst hArgTysEq
    -- Derive the generability of each argument from its type. The goal is about the generator that
    -- `genLExpr` uses in the argument position, so each argument goes through
    -- `mem_genArg_of_baseComplete`, and not through `genLExprBase_complete` directly.
    have hArgsGen : List.Forall₂
        (fun arg σ =>
          arg ∈ SPMF.support ((match (motive := Nat → LMonoTy → SPMF LExpr') depth with
                 | 0 => genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx 0
                 | n + 1 => fun σ' =>
                     genLExpr (G := SPMF) fctx octx pctx tvars bctx n σ'
                       maxPolyArity) σ))
        args argTys := by
      -- Join the type of each argument with the completeness premise for that argument.
      clear hEntry hwt hAnnot hArgLen hlenTyped
      induction hargsTyped with
      | nil => exact .nil
      | @cons arg σ restA restT hargWt hrestWt ih =>
        cases hArgsComplete with
        | @cons _ _ _ _ hpre hrestPre =>
          obtain ⟨hnames, hvars, hats, hdepth⟩ := hpre
          exact .cons
            (mem_genArg_of_baseComplete fctx octx pctx tvars bctx depth σ maxPolyArity arg
              hargWt hnames hvars hats hdepth)
            (ih hrestPre)
    -- Build the existential of `IsPolyApp`.
    exact ⟨sampledTys, name, argTys, args, hLen, hValid, hEntry, hArgsGen, by rw [hAnnot]⟩

-- ── The well-formedness conditions for `freshenBoundVars` ────────────
--
-- The two disjointness conditions of `SchemeInstAt` are *consequences* of `freshenBoundVars`. Therefore
-- this section derives them from `freshenBoundVars_disjoint`, which is in
-- `HasTypeAGen/Freshening.lean`.
--
-- One true input remains, which is the **closedness of the scheme**. The body of the scheme must name no
-- type variable outside its own binders. Closedness is a property of the entry of `pctx`, and not of
-- `freshenBoundVars`. It holds for each real scheme, such as an entry of `corePolyOps`. It also holds for
-- `factoryPolyOps`, because each entry there has the form `∀ fn.typeArgs. …`.

/-- Both components of `decomposeArrow` mention only the type variables that are
    already free in the type that `decomposeArrow` breaks into parts. The free
    variables of the return type are free in the initial type. The free variables of
    each argument type are also free in the initial type. -/
theorem decomposeArrow_freeVars_subset (t : LMonoTy) :
    (∀ v ∈ (decomposeArrow t).2.freeVars, v ∈ t.freeVars) ∧
    (∀ σ ∈ (decomposeArrow t).1, ∀ v ∈ σ.freeVars, v ∈ t.freeVars) := by
  fun_induction decomposeArrow t with
  | case1 σ rest args ret hrec ih =>
    obtain ⟨ihret, iharg⟩ := ih
    rw [hrec] at ihret iharg
    refine ⟨?_, ?_⟩
    · intro v hv
      show v ∈ LMonoTys.freeVars [σ, rest]
      simp only [LMonoTys.freeVars_of_cons]
      exact List.mem_append_right _ (List.mem_append_left _ (ihret v hv))
    · intro σ' hσ' v hv
      simp only [List.mem_cons] at hσ'
      show v ∈ LMonoTys.freeVars [σ, rest]
      simp only [LMonoTys.freeVars_of_cons]
      rcases hσ' with rfl | hmem
      · exact List.mem_append_left _ hv
      · exact List.mem_append_right _ (List.mem_append_left _ (iharg σ' hmem v hv))
  | case2 ty hne => exact ⟨fun v hv => hv, fun σ hσ => absurd hσ (by simp)⟩

/-- `l.foldr` makes a right-nested arrow type from the argument types in `l` and the
    base type `t`. If a type variable is free in that arrow type, then it is free in
    one of the argument types in `l`, or it is free in `t`. -/
theorem mem_freeVars_foldr_arrow (l : List LMonoTy) (t : LMonoTy) (v : TyIdentifier)
    (h : v ∈ (l.foldr (fun σ acc => LMonoTy.arrow σ acc) t).freeVars) :
    (∃ σ ∈ l, v ∈ σ.freeVars) ∨ v ∈ t.freeVars := by
  induction l with
  | nil => exact Or.inr h
  | cons a rest ih =>
    simp only [List.foldr_cons] at h
    show (∃ σ ∈ a :: rest, v ∈ σ.freeVars) ∨ v ∈ t.freeVars
    have h' : v ∈ LMonoTys.freeVars [a, rest.foldr (fun σ acc => LMonoTy.arrow σ acc) t] := h
    simp only [LMonoTys.freeVars_of_cons, List.mem_append] at h'
    rcases h' with ha | hrest
    · exact Or.inl ⟨a, List.mem_cons_self, ha⟩
    · simp only [LMonoTys.freeVars, List.not_mem_nil, or_false] at hrest
      rcases ih hrest with ⟨σ, hσ, hv⟩ | ht
      · exact Or.inl ⟨σ, List.mem_cons_of_mem _ hσ, hv⟩
      · exact Or.inr ht

/-- **The two well-formedness conditions, derived.**

    `hclosed` is the only input. It gives *scheme closedness*: each type variable of
    the scheme body is one of the binders of that scheme. `freshenBoundVars` gets a
    `varsInUse` set that contains `FV(τ)`. Therefore the fresh bound variables are
    disjoint from `FV(τ)`, and the remaining arrow suffix is also disjoint from
    `FV(τ)`.

    These two conditions are the conjuncts that `SchemeInstAt` demanded as premises
    before. The proof has three steps:
    - `freshenBoundVars_disjoint` gives the disjointness for `freshBoundVars` and for
      `FV(freshMonoTy)`.
    - `decomposeArrow_freeVars_subset` and `mem_freeVars_foldr_arrow` move the second
      result to the `drop k` suffix. The variables of that suffix are a subset of the
      variables of `freshMonoTy`.
    - `List.mem_eraseDups` shows that `FV(τ)` is a part of the `varsInUse` set that
      the generator gives to `freshenBoundVars`. -/
theorem schemeInstAt_freshening_disjoint
    (fctx : FVarCtx) (octx : OpCtx) (bctx : BVarCtx) (τ : LMonoTy)
    (boundVars : List TyIdentifier) (monoTy : LMonoTy)
    (freshBoundVars : List TyIdentifier) (freshMonoTy : LMonoTy)
    (schemeArgTys : List LMonoTy) (retTy : LMonoTy) (k : Nat)
    (hclosed : ∀ v ∈ monoTy.freeVars, v ∈ boundVars)
    (hfresh : freshenBoundVars boundVars monoTy
      ((LMonoTy.freeVars τ ++ (generableTypesFromCtx bctx fctx octx).flatMap
        LMonoTy.freeVars).eraseDups) = (freshBoundVars, freshMonoTy))
    (hdec : decomposeArrow freshMonoTy = (schemeArgTys, retTy)) :
    (∀ v ∈ ((schemeArgTys.drop k).foldr (fun σ acc => LMonoTy.arrow σ acc)
      retTy).freeVars, v ∉ τ.freeVars) ∧
    (∀ v ∈ freshBoundVars, v ∉ τ.freeVars) := by
  obtain ⟨hbv, hbody⟩ :=
    freshenBoundVars_disjoint boundVars monoTy _ hclosed freshBoundVars freshMonoTy hfresh
  -- The `varsInUse` set that the generator gives to `freshenBoundVars` contains `FV(τ)`.
  have hτsub : ∀ v ∈ τ.freeVars, v ∈
      ((LMonoTy.freeVars τ ++ (generableTypesFromCtx bctx fctx octx).flatMap
        LMonoTy.freeVars).eraseDups) :=
    fun v hv => List.mem_eraseDups.mpr (List.mem_append_left _ hv)
  refine ⟨?_, fun v hv hc => hbv v hv (hτsub v hc)⟩
  -- The suffix conjunct: each variable of the suffix is free in `freshMonoTy`.
  intro v hv hc
  have hsub : v ∈ freshMonoTy.freeVars := by
    obtain ⟨hret, harg⟩ := decomposeArrow_freeVars_subset freshMonoTy
    rw [hdec] at hret harg
    rcases mem_freeVars_foldr_arrow _ _ v hv with ⟨σ, hσ, hvσ⟩ | hvret
    · exact harg σ (List.mem_of_mem_drop hσ) v hvσ
    · exact hret v hvret
  exact hbody v hsub (hτsub v hc)

/-- **A witness, at the level of the specification, that the annotation is an instance of a scheme.**

    This predicate holds one existential: the annotation of the `.op` node is a true instance of a scheme
    of `pctx`, at some split point. It is the declarative form of the generator-internal `hEntry`. Each
    witness of the rename and of the decomposition is existentially bound, and an equation pins it.
    Therefore a caller gives only the *scheme*, the *split point* `k`, and the *matcher* `Sm`.

    **No part of the predicate names `Su`.** The matcher condition and the condition on the applied prefix
    both use the substitution `Sm` of the caller. Neither `unifyTypes`, nor its output `Su`, nor the
    sampled types of the generator occurs here. `isPolyApp_of_hasType_specShaped` bridges `Sm` to the `Su`
    of the unifier inside its own proof. It uses `extended_subst_prefix_of_determined` for the applied
    prefix, and `unifyTypes_matching_complete` with `extended_subst_guard2` for the suffix. Therefore
    nothing internal to the generator appears in this predicate, and a caller who reasons from the typing
    judgment can discharge each part.

    **The price is the determinacy of the split point.** A form that does not name `Su` must exclude the
    case of a *sample*. At a split point where a variable of the scheme is absent from the remaining
    suffix, the generator instantiates that variable by a random sample, and no hypothesis about `Sm` can
    force the sample to agree. The determinacy part of the predicate says that each variable of the prefix
    is also a variable of the suffix, and that is the exact restriction. It is a decidable property of the
    scheme and of the split point, so a caller settles it by `decide` or by `simp`. It always holds at
    `k = 0`, where the term applies no argument. It also holds at a full application whenever the result
    type of the scheme names each variable that its inputs name, as in
    `Sequence.append : ∀a. Seq a → Seq a → Seq a`. It fails exactly where a variable of the applied prefix
    is absent from the remaining suffix, as in `Sequence.length : ∀a. Seq a → int` at `k = 1`, which is
    where the generator picks the instance of that variable by a sample. For such a case, use the `hEntry`
    form, `genLExpr_complete_poly_specShaped`, which covers the case of a sample and takes a
    generator-internal premise. `extended_subst_prefix_of_determined` says what a proof needs to remove the
    restriction, which is a limit on the domain of `Su`.

    The intended way to discharge this predicate is from an `OpsConsistentR F e` of the caller, whose
    `.op_in` constructor holds exactly this witness. `schemeInstAt_of_opsConsistentR` in
    `HasTypeAGenOpsConsistent.lean` does that.

    **The well-formedness conditions for `freshenBoundVars` are not premises.** One condition says that
    each fresh bound variable is not free in `τ`, and the other says the same for the remaining arrow
    suffix. Both are consequences of `freshenBoundVars`, and `schemeInstAt_freshening_disjoint` derives
    them. In their place, this predicate takes the weaker structural condition `hclosed`: the body of the
    scheme names no type variable outside its own binders. -/
def SchemeInstAt (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (bctx : BVarCtx) (τ : LMonoTy) (name : String)
    (concreteArgTys : List LMonoTy) (maxPolyArity : Nat) : Prop :=
  ∃ (boundVars : List TyIdentifier) (monoTy : LMonoTy)
    (freshBoundVars : List TyIdentifier) (freshMonoTy : LMonoTy)
    (schemeArgTys : List LMonoTy) (retTy : LMonoTy) (k : Nat) (Sm : Lambda.Subst),
    (name, LTy.forAll boundVars monoTy) ∈ pctx ∧
    freshenBoundVars boundVars monoTy
      ((LMonoTy.freeVars τ ++ (generableTypesFromCtx bctx fctx octx).flatMap
        LMonoTy.freeVars).eraseDups) = (freshBoundVars, freshMonoTy) ∧
    decomposeArrow freshMonoTy = (schemeArgTys, retTy) ∧
    schemeArgTys.length ≤ maxPolyArity ∧
    k < schemeArgTys.length + 1 ∧
    -- **The closedness of the scheme.** The body of the scheme names no type variable outside its own
    -- binders. `schemeInstAt_freshening_disjoint` *derives* the two disjointness conditions from this
    -- one. Closedness is a property of the entry of `pctx`, and not of the generator. It holds for each
    -- real scheme, such as an entry of `corePolyOps` or of `factoryPolyOps`.
    (∀ v ∈ monoTy.freeVars, v ∈ boundVars) ∧
    -- The matcher, at the level of the specification. It does not name `Su`.
    LMonoTy.subst Sm
      ((schemeArgTys.drop k).foldr (fun σ acc => LMonoTy.arrow σ acc) retTy) = τ ∧
    -- **The determinacy of the split point.** Each type variable of the applied prefix also occurs in
    -- the remaining suffix. Therefore the target type `τ` fixes the whole instance, and a random sample
    -- of the generator cannot disagree with `Sm`. `extended_subst_prefix_of_determined` says why this is
    -- the exact boundary of a predicate that does not name `Su`.
    (∀ σ ∈ schemeArgTys.take k, ∀ v ∈ σ.freeVars,
      v ∈ ((schemeArgTys.drop k).foldr
        (fun σ acc => LMonoTy.arrow σ acc) retTy).freeVars) ∧
    -- The applied prefix gives the argument types under the *same* matcher. This part names neither
    -- `unifyTypes` nor `Su`.
    concreteArgTys = (schemeArgTys.take k).map (LMonoTy.subst Sm)

/-- An instance of a scheme at the level of the specification, with a generable type in the
    context, is a candidate of `findPolymorphicOps` for every list of sampled types. -/
theorem findPolymorphicOps_of_schemeInstAt (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (bctx : BVarCtx) (τ : LMonoTy) (name : String) (concreteArgTys : List LMonoTy)
    (maxPolyArity : Nat) (sampledTys : List LMonoTy)
    (hgen : generableTypesFromCtx bctx fctx octx ≠ [])
    (hInst : SchemeInstAt fctx octx pctx bctx τ name concreteArgTys maxPolyArity) :
    (name, concreteArgTys) ∈ findPolymorphicOps pctx τ
      (generableTypesFromCtx bctx fctx octx) sampledTys maxPolyArity := by
  obtain ⟨boundVars, monoTy, freshBoundVars, freshMonoTy, schemeArgTys, retTy, k, Sm,
    hmem, hfresh, hdec, harity, hk, hclosed, hmatch, hdet, hprefix⟩ := hInst
  -- The proof *derives* the two well-formedness conditions from the closedness of the scheme, and
  -- it does not assume them. `freshenBoundVars` cannot add a variable that is free in `τ`, because
  -- it gets a `varsInUse` set that holds each free variable of `τ`.
  obtain ⟨hdisjSuffix, hdisjBV⟩ :=
    schemeInstAt_freshening_disjoint fctx octx bctx τ boundVars monoTy freshBoundVars
      freshMonoTy schemeArgTys retTy k hclosed hfresh hdec
  -- Get the unifier from the matching-completeness theorem of Strata.
  obtain ⟨Su, hunify, hSupat⟩ :=
    unifyTypes_matching_complete _ τ Sm hdisjSuffix hmatch
  -- Discharge `guard2` for the extension with the samples, through `extended_subst_guard2`.
  have hg2 : LMonoTy.subst (substScope ((findFreeTyVars freshBoundVars Su).zip sampledTys) ++ Su)
      ((schemeArgTys.drop k).foldr (fun σ acc => LMonoTy.arrow σ acc) retTy) = τ :=
    extended_subst_guard2 freshBoundVars Su sampledTys _ τ hSupat hdisjBV
  -- Bridge the matcher `Sm` of the caller to the `Su` of the generator, on the applied prefix. The
  -- determinacy hypothesis `hdet` is what makes this step hold with no further condition.
  have hcat : concreteArgTys = (schemeArgTys.take k).map
      (LMonoTy.subst (substScope ((findFreeTyVars freshBoundVars Su).zip sampledTys) ++ Su)) :=
    hprefix.trans (extended_subst_prefix_of_determined schemeArgTys retTy τ k Sm Su
      freshBoundVars sampledTys hdisjSuffix hmatch hSupat hdet)
  -- Build the membership in `findPolymorphicOps`.
  exact findPolymorphicOps_complete pctx τ _ sampledTys name boundVars monoTy hmem
      freshBoundVars freshMonoTy schemeArgTys retTy Su concreteArgTys k maxPolyArity
      hfresh hdec harity hk hunify (Or.inr hgen) hg2 hcat

/-- **The backward direction with no `hEntry`.**

    This theorem derives `IsPolyApp` from the typing judgment and a *witness at the level of the
    specification* that the annotation is an instance of a scheme. It takes no hypothesis about membership
    in `findPolymorphicOps`. The proof *builds* that membership with `findPolymorphicOps_complete`, and it
    discharges the two guards with `unifyTypes_matching_complete` and with `extended_subst_guard2`. The
    theorem covers both cases: the fully determined case, and the case of a sample, where a variable of
    the scheme is absent from the result suffix.

    The premises are three bundles at the level of the specification:
    - `hInst : SchemeInstAt …` is the witness for the instance of the scheme, which gives the scheme in
      `pctx`, the split point and the matcher `Sm`. It replaces the generator-internal `hEntry`. Each
      witness of the rename and of the decomposition is existentially bound inside it, and the matcher
      condition uses `Sm` only. The intended source of this premise is an `OpsConsistentR F e` of the
      caller.
    - `hgen` says that the list of generable types is not empty, which is a cheap fact about the context.
    - `hArgsComplete` is the bundle for the recursive completeness of each argument, as in
      `isPolyApp_of_hasType`. The premises `hAnnot` and `hArgLen` give the shape facts that the typing
      hypothesis forces. -/
theorem isPolyApp_of_hasType_specShaped
    (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy)
    (name : String) (annot : LMonoTy) (args : List LExpr')
    (hwt : HasTypeA' bctx (mkApps (.op genLoc ⟨name, ()⟩ (some annot)) args) τ)
    (sampledTys : List LMonoTy) (concreteArgTys : List LMonoTy)
    (hLen : sampledTys.length = max maxPolyArity (maxBinders pctx))
    (hValid : ∀ σ ∈ sampledTys,
      ((generableTypesFromCtx bctx fctx octx).length > 0 →
        σ ∈ generableTypesFromCtx bctx fctx octx) ∧
      (¬((generableTypesFromCtx bctx fctx octx).length > 0) →
        σ ∈ SPMF.support (pickBaseType (G := SPMF))))
    (hAnnot : annot = concreteArgTys.foldr (fun σ acc => LMonoTy.arrow σ acc) τ)
    (hArgLen : args.length = concreteArgTys.length)
    -- The depth budget is `depth - 1`, because each argument comes from the generator at the smaller
    -- index.
    (hArgsComplete : List.Forall₂
      (fun arg _ => emptyNames arg ∧ allVarsInCtx fctx octx arg ∧
        AllTypesSimple tvars (depth - 1) bctx arg ∧ termDepth bctx arg ≤ depth - 1)
      args concreteArgTys)
    (hgen : generableTypesFromCtx bctx fctx octx ≠ [])
    (hInst : SchemeInstAt fctx octx pctx bctx τ name concreteArgTys maxPolyArity) :
    IsPolyApp fctx octx pctx tvars bctx depth τ maxPolyArity
      (mkApps (.op genLoc ⟨name, ()⟩ (some annot)) args) := by
  have hEntry : (name, concreteArgTys) ∈ findPolymorphicOps pctx τ
      (generableTypesFromCtx bctx fctx octx) sampledTys maxPolyArity :=
    findPolymorphicOps_of_schemeInstAt fctx octx pctx bctx τ name concreteArgTys maxPolyArity
      sampledTys hgen hInst
  -- Apply the backward direction in its `hEntry` form.
  exact isPolyApp_of_hasType fctx octx pctx tvars bctx depth τ name annot args hwt
    sampledTys concreteArgTys hLen hValid hEntry hAnnot hArgLen hArgsComplete

/-- The completeness of `genLExpr`. An expression is in the support if it satisfies the conditions for the
    completeness of `genLExprBase`, or if it is a valid application of a polymorphic operator, which
    `IsPolyApp` states.

    The first case also covers the monomorphic Indir rule. The application rule of `genLExprBase` reaches
    each such expression, because the Indir rule changes the distribution and not the support. -/
theorem genLExpr_complete (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy)
    (maxPolyArity : Nat)
    (e : LExpr')
    (he : (HasTypeA' bctx e τ ∧ emptyNames e ∧ allVarsInCtx fctx octx e ∧
            AllTypesSimple tvars depth bctx e ∧ termDepth bctx e ≤ depth)
          ∨ IsPolyApp fctx octx pctx tvars bctx depth τ maxPolyArity e) :
    e ∈ SPMF.support
      (genLExpr (G := SPMF) fctx octx pctx tvars bctx depth τ maxPolyArity) := by
  unfold genLExpr
  simp only [SPMF.mem_support_dite_iff]
  -- `genLExprBase` has the weight 1 in the `frequency` of two elements. Both it and `genIndirPoly` are
  -- reachable in each branch of the `dite`. In the branch with monomorphic candidates, the proof gives the
  -- witness for the `frequency` through `mem_support_frequency_iff`. The base rule has the weight 1, and
  -- the `pick` between the two Indir rules has the weight 9.
  rcases he with ⟨hwt, hnames, hvars, hats, hdepth⟩ | ⟨sampledTys, name, concreteArgTys, args, hLen, hValid, hEntry, hArgs, rfl⟩
  · -- Case 1: route through genLExprBase (reachable in both dite branches)
    have hbase := genLExprBase_complete (maxPolyArity := maxPolyArity) fctx octx pctx tvars bctx
      depth τ e hwt hnames hvars hats hdepth
    by_cases hops : (findOpsInCtx octx τ).length > 0
    · refine Or.inl ⟨hops, ?_⟩
      rw [mem_support_frequency_iff]
      exact ⟨1, _, List.mem_cons_self, by omega, hbase⟩
    · exact Or.inr ⟨hops, mem_support_oneOf_pair_iff.mpr (Or.inl hbase)⟩
  · -- Case 2: route through genIndirPoly (reachable in both dite branches)
    -- The argument clause of `IsPolyApp` is about exactly the generator that `genLExpr` uses in the
    -- argument position at this depth. Therefore it *is* the witness for `genArg` that the completeness of
    -- `genIndirPoly` needs.
    have hindirpoly := genIndirPoly_complete fctx octx pctx tvars bctx depth τ
      maxPolyArity sampledTys hLen hValid name concreteArgTys hEntry _ args hArgs
    by_cases hops : (findOpsInCtx octx τ).length > 0
    · refine Or.inl ⟨hops, ?_⟩
      rw [mem_support_frequency_iff]
      refine ⟨9, _, List.mem_cons_of_mem _ List.mem_cons_self, by omega, ?_⟩
      rw [mem_support_oneOf_pair_iff]
      exact Or.inr hindirpoly
    · exact Or.inr ⟨hops, mem_support_oneOf_pair_iff.mpr (Or.inr hindirpoly)⟩

/-- **The completeness of the polymorphic case, at the level of the specification.**

    This theorem restates `genLExpr_complete`. Its polymorphic case comes from the *typing judgment*
    `HasTypeA'`, and not from the generator-internal `IsPolyApp`. The polymorphic case has three premises:

    - `hwt` says that the term is a well-typed spine over an `.op` node of `pctx`.
    - `hEntry` is the side condition about unification at the split point.
    - The bundle for the recursive completeness of each argument.

    The proof *derives* `IsPolyApp` with `isPolyApp_of_hasType`, and it then applies `genLExpr_complete`.

    ### Which theorem to use

    This theorem and `genLExpr_complete_poly_fullySpecShaped` have the *same* conclusion, and they differ
    in one premise:

    | | this theorem | `…_fullySpecShaped` |
    |---|---|---|
    | premise about unification | `hEntry`, a membership in `findPolymorphicOps` | `hInst : SchemeInstAt …` and `hgen` |
    | that premise is | **internal to the generator** | at the level of the **specification** |

    Both proofs are free of `sorry`, and both need the same axioms. Strata proves the matching
    completeness of its unifier, which `…_fullySpecShaped` uses. The choice is therefore only about which
    premise you prefer to give.

    **Use this theorem when you can discharge `hEntry` yourself.** Membership in `findPolymorphicOps` is a
    decidable membership in a list, so `decide` or `simp [findPolymorphicOps]` proves it for a concrete
    context, target type and list of sampled types.

    **Use `…_fullySpecShaped` when you want no generator internals in the hypotheses.** That form is the
    honest statement that each well-typed spine is reachable. -/
theorem genLExpr_complete_poly_specShaped
    (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy)
    (name : String) (annot : LMonoTy) (args : List LExpr')
    (hwt : HasTypeA' bctx (mkApps (.op genLoc ⟨name, ()⟩ (some annot)) args) τ)
    (sampledTys : List LMonoTy) (concreteArgTys : List LMonoTy)
    (hLen : sampledTys.length = max maxPolyArity (maxBinders pctx))
    (hValid : ∀ σ ∈ sampledTys,
      ((generableTypesFromCtx bctx fctx octx).length > 0 →
        σ ∈ generableTypesFromCtx bctx fctx octx) ∧
      (¬((generableTypesFromCtx bctx fctx octx).length > 0) →
        σ ∈ SPMF.support (pickBaseType (G := SPMF))))
    (hEntry : (name, concreteArgTys) ∈ findPolymorphicOps pctx τ
      (generableTypesFromCtx bctx fctx octx) sampledTys maxPolyArity)
    (hAnnot : annot = concreteArgTys.foldr (fun σ acc => LMonoTy.arrow σ acc) τ)
    (hArgLen : args.length = concreteArgTys.length)
    -- The depth budget is `depth - 1`, because each argument comes from the generator at the smaller
    -- index.
    (hArgsComplete : List.Forall₂
      (fun arg _ => emptyNames arg ∧ allVarsInCtx fctx octx arg ∧
        AllTypesSimple tvars (depth - 1) bctx arg ∧ termDepth bctx arg ≤ depth - 1)
      args concreteArgTys) :
    (mkApps (.op genLoc ⟨name, ()⟩ (some annot)) args)
      ∈ SPMF.support
        (genLExpr (G := SPMF) fctx octx pctx tvars bctx depth τ maxPolyArity) :=
  genLExpr_complete fctx octx pctx tvars bctx depth τ maxPolyArity _
    (Or.inr (isPolyApp_of_hasType fctx octx pctx tvars bctx depth τ name annot args
      hwt sampledTys concreteArgTys hLen hValid hEntry hAnnot hArgLen hArgsComplete))

/-- **The completeness of the polymorphic case with no `hEntry`.**

    This theorem is like `genLExpr_complete_poly_specShaped`, and it takes no hypothesis about membership
    in `findPolymorphicOps`. In its place it takes the witness of `isPolyApp_of_hasType_specShaped`, at the
    level of the specification. This is the strongest form of the result: each well-typed spine over a
    scheme of `pctx` is reachable, if it satisfies the side conditions about recursive completeness and the
    closedness of the scheme, and no generator internal appears in the hypotheses. The proof *derives* the
    well-formedness conditions for `freshenBoundVars`, and it does not assume them. For the details, read
    `schemeInstAt_freshening_disjoint`.

    ### Which theorem to use

    This theorem and `genLExpr_complete_poly_specShaped` have the *same* conclusion, and they differ in one
    premise:

    | | this theorem | `…_specShaped` |
    |---|---|---|
    | premise about unification | `hInst : SchemeInstAt …` and `hgen` | `hEntry`, a membership in `findPolymorphicOps` |
    | that premise is | at the level of the **specification** | **internal to the generator** |
    | split points covered | the determined ones only | each one, including the case of a sample |

    Both proofs are free of `sorry`, and both need the same axioms. To remove `hEntry`, the proof *builds*
    that membership itself, and it therefore uses the matching completeness of the unifier of Strata. Strata
    proves that theorem, so it needs no further axiom.

    **Use this theorem for the honest statement at the level of the specification**, which names no
    `findPolymorphicOps` in its hypotheses.

    **Use `…_specShaped`** when you prefer to give `hEntry` yourself. It is a decidable membership in a
    list, so `decide` or `simp [findPolymorphicOps]` settles it for concrete arguments. It is also the route
    that reaches a split point where the generator takes a *sample*, which the determinacy condition of
    `SchemeInstAt` excludes.

    The intended source of `SchemeInstAt` is an `OpsConsistentR F e` of the caller, whose `.op_in`
    constructor holds exactly this witness. `schemeInstAt_of_opsConsistentR` performs that step, and
    `genLExpr_complete_poly_opsConsistentR` is this theorem with the premise already discharged. Both are
    in `HasTypeAGenOpsConsistent.lean`, where the `OpsConsistentR` judgment is available. -/
theorem genLExpr_complete_poly_fullySpecShaped
    (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (depth : Nat) (τ : LMonoTy)
    (name : String) (annot : LMonoTy) (args : List LExpr')
    (hwt : HasTypeA' bctx (mkApps (.op genLoc ⟨name, ()⟩ (some annot)) args) τ)
    (sampledTys : List LMonoTy) (concreteArgTys : List LMonoTy)
    (hLen : sampledTys.length = max maxPolyArity (maxBinders pctx))
    (hValid : ∀ σ ∈ sampledTys,
      ((generableTypesFromCtx bctx fctx octx).length > 0 →
        σ ∈ generableTypesFromCtx bctx fctx octx) ∧
      (¬((generableTypesFromCtx bctx fctx octx).length > 0) →
        σ ∈ SPMF.support (pickBaseType (G := SPMF))))
    (hAnnot : annot = concreteArgTys.foldr (fun σ acc => LMonoTy.arrow σ acc) τ)
    (hArgLen : args.length = concreteArgTys.length)
    -- The depth budget is `depth - 1`, because each argument comes from the generator at the smaller
    -- index.
    (hArgsComplete : List.Forall₂
      (fun arg _ => emptyNames arg ∧ allVarsInCtx fctx octx arg ∧
        AllTypesSimple tvars (depth - 1) bctx arg ∧ termDepth bctx arg ≤ depth - 1)
      args concreteArgTys)
    (hgen : generableTypesFromCtx bctx fctx octx ≠ [])
    (hInst : SchemeInstAt fctx octx pctx bctx τ name concreteArgTys maxPolyArity) :
    (mkApps (.op genLoc ⟨name, ()⟩ (some annot)) args)
      ∈ SPMF.support
        (genLExpr (G := SPMF) fctx octx pctx tvars bctx depth τ maxPolyArity) :=
  genLExpr_complete fctx octx pctx tvars bctx depth τ maxPolyArity _
    (Or.inr (isPolyApp_of_hasType_specShaped fctx octx pctx tvars bctx depth τ
      name annot args hwt sampledTys concreteArgTys hLen hValid hAnnot hArgLen
      hArgsComplete hgen hInst))


-- ── A polymorphic application at each position of a subterm ──────────
--
-- `IsPolyApp` describes a polymorphic application at the **root** of the generated term. Therefore
-- `genLExpr_complete`, whose polymorphic case is `IsPolyApp`, says nothing about such an application under
-- an `ite` arm or under a binder body. The results below state where the polymorphic case can appear.
--
-- The key step is `genLExprBase_complete_polyApp`, which says that a polymorphic application is in the
-- support of **`genLExprBase`** itself, and not only in the support of `genLExpr`. Each structural rule,
-- which is `ite`, `abs`, `quant` and `app`, recurses into `genLExprBase`. Therefore the polymorphic case
-- composes into each of those positions, and the three corollaries below give three of them.
--
-- Each statement below is at the `bool` target, where the list of branches is longest and the arithmetic
-- of the witness is hardest. The IndirPoly entry is the *last* element of the branch list of each type.
-- Therefore the other nine type cases differ only in the length of the `.tail` chain, which is the number
-- of `right` steps below, and nothing else in the argument changes.

open StrataGenerators.IndirSupport in
set_option maxHeartbeats 800000 in
/-- **The key step: a polymorphic factory application is in the support of `genLExprBase` itself.**

    The conclusion is about `genLExprBase … (n + 1) .bool`. Therefore it composes with each structural
    rule. Wherever `genLExprBase` recurses, which is an `ite` arm, an `abs` body, a `quant` body, and the
    function and the argument of an application, *this* result is available at that position.

    The premises are the premises for the completeness of `genIndirPoly`, with the argument generator fixed
    to `genLExprBase` at `n`, which is the generator that the branch uses. -/
theorem genLExprBase_complete_polyApp (fctx : FVarCtx) (octx : OpCtx)
    (pctx : PolyOpCtx) (tvars : List TyIdentifier)
    (bctx : BVarCtx) (n : Nat)
    (sampledTys : List LMonoTy)
    (hSampledLen : sampledTys.length = max maxPolyArity (maxBinders pctx))
    (hSampledValid : ∀ σ ∈ sampledTys,
      ((generableTypesFromCtx bctx fctx octx).length > 0 →
        σ ∈ generableTypesFromCtx bctx fctx octx) ∧
      (¬((generableTypesFromCtx bctx fctx octx).length > 0) →
        σ ∈ SPMF.support (pickBaseType (G := SPMF))))
    (name : String) (concreteArgTys : List LMonoTy)
    (hEntry : (name, concreteArgTys) ∈ findPolymorphicOps pctx .bool
      (generableTypesFromCtx bctx fctx octx) sampledTys maxPolyArity)
    (args : List LExpr')
    (hArgs : List.Forall₂
      (fun arg σ => arg ∈ SPMF.support
        (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx n σ))
      args concreteArgTys) :
    mkApps (.op genLoc ⟨name, ()⟩
      (some (concreteArgTys.foldr (fun σ acc => LMonoTy.arrow σ acc) .bool))) args
      ∈ SPMF.support
        (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx (n + 1) .bool) := by
  -- First, the term is in the support of `genIndirPolyCore`, at the argument generator that the branch
  -- gives.
  have hcore : mkApps (.op genLoc ⟨name, ()⟩
      (some (concreteArgTys.foldr (fun σ acc => LMonoTy.arrow σ acc) LMonoTy.bool))) args
      ∈ SPMF.support (genIndirPolyCore (G := SPMF) fctx octx pctx bctx .bool
          (genLExprBase maxPolyArity fctx octx pctx tvars bctx n)
          (genLExprBase maxPolyArity fctx octx pctx tvars bctx n .bool) maxPolyArity) := by
    unfold genIndirPolyCore
    simp only [SPMF.mem_support_bind_iff, SPMF.mem_support_pure_iff, SPMF.mem_support_dite_iff]
    refine ⟨sampledTys, sampledTys_mem_support _ _ _ hSampledLen hSampledValid, ?_⟩
    left
    refine ⟨List.length_pos_of_mem hEntry, (name, concreteArgTys), ?_, args, ?_, rfl⟩
    · rw [mem_support_elements_iff]; exact hEntry
    · exact (mem_support_mapM_iff _ concreteArgTys args).mpr hArgs
  -- Second, that branch is the last entry of the `frequency` list of `genLExprBase` at the `bool` target
  -- and the depth `n + 1`, with the weight 4. The witness must *name* the generator, because the
  -- membership goal alone does not determine a metavariable there.
  rw [norm_bool]
  simp only [genLExprBase]
  rw [mem_support_frequency_iff]
  refine ⟨4, fun () => genIndirPolyCore fctx octx pctx bctx LMonoTy.bool
    (genLExprBase maxPolyArity fctx octx pctx tvars bctx n)
    (genLExprBase maxPolyArity fctx octx pctx tvars bctx n LMonoTy.bool) maxPolyArity, ?_, by omega,
    hcore⟩
  simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false]
  -- The IndirPoly entry is the last element of the list of eleven branches.
  right; right; right; right; right; right; right; right; right; right
  trivial

/-- **A polymorphic application under an `ite` arm.**

    This corollary joins `genLExprBase_complete_polyApp` with the structural `ite` rule, which draws both
    arms from `genLExprBase` at `n`. -/
theorem genLExprBase_polyApp_under_ite (fctx : FVarCtx) (octx : OpCtx)
    (pctx : PolyOpCtx) (tvars : List TyIdentifier)
    (bctx : BVarCtx) (n : Nat)
    (c : LExpr') (hc : c ∈ SPMF.support
      (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx n .bool))
    (polyApp : LExpr')
    (hpoly : polyApp ∈ SPMF.support
      (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx n .bool))
    (elseArm : LExpr') (helse : elseArm ∈ SPMF.support
      (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx n .bool)) :
    (.ite genLoc c polyApp elseArm : LExpr')
      ∈ SPMF.support
        (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx (n + 1) .bool) := by
  rw [norm_bool]
  simp only [genLExprBase]
  rw [mem_support_frequency_iff]
  refine ⟨2, fun () => genIte (genLExprBase maxPolyArity fctx octx pctx tvars bctx n LMonoTy.bool)
    (genLExprBase maxPolyArity fctx octx pctx tvars bctx n LMonoTy.bool)
    (genLExprBase maxPolyArity fctx octx pctx tvars bctx n LMonoTy.bool), ?_, by omega, ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false]
    right; right; left; trivial
  · simp only [genIte, SPMF.mem_support_bind_iff, SPMF.mem_support_pure_iff]
    exact ⟨c, hc, polyApp, hpoly, elseArm, helse, rfl⟩

/-- **A polymorphic application under a `quant` body.**

    The `quant` rule generates its body with `genLExprBase` at `n`, in the *extended* binder context
    `τ' :: bctx`. Therefore `genLExprBase_complete_polyApp` applies there, with that extended context. -/
theorem genLExprBase_polyApp_under_quant (fctx : FVarCtx) (octx : OpCtx)
    (pctx : PolyOpCtx) (tvars : List TyIdentifier)
    (bctx : BVarCtx) (n : Nat) (k : QuantifierKind)
    (τ' : LMonoTy)
    (hτ'gen : τ' ∈ SPMF.support
      (genGenerableTy (G := SPMF) fctx octx tvars bctx n))
    (τ_tr : LMonoTy)
    (hτ_tr_gen : τ_tr ∈ SPMF.support
      (genGenerableTy (G := SPMF) fctx octx tvars bctx n))
    (tr : LExpr') (htr : tr ∈ SPMF.support
      (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars (τ' :: bctx) n τ_tr))
    (body : LExpr') (hbody : body ∈ SPMF.support
      (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars (τ' :: bctx) n .bool)) :
    (.quant genLoc k "" (some τ') tr body : LExpr')
      ∈ SPMF.support
        (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx (n + 1) .bool) := by
  rw [norm_bool]
  simp only [genLExprBase]
  rw [mem_support_frequency_iff]
  cases k with
  | all =>
    refine ⟨2, fun () => genQuant .all (genGenerableTy fctx octx tvars bctx n)
      (fun t => genLExprBase maxPolyArity fctx octx pctx tvars (t :: bctx) n)
      (fun t => genLExprBase maxPolyArity fctx octx pctx tvars (t :: bctx) n LMonoTy.bool), ?_,
          by omega, ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false]
      right; right; right; right; left; trivial
    · simp only [genQuant, SPMF.mem_support_bind_iff, SPMF.mem_support_pure_iff]
      exact ⟨τ', hτ'gen, τ_tr, hτ_tr_gen, tr, htr, body, hbody, rfl⟩
  | exist =>
    refine ⟨2, fun () => genQuant .exist (genGenerableTy fctx octx tvars bctx n)
      (fun t => genLExprBase maxPolyArity fctx octx pctx tvars (t :: bctx) n)
      (fun t => genLExprBase maxPolyArity fctx octx pctx tvars (t :: bctx) n LMonoTy.bool), ?_,
          by omega, ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false]
      right; right; right; right; right; left; trivial
    · simp only [genQuant, SPMF.mem_support_bind_iff, SPMF.mem_support_pure_iff]
      exact ⟨τ', hτ'gen, τ_tr, hτ_tr_gen, tr, htr, body, hbody, rfl⟩

-- ── Completeness with an existential depth ───────────────────────────
--
-- `genLExprBase_complete` and `genLExpr_complete` take an explicit `depth`, and their premise
-- `hdepth : termDepth bctx e ≤ depth` ties the caller to the fuel accounting of the generator. A caller
-- who only wants the statement "this well-typed term is reachable at some depth" should not have to
-- compute that value.
--
-- The corollaries below quantify the depth existentially. They are strictly weaker than the originals,
-- because `termDepth bctx e` is itself the witness. They are therefore corollaries, and not new
-- arguments.
--
-- These forms are useful because the companion bound of the depth-indexed statement is not tight. That
-- bound reads `termDepth e ≤ depthBudget K depth`, and not `≤ depth`, because a full application of an
-- operator of the arity `k` costs `k` levels of `termDepth`. Therefore `hdepth` is *sufficient* for
-- reachability, and it does not *describe* reachability. A statement that names no depth is free of that
-- constant, and also of each future change to `K`.
--
-- One premise is NOT dropped. `AllTypesSimple` is existentially quantified, and it is not removed. It
-- does not follow from `HasTypeA'`, because it also bounds the depth of each type annotation and
-- keeps its type variables within `tvars`. Only the *index* is existential.
--
-- The other direction admits no such treatment. An existential over the conclusion of the bound on the
-- depth, in the form `∃ d, termDepth bctx e ≤ d`, says nothing. It is `⟨termDepth bctx e, Nat.le_refl _⟩`
-- and it reads no part of the generator, so it holds for a term that no depth can give. The quantitative
-- link from the fuel to the output must stay indexed by the depth.

/-- The index of `AllTypesSimple` is an *upper* limit on the depth of each type in a term. Therefore a
    term that satisfies the predicate at the index `n` also satisfies it at `n + 1`. Each case is
    structural, and the only content is the arithmetic on the side conditions about `monoTyDepth`. -/
theorem allTypesSimple_mono (tvars : List TyIdentifier) (n : Nat) (bctx : BVarCtx)
    (e : LExpr') (h : AllTypesSimple tvars n bctx e) :
    AllTypesSimple tvars (n + 1) bctx e := by
  induction h with
  | boolConst => exact .boolConst
  | intConst => exact .intConst
  | strConst => exact .strConst
  | strConstOf => exact .strConstOf
  | rationalConst r => exact .rationalConst r
  | bitvecConst w bv => exact .bitvecConst w bv
  | bvar => exact .bvar
  | fvar => exact .fvar
  | op => exact .op
  | abs hmem _ ih => exact .abs (genLMonoTy_mem_mono (Nat.le_succ _) hmem) ih
  | app τ' hwt hmem _ _ ih1 ih2 =>
      exact .app τ' hwt (genLMonoTy_mem_mono (Nat.le_succ _) hmem) ih1 ih2
  | ite _ _ _ ih1 ih2 ih3 => exact .ite ih1 ih2 ih3
  | eq τ' h1 h2 hmem _ _ ih1 ih2 =>
      exact .eq τ' h1 h2 (genLMonoTy_mem_mono (Nat.le_succ _) hmem) ih1 ih2
  | quant hmem τtr hmemtr hwt _ _ ih1 ih2 =>
      exact .quant (genLMonoTy_mem_mono (Nat.le_succ _) hmem) τtr
        (genLMonoTy_mem_mono (Nat.le_succ _) hmemtr) hwt ih1 ih2

/-- `AllTypesSimple` also holds at each larger index, by repeated use of `allTypesSimple_mono`. This is
    what lets one witness depth serve a whole term in the corollaries below. That witness is the maximum
    of the index for the depth of a type and the depth of the term. -/
theorem allTypesSimple_mono_le (tvars : List TyIdentifier) (m n : Nat) (bctx : BVarCtx)
    (e : LExpr') (hmn : m ≤ n) (h : AllTypesSimple tvars m bctx e) :
    AllTypesSimple tvars n bctx e := by
  induction n with
  | zero => rwa [Nat.le_zero.mp hmn] at h
  | succ k ih =>
    rcases Nat.lt_or_ge m (k + 1) with hlt | hge
    · exact allTypesSimple_mono tvars k bctx e (ih (by omega))
    · rwa [(by omega : m = k + 1)] at h

/-- **Completeness of `genLExprBase` with an existential depth.** Each well-typed term whose annotations
    are simple at *some* index is reachable at *some* depth. The caller therefore computes no `termDepth`.

    The witness is `max m (termDepth bctx e)`. That value is large enough for the depth of the tree of the
    term, and `allTypesSimple_mono_le` makes it large enough for the index `m` of the annotations. -/
theorem genLExprBase_complete_exists (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (τ : LMonoTy)
    (e : LExpr')
    (hwt : HasTypeA' bctx e τ)
    (hnames : emptyNames e)
    (hvars : allVarsInCtx fctx octx e)
    (hats : ∃ m, AllTypesSimple tvars m bctx e) :
    ∃ depth, e ∈ SPMF.support
      (genLExprBase (G := SPMF) maxPolyArity fctx octx pctx tvars bctx depth τ) := by
  obtain ⟨m, hm⟩ := hats
  refine ⟨max m (termDepth bctx e), ?_⟩
  exact genLExprBase_complete fctx octx pctx tvars bctx (max m (termDepth bctx e)) τ e hwt
    hnames hvars (allTypesSimple_mono_le tvars m _ bctx e (by omega) hm) (by omega)

/-- **Completeness of `genLExpr` with an existential depth.** This corollary is the `genLExpr` form of
    `genLExprBase_complete_exists`, and it goes through the base case of `genLExpr_complete`.

    It lifts the base case only. The argument clause of `IsPolyApp` is about the generator that the depth
    selects, which is `genLExprBase` at the depth 0 at the floor and `genLExpr` at `n` above the floor. A
    larger `depth` therefore *changes which generator the clause names*, and it does not only relax a
    numeric bound. Monotonicity is therefore not free here, as it is for `AllTypesSimple` and for
    `termDepth`, and this corollary makes no claim about it. Such a claim needs its own lemma about the
    monotonicity of the support of `genLExpr`. For the polymorphic case, use
    `genLExprBase_complete_polyApp`, which places the application inside `genLExprBase` and therefore at
    each position of a subterm, or use one of the wrappers at the level of the specification. -/
theorem genLExpr_complete_exists (fctx : FVarCtx) (octx : OpCtx) (pctx : PolyOpCtx)
    (tvars : List TyIdentifier) (bctx : BVarCtx) (τ : LMonoTy)
    (maxPolyArity : Nat) (e : LExpr')
    (hwt : HasTypeA' bctx e τ)
    (hnames : emptyNames e)
    (hvars : allVarsInCtx fctx octx e)
    (hats : ∃ m, AllTypesSimple tvars m bctx e) :
    ∃ depth, e ∈ SPMF.support
      (genLExpr (G := SPMF) fctx octx pctx tvars bctx depth τ maxPolyArity) := by
  obtain ⟨m, hm⟩ := hats
  refine ⟨max m (termDepth bctx e), ?_⟩
  exact genLExpr_complete fctx octx pctx tvars bctx (max m (termDepth bctx e)) τ maxPolyArity e
    (Or.inl ⟨hwt, hnames, hvars,
      allTypesSimple_mono_le tvars m _ bctx e (by omega) hm, by omega⟩)
