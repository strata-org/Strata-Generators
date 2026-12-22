import StrataGenerators.StmtHasTypeAGenComplete
import Strata.Languages.Core.StatementProps
import Strata.Languages.Core.ProcedureProps

open Lambda LExpr RandomChoice Core Imperative TypeSpec ArbString
open StrataGenerators.Stmt StrataGenerators.Procedure StrataGenerators.Function

/-!
# Completeness of `genStmt` and `genStmtChain` with an existential size and body-length cap

`spec_complete_at` is stated at a fixed size `n` and a fixed body-length cap `k`, and its side
conditions `AlphabetOk`, `CallOk` and `ExprOk` mention both. This module states completeness with
side conditions that mention neither:

* `spec_complete`: a well-typed statement that meets the size-free side conditions is in the support
  of `genStmt … n k` for *some* `n` and `k`.
* `spec_complete_chain_ev`: a well-typed statement chain that meets them is in the support of
  `genStmtChain` at its own length, at every large enough `n` and `k`. A caller that fixes the size
  and the body-length cap for other reasons, such as a procedure, uses this form.

Both hold for every list `imm` of immutable variables, under `WritesOk imm`, and for every polymorphic
operator context `pctx`.

The size-free side conditions are `AlphabetOkE`, `CallOkE` and `ExprOkE`. They keep every clause of
`AlphabetOk`, `CallOk` and `ExprOk` about a name, a shape or a call recipe, drop every clause about a
length, and use `ExprReach`, "reachable by `genLExpr` at every large enough depth", for an
expression. `exprReach_of_syntactic` discharges `ExprReach` from the syntactic side conditions of
`genLExpr_complete`, which do not mention a depth.

The `*_eventually` lemmas show that each size-free condition gives the size-indexed one at every large
enough `n` (and `k`). The theorems apply `spec_complete_at` at the largest of these thresholds, so
the proof needs no lemma about the monotonicity of a support in the size.
-/

namespace StrataGenerators

-- ── "Eventually" ─────────────────────────────────────────────────────────────

/-- `P n` holds at every `n` from some threshold on. -/
def Eventually (P : Nat → Prop) : Prop := ∃ N, ∀ n, N ≤ n → P n

theorem Eventually.and {P Q : Nat → Prop} (hP : Eventually P) (hQ : Eventually Q) :
    Eventually fun n => P n ∧ Q n := by
  obtain ⟨N, hN⟩ := hP; obtain ⟨M, hM⟩ := hQ
  exact ⟨max N M, fun n h => ⟨hN n (by omega), hM n (by omega)⟩⟩

theorem Eventually.of_forall {P : Nat → Prop} (h : ∀ n, P n) : Eventually P := ⟨0, fun n _ => h n⟩

theorem Eventually.mono {P Q : Nat → Prop} (hP : Eventually P) (h : ∀ n, P n → Q n) :
    Eventually Q := by
  obtain ⟨N, hN⟩ := hP; exact ⟨N, fun n hn => h n (hN n hn)⟩

/-- A condition that holds eventually also holds eventually one level up, at `n - 1`. -/
theorem Eventually.pred {P : Nat → Prop} (hP : Eventually P) : Eventually fun n => P (n - 1) := by
  obtain ⟨N, hN⟩ := hP; exact ⟨N + 1, fun n h => hN (n - 1) (by omega)⟩

theorem Eventually.forall_mem {α : Type} {P : α → Nat → Prop} :
    ∀ (l : List α), (∀ a ∈ l, Eventually (P a)) → Eventually fun n => ∀ a ∈ l, P a n
  | [], _ => .of_forall fun _ _ h => nomatch h
  | a :: l, h =>
    ((h a (by simp)).and (Eventually.forall_mem l fun b hb => h b (by simp [hb]))).mono
      fun _ ⟨ha, hl⟩ b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hl b hb

theorem Eventually.forall₂ {α β : Type} {R : α → β → Nat → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ (fun a b => Eventually (R a b)) l₁ l₂ →
      Eventually fun n => List.Forall₂ (fun a b => R a b n) l₁ l₂
  | _, _, .nil => .of_forall fun _ => .nil
  | _, _, .cons h hs => (h.and (Eventually.forall₂ hs)).mono fun _ ⟨h₁, h₂⟩ => .cons h₁ h₂

theorem le_eventually (a : Nat) : Eventually (a ≤ ·) := ⟨a, fun _ h => h⟩

/-- A type that `genLMonoTy` reaches at some depth, it reaches at every large enough depth. -/
theorem genLMonoTy_eventually {tvars : List TyIdentifier} {τ : LMonoTy}
    (h : ∃ m, τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)) :
    Eventually fun n => τ ∈ SPMF.support (genLMonoTy (G := SPMF) tvars n) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, fun n hn => (genLMonoTy_support tvars n τ).mpr
    (inGenLMonoTySupport_mono tvars m n τ hn ((genLMonoTy_support tvars m τ).mp hm))⟩

end StrataGenerators

namespace StrataGenerators.Stmt.SpecComplete
variable {octx : OpCtx} {tvars : List TyIdentifier} {pctx : PolyOpCtx} {maxPolyArity : Nat}

-- ── Expressions reachable at every large enough depth ───────────────────────

/-- `e` is in `genLExpr`'s support at the type `τ`, in the scope `ctx`, at every large enough
    depth. -/
def ExprReach (ctx : VarCtx) (τ : LMonoTy) (e : Expression.Expr) : Prop :=
  Eventually fun d => e ∈ SPMF.support (genLExpr (G := SPMF) (maxNumArgs := maxPolyArity)
      ctx.toFVarCtx octx pctx tvars [] d τ)

/-- `ExprReach` from the syntactic side conditions of `genLExpr_complete`, none of which mentions
    a depth. -/
theorem exprReach_of_syntactic (ctx : VarCtx) (τ : LMonoTy) (e : Expression.Expr)
    (hwt : HasTypeA' [] e τ) (hnames : emptyNames e) (hvars : allVarsInCtx ctx.toFVarCtx octx e)
    (hats : ∃ m, AllTypesSimple tvars m [] e) :
    ExprReach (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity) ctx τ
        e := by
  obtain ⟨m, hm⟩ := hats
  exact ⟨max m (termDepth [] e), fun d hd => genLExpr_complete _ _ _ _ _ d τ maxPolyArity e
    (.inl ⟨hwt, hnames, hvars, allTypesSimple_mono_le tvars m d [] e (by omega) hm, by omega⟩)⟩

-- ── The size-free alphabet condition ────────────────────────────────────────

mutual
/-- `AlphabetOk` without its size and length clauses: the name clauses, and an `init` type that
    `genLMonoTy` reaches at *some* depth. -/
def AlphabetOkE (tvars : List TyIdentifier) : Statement → Prop
  | .cmd (CmdExt.cmd (.init x (.forAll [] mty) _ _)) =>
      x.name ∈ SPMF.support (genIdentName (G := SPMF)) ∧
      ∃ m, mty ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)
  | .cmd (CmdExt.cmd (.init _ _ _ _)) => True
  | .cmd (CmdExt.cmd (.set _ _ _)) => True
  | .cmd (CmdExt.cmd (.assert l _ _)) => l ∈ SPMF.support (genIdentName (G := SPMF))
  | .cmd (CmdExt.cmd (.assume l _ _)) => l ∈ SPMF.support (genIdentName (G := SPMF))
  | .cmd (CmdExt.cmd (.cover l _ _)) => l ∈ SPMF.support (genIdentName (G := SPMF))
  | .cmd (CmdExt.call _ _ _ _) => True
  | .block label body _ =>
      label ∈ SPMF.support (genIdentName (G := SPMF)) ∧ AlphabetOkEList tvars body
  | .ite _ t e _ => AlphabetOkEList tvars t ∧ AlphabetOkEList tvars e
  | .loop _ _ invs body _ =>
      (∀ p ∈ invs, p.1 ∈ SPMF.support (genIdentName (G := SPMF))) ∧ AlphabetOkEList tvars body
  | .exit _ _ => True

/-- `AlphabetOkE` lifted to a statement list. -/
def AlphabetOkEList (tvars : List TyIdentifier) : List Statement → Prop
  | [] => True
  | s :: ss => AlphabetOkE tvars s ∧ AlphabetOkEList tvars ss
end

/-- `AlphabetOk` holds at every large enough body-length cap `k` and size `n`. -/
private def AlphabetOkEv (tvars : List TyIdentifier) (s : Statement) : Prop :=
  ∃ K, Eventually fun n => ∀ k, K ≤ k → AlphabetOk tvars k n s

/-- `AlphabetOkList` holds at every large enough body-length cap `k` and size `n`. -/
private def AlphabetOkListEv (tvars : List TyIdentifier) (ss : List Statement) : Prop :=
  ∃ K, Eventually fun n => ∀ k, K ≤ k → AlphabetOkList tvars k n ss

private theorem AlphabetOkListEv.cons {s : Statement} {ss : List Statement}
    (hs : AlphabetOkEv tvars s) (hss : AlphabetOkListEv tvars ss) :
    AlphabetOkListEv tvars (s :: ss) := by
  obtain ⟨K₁, h₁⟩ := hs; obtain ⟨K₂, h₂⟩ := hss
  exact ⟨max K₁ K₂, (h₁.and h₂).mono fun _ ⟨a, b⟩ k hk =>
    ⟨a k (by omega), b k (by omega)⟩⟩

/-- A nested body: the body's condition one size smaller, and its length at most the body-length
    cap. -/
private theorem AlphabetOkListEv.nested {ss : List Statement} (h : AlphabetOkListEv tvars ss) :
    ∃ K, Eventually fun n => ∀ k, K ≤ k →
      ss.length ≤ k ∧ AlphabetOkList tvars k (n - 1) ss := by
  obtain ⟨K, hK⟩ := h
  exact ⟨max K ss.length, hK.pred.mono fun _ h k hk => ⟨by omega, h k (by omega)⟩⟩

mutual
theorem alphabetOkE_eventually : ∀ (s : Statement), AlphabetOkE tvars s → AlphabetOkEv tvars s
  | .cmd (CmdExt.cmd (.init x (.forAll [] mty) _ _)), ⟨hx, hm⟩ =>
    ⟨0, (genLMonoTy_eventually hm).mono fun _ h _ _ => ⟨hx, h⟩⟩
  | .cmd (CmdExt.cmd (.init _ (.forAll (_ :: _) _) _ _)), _ =>
    ⟨0, .of_forall fun _ _ _ => by simp [AlphabetOk]⟩
  | .cmd (CmdExt.cmd (.set _ _ _)), _ => ⟨0, .of_forall fun _ _ _ => by simp [AlphabetOk]⟩
  | .cmd (CmdExt.cmd (.assert _ _ _)), h =>
    ⟨0, .of_forall fun _ _ _ => by simpa [AlphabetOk, AlphabetOkE] using h⟩
  | .cmd (CmdExt.cmd (.assume _ _ _)), h =>
    ⟨0, .of_forall fun _ _ _ => by simpa [AlphabetOk, AlphabetOkE] using h⟩
  | .cmd (CmdExt.cmd (.cover _ _ _)), h =>
    ⟨0, .of_forall fun _ _ _ => by simpa [AlphabetOk, AlphabetOkE] using h⟩
  | .cmd (CmdExt.call _ _ _ _), _ => ⟨0, .of_forall fun _ _ _ => by simp [AlphabetOk]⟩
  | .block _ body _, ⟨hl, hb⟩ => by
    obtain ⟨K, N, h⟩ := (alphabetOkEList_eventually body hb).nested
    refine ⟨K, N + 1, fun n hn k hk => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa [AlphabetOk, hl] using h (n + 1) (by omega) k hk
  | .ite _ t e _, ⟨ht, he⟩ => by
    obtain ⟨K₁, h₁⟩ := (alphabetOkEList_eventually t ht).nested
    obtain ⟨K₂, h₂⟩ := (alphabetOkEList_eventually e he).nested
    obtain ⟨N, h⟩ := h₁.and h₂
    refine ⟨max K₁ K₂, N + 1, fun n hn k hk => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := (h (n + 1) (by omega)).imp (· k (by omega)) (· k (by omega))
    simpa [AlphabetOk] using ⟨a, c, b, d⟩
  | .loop _ _ invs body _, ⟨hi, hb⟩ => by
    obtain ⟨K, N, h⟩ := (alphabetOkEList_eventually body hb).nested
    refine ⟨max K invs.length, N + 1, fun n hn k hk => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨a, b⟩ := h (n + 1) (by omega) k (by omega)
    simp only [AlphabetOk]
    exact ⟨by omega, hi, a, b⟩
  | .exit _ _, _ => ⟨0, .of_forall fun _ _ _ => by simp [AlphabetOk]⟩

theorem alphabetOkEList_eventually :
    ∀ (ss : List Statement), AlphabetOkEList tvars ss → AlphabetOkListEv tvars ss
  | [], _ => ⟨0, .of_forall fun _ _ _ => by simp [AlphabetOkList]⟩
  | s :: ss, ⟨hs, hss⟩ =>
    AlphabetOkListEv.cons (alphabetOkE_eventually s hs) (alphabetOkEList_eventually ss hss)
end

-- ── The size-free expression condition ──────────────────────────────────────

/-- `CmdExprOk` with `ExprReach` in place of reachability at one depth. -/
def CmdExprOkE (ctx : VarCtx) : Cmd Expression → Prop
  | .init _ (.forAll [] mty) (.det e) _ => ExprReach (octx := octx) (tvars := tvars)
      (pctx := pctx) (maxPolyArity := maxPolyArity) ctx mty e
  | .init _ _ _ _ => True
  | .set x (.det e) _ =>
      ∀ mty, Map.find? ctx x = some mty →
        ExprReach (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity)
            ctx mty e
  | .set _ _ _ => True
  | .assert _ e _ => ExprReach (octx := octx) (tvars := tvars) (pctx := pctx)
      (maxPolyArity := maxPolyArity) ctx .bool e
  | .assume _ e _ => ExprReach (octx := octx) (tvars := tvars) (pctx := pctx)
      (maxPolyArity := maxPolyArity) ctx .bool e
  | .cover _ e _ => ExprReach (octx := octx) (tvars := tvars) (pctx := pctx)
      (maxPolyArity := maxPolyArity) ctx .bool e

mutual
/-- `ExprOk` with `ExprReach` in place of reachability at one depth. It needs no size, so a
    nested body is checked in its own scope only. -/
def ExprOkE (ctx : VarCtx) : Statement → Prop
  | .cmd (CmdExt.cmd c) => CmdExprOkE (octx := octx) (tvars := tvars) (pctx := pctx)
      (maxPolyArity := maxPolyArity) ctx c
  | .cmd (CmdExt.call _ _ _ _) => True
  | .block _ body _ => ExprOkEList ctx body
  | .ite cond t e _ =>
      (∀ g, cond = .det g → ExprReach (octx := octx) (tvars := tvars) (pctx := pctx)
          (maxPolyArity := maxPolyArity) ctx .bool g) ∧
      ExprOkEList ctx t ∧ ExprOkEList ctx e
  | .loop guard measure invs body _ =>
      (∀ g, guard = .det g → ExprReach (octx := octx) (tvars := tvars) (pctx := pctx)
          (maxPolyArity := maxPolyArity) ctx .bool g) ∧
      (∀ m, measure = some m → ExprReach (octx := octx) (tvars := tvars) (pctx := pctx)
          (maxPolyArity := maxPolyArity) ctx .int m) ∧
      (∀ p ∈ invs, ExprReach (octx := octx) (tvars := tvars) (pctx := pctx)
          (maxPolyArity := maxPolyArity) ctx .bool p.2) ∧
      ExprOkEList ctx body
  | .exit _ _ => True

/-- `ExprOkE` lifted to a statement chain, threading the scope with `stepCtx`. -/
def ExprOkEList (ctx : VarCtx) : List Statement → Prop
  | [] => True
  | s :: ss => ExprOkE ctx s ∧ ExprOkEList (stepCtx ctx s) ss
end

/-- A command whose expressions are each reachable at every large enough depth satisfies
    `CmdExprOk` at every large enough size. -/
theorem cmdExprOkE_eventually (ctx : VarCtx) :
    ∀ (c : Cmd Expression), CmdExprOkE (octx := octx) (tvars := tvars) (pctx := pctx)
        (maxPolyArity := maxPolyArity) ctx c →
      Eventually fun n => CmdExprOk (octx := octx) (tvars := tvars) (pctx := pctx)
          (maxPolyArity := maxPolyArity) ctx n c
  | .init _ (.forAll [] _) (.det _) _, h => h
  | .init _ (.forAll [] _) .nondet _, _ => .of_forall fun _ => trivial
  | .init _ (.forAll (_ :: _) _) _ _, _ => .of_forall fun _ => trivial
  | .set x (.det _) _, h => by
    cases hf : Map.find? ctx x with
    | none => exact .of_forall fun _ mty hm => by simp [hf] at hm
    | some mty =>
      exact (h mty hf).mono fun _ hn mty' hm => by rw [hf] at hm; cases hm; exact hn
  | .set _ .nondet _, _ => .of_forall fun _ => trivial
  | .assert _ _ _, h => h
  | .assume _ _ _, h => h
  | .cover _ _ _, h => h

/-- A guard that is reachable whenever it is deterministic. -/
private theorem guard_eventually {ctx : VarCtx} {τ : LMonoTy} :
    ∀ (g : ExprOrNondet Expression),
      (∀ e, g = .det e → ExprReach (octx := octx) (tvars := tvars) (pctx := pctx)
          (maxPolyArity := maxPolyArity) ctx τ e) →
      Eventually fun n => ∀ e, g = .det e →
        e ∈ SPMF.support (genLExpr (G := SPMF) (maxNumArgs := maxPolyArity) ctx.toFVarCtx octx
            pctx tvars [] n τ)
  | .det e, h => (h e rfl).mono fun _ hn _ he => by cases he; exact hn
  | .nondet, _ => .of_forall fun _ _ he => nomatch he

/-- A measure that is reachable whenever it is present. -/
private theorem measure_eventually {ctx : VarCtx} :
    ∀ (m : Option Expression.Expr),
      (∀ e, m = some e → ExprReach (octx := octx) (tvars := tvars) (pctx := pctx)
          (maxPolyArity := maxPolyArity) ctx .int e) →
      Eventually fun n => ∀ e, m = some e →
        e ∈ SPMF.support (genLExpr (G := SPMF) (maxNumArgs := maxPolyArity) ctx.toFVarCtx octx
            pctx tvars [] n .int)
  | some e, h => (h e rfl).mono fun _ hn _ he => by cases he; exact hn
  | none, _ => .of_forall fun _ _ he => nomatch he

mutual
/-- A statement whose expressions are each reachable at every large enough depth satisfies
    `ExprOk` at every large enough size: each expression is reached at the size of its own nesting
    level. -/
theorem exprOkE_eventually : ∀ (ctx : VarCtx) (s : Statement),
    ExprOkE (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity) ctx s →
      Eventually fun n => ExprOk (octx := octx) (tvars := tvars) (pctx := pctx)
          (maxPolyArity := maxPolyArity) ctx n s
  | ctx, .cmd (CmdExt.cmd c), h => cmdExprOkE_eventually ctx c h
  | _, .cmd (CmdExt.call _ _ _ _), _ => .of_forall fun _ => trivial
  | ctx, .block _ body _, h => (exprOkEList_eventually ctx body h).pred
  | ctx, .ite cond t e _, ⟨hg, ht, he⟩ =>
    ((guard_eventually cond hg).and ((exprOkEList_eventually ctx t ht).pred.and
      (exprOkEList_eventually ctx e he).pred)).mono fun _ h => h
  | ctx, .loop guard measure invs body _, ⟨hg, hm, hi, hb⟩ =>
    ((guard_eventually guard hg).and ((measure_eventually measure hm).and
      ((Eventually.forall_mem invs hi).and (exprOkEList_eventually ctx body hb).pred))).mono
      fun _ h => h
  | _, .exit _ _, _ => .of_forall fun _ => trivial

/-- A statement chain whose expressions are each reachable at every large enough depth satisfies
    `ExprOkList` at every large enough size. -/
theorem exprOkEList_eventually : ∀ (ctx : VarCtx) (ss : List Statement),
    ExprOkEList (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity) ctx
        ss →
      Eventually fun n => ExprOkList (octx := octx) (tvars := tvars) (pctx := pctx)
          (maxPolyArity := maxPolyArity) ctx n ss
  | _, [], _ => .of_forall fun _ => trivial
  | ctx, s :: ss, ⟨hs, hss⟩ =>
    (exprOkE_eventually ctx s hs).and (exprOkEList_eventually (stepCtx ctx s) ss hss)
end

-- ── The sampler clause of a call follows from the typing of the procedure ───

/-- `sampleTyArg` at a larger size draws every type it draws at a smaller size. -/
theorem sampleTyArg_mem_mono {m m' : Nat} (hle : m ≤ m') (kt : Lambda.KnownTypes)
    (gt : List LMonoTy) (t : LMonoTy)
    (h : t ∈ SPMF.support (sampleTyArg (G := SPMF) kt tvars m gt)) :
    t ∈ SPMF.support (sampleTyArg (G := SPMF) kt tvars m' gt) := by
  unfold sampleTyArg at h ⊢
  dsimp only at h ⊢
  by_cases hg : (gt.filter (tyVarsWithin tvars)).length > 0
  · simp only [hg, ↓reduceDIte] at h ⊢
    rw [mem_support_frequency_iff] at h ⊢
    obtain ⟨w, g, hmemg, hw, hmem⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmemg
    rcases hmemg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨3, fun _ => elements (gt.filter (tyVarsWithin tvars))
        (List.ne_nil_of_length_pos hg), by simp, hw, hmem⟩
    · have hone : ((1 : Nat), fun _ : Unit => genKnownTy (G := SPMF) kt tvars m') ∈
          ([(3, fun _ : Unit => elements (gt.filter (tyVarsWithin tvars))
            (List.ne_nil_of_length_pos hg)),
            (1, fun _ : Unit => genKnownTy kt tvars m')] :
            List (Nat × (Unit → SPMF LMonoTy))) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_true]
      exact ⟨1, fun _ => genKnownTy kt tvars m', hone, hw,
        genKnownTy_mem_mono kt tvars hle hmem⟩
  · simp only [hg, ↓reduceDIte] at h ⊢
    exact genKnownTy_mem_mono kt tvars hle h

/-- A list of types that `genKnownTy kt tvars size` can each draw is a draw of
    one `sampleTyArg kt tvars size gt` for each type parameter. -/
theorem mem_support_mapM_sampleTyArg (kt : Lambda.KnownTypes) (typeArgs : List TyIdentifier)
    (size : Nat) (gt : List LMonoTy) :
    ∀ σvals : List LMonoTy, σvals.length = typeArgs.length →
      (∀ t ∈ σvals, t ∈ SPMF.support (genKnownTy (G := SPMF) kt tvars size)) →
      σvals ∈ SPMF.support
        (typeArgs.mapM (fun _ => sampleTyArg kt tvars size gt) : SPMF (List LMonoTy)) := by
  have hone : ∀ t, t ∈ SPMF.support (genKnownTy (G := SPMF) kt tvars size) →
      t ∈ SPMF.support (sampleTyArg (G := SPMF) kt tvars size gt) := by
    intro t hsimple
    unfold sampleTyArg
    dsimp only
    split
    · rw [mem_support_frequency_iff]
      exact ⟨1, fun _ => genKnownTy kt tvars size, by simp, by omega, hsimple⟩
    · exact hsimple
  induction typeArgs with
  | nil =>
    intro σvals hlen _
    cases σvals with
    | nil => simp only [List.mapM_nil, mem_support_pure_iff]
    | cons _ _ => simp only [List.length_cons, List.length_nil] at hlen; omega
  | cons a rest ih =>
    intro σvals hlen hgen
    cases σvals with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons t ts =>
      rw [mem_support_mapM_iff]
      refine List.Forall₂.cons (hone t (hgen t List.mem_cons_self)) ?_
      rw [← mem_support_mapM_iff]
      have hlen' : ts.length = rest.length := by
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        exact hlen
      exact ih ts hlen' (fun u hu => hgen u (List.mem_cons_of_mem _ hu))

/-- When the callee's type parameters are distinct, each instantiation value of
    a call is the image of one of the callee's type parameters under the zipped
    substitution. -/
theorem call_instantiation_mem (calleeTypeArgs : List TyIdentifier) (σvals : List LMonoTy)
    (hnd : calleeTypeArgs.Nodup) (hlen : σvals.length = calleeTypeArgs.length) :
    ∀ t ∈ σvals, ∃ a ∈ calleeTypeArgs,
      LMonoTy.subst (Strata.Util.HMaps.ofScopes [calleeTypeArgs.zip σvals]) (.ftvar a) = t := by
  intro t ht
  have hsnd : (calleeTypeArgs.zip σvals).map Prod.snd = σvals :=
    List.map_snd_zip (Nat.le_of_eq hlen)
  have htmem : t ∈ (calleeTypeArgs.zip σvals).map Prod.snd := by
    rw [hsnd]
    exact ht
  obtain ⟨⟨a, t'⟩, haz, hsnd'⟩ := List.mem_map.mp htmem
  have hteq : t = t' := hsnd'.symm
  subst hteq
  have hfind : Strata.Util.HMaps.find?
      (Strata.Util.HMaps.ofScopes [calleeTypeArgs.zip σvals]) a = some t :=
    Subst.find?_ofZip_of_mem_zip hnd haz
  refine ⟨a, (List.of_mem_zip haz).1, ?_⟩
  rw [LMonoTy.subst_unfold]
  dsimp only
  rw [hfind]

/-- When the callee's type parameters are distinct, each instantiation value of a call is a type
    argument that the call stores, so a bound on the stored type arguments bounds the values. -/
theorem call_instantiation_tyVarsWithin (calleeTypeArgs : List TyIdentifier)
    (σvals : List LMonoTy) (hnd : calleeTypeArgs.Nodup)
    (hlen : σvals.length = calleeTypeArgs.length) {pname : String}
    {args : List (CallArg Expression)} {md : Imperative.MetaData Expression}
    (hbound : ∀ v ∈ cmdCollect (fun _ => []) LMonoTy.freeVars
      (CmdExt.call pname (callTyArgs calleeTypeArgs (calleeTypeArgs.zip σvals)) args md),
      v ∈ tvars) :
    ∀ t ∈ σvals, tyVarsWithin tvars t = true := by
  intro t ht
  obtain ⟨a, ha, hsubst⟩ := call_instantiation_mem calleeTypeArgs σvals hnd hlen t ht
  unfold tyVarsWithin
  refine List.all_eq_true.mpr fun v hv => List.contains_iff_mem.mpr (hbound v ?_)
  simp only [cmdCollect, CmdExt.initTypes, Statement.cmdTyArgs, Statement.cmdExprs,
    List.flatMap_nil, List.nil_append, flatMap_const_nil, List.append_nil, callTyArgs,
    Option.getD_some, List.mem_flatMap, List.mem_map]
  have hvt : v ∈ (LMonoTy.subst (Strata.Util.HMaps.ofScopes [calleeTypeArgs.zip σvals])
      (.ftvar a)).freeVars := by
    rw [hsubst]
    exact hv
  exact ⟨_, ⟨a, ha, rfl⟩, hvt⟩

mutual
/-- What a command of a statement collects is among what the statement collects. -/
theorem cmdCollect_mem_stmtCollect {β : Type} (fe : Expression.Expr → List β)
    (ft : LMonoTy → List β) (s : Statement) (c : Command) (hc : c ∈ stmtCmds s) (v : β)
    (hv : v ∈ cmdCollect fe ft c) : v ∈ stmtCollect fe ft s := by
  match s with
  | .cmd c' =>
    simp only [stmtCmds, List.mem_singleton] at hc
    subst hc
    rw [stmtCollect_cmd]
    exact hv
  | .block _ bss _ =>
    simp only [stmtCmds] at hc
    rw [stmtCollect_block]
    exact cmdCollect_mem_stmtsCollect fe ft bss c hc v hv
  | .ite _ tss ess _ =>
    simp only [stmtCmds, List.mem_append] at hc
    rw [stmtCollect_ite]
    rcases hc with h | h
    · exact List.mem_append_right _ (List.mem_append_left _
        (cmdCollect_mem_stmtsCollect fe ft tss c h v hv))
    · exact List.mem_append_right _ (List.mem_append_right _
        (cmdCollect_mem_stmtsCollect fe ft ess c h v hv))
  | .loop _ _ _ body _ =>
    simp only [stmtCmds] at hc
    rw [stmtCollect_loop]
    exact List.mem_append_right _ (cmdCollect_mem_stmtsCollect fe ft body c hc v hv)
  | .exit _ _ =>
    simp only [stmtCmds, List.not_mem_nil] at hc
/-- What a command of a statement list collects is among what the list collects. -/
theorem cmdCollect_mem_stmtsCollect {β : Type} (fe : Expression.Expr → List β)
    (ft : LMonoTy → List β) (ss : List Statement) (c : Command) (hc : c ∈ stmtsCmds ss) (v : β)
    (hv : v ∈ cmdCollect fe ft c) : v ∈ stmtsCollect fe ft ss := by
  match ss with
  | [] =>
    simp only [stmtsCmds, List.not_mem_nil] at hc
  | s :: rest =>
    simp only [stmtsCmds, List.mem_append] at hc
    rw [stmtsCollect_cons]
    rcases hc with h | h
    · exact List.mem_append_left _ (cmdCollect_mem_stmtCollect fe ft s c h v hv)
    · exact List.mem_append_right _ (cmdCollect_mem_stmtsCollect fe ft rest c h v hv)
end

/-- A type variable that a command collects from declared types and type arguments alone is
    collected from the command, whatever the collector on expressions. -/
theorem cmdCollect_noExprs_sub {β : Type} (fe : Expression.Expr → List β)
    (ft : LMonoTy → List β) (c : Command) (v : β)
    (hv : v ∈ cmdCollect (fun _ => []) ft c) : v ∈ cmdCollect fe ft c := by
  simp only [cmdCollect, flatMap_const_nil, List.append_nil, List.mem_append] at hv ⊢
  rcases hv with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)

/-- For a call in the body of a well-typed procedure whose own typing holds in
    a context `Cc`, at some size, the instantiation values are a draw of
    `sampleTyArg` for each type parameter. Well-kindedness and the
    type-variable bound come from the typing. `hnobv` (no type argument applies
    `bitvec` to arguments) is assumed because Strata's typing accepts such
    types and the sampler never generates them. -/
theorem call_sampler_of_procWellTyped {P : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    {proc : Procedure} (hproc : ProcWellTyped P C ts proc) {ss : List Statement} (opq : Bool)
    (hbody : proc.body = .structured ss opq) (calleeTypeArgs : List TyIdentifier)
    (σvals : List LMonoTy) (gt : List LMonoTy) (hnd : calleeTypeArgs.Nodup)
    (hlen : σvals.length = calleeTypeArgs.length)
    -- TODO: remove once Strata's typing rejects `bitvec` applied to a type; `hnobv` then
    -- follows from `hwt`.
    (hnobv : ∀ t ∈ σvals, ∀ k, ("bitvec", k + 1) ∉ getTypeConsArities t) {pname : String}
    {args : List (CallArg Expression)} {md : Imperative.MetaData Expression}
    (hcall : CmdExt.call pname (callTyArgs calleeTypeArgs (calleeTypeArgs.zip σvals)) args md ∈
      stmtsCmds ss)
    {Cc : LContext CoreLParams} {tsc tsc' : TypeScopes}
    (hwt : CmdExtWellTyped Cc P tsc
      (CmdExt.call pname (callTyArgs calleeTypeArgs (calleeTypeArgs.zip σvals)) args md) tsc') :
    ∃ size, σvals ∈ SPMF.support
      (calleeTypeArgs.mapM (fun _ => sampleTyArg Cc.knownTypes proc.header.typeArgs size gt) :
        SPMF (List LMonoTy)) := by
  have hbound : ∀ v ∈ cmdCollect (fun _ => []) LMonoTy.freeVars
      (CmdExt.call pname (callTyArgs calleeTypeArgs (calleeTypeArgs.zip σvals)) args md),
      v ∈ proc.header.typeArgs := by
    intro v hv
    refine hproc.annotTyVarsBound v ?_
    simp only [procCollect, bodyCollect, hbody, List.mem_append]
    exact Or.inr (cmdCollect_mem_stmtsCollect annotTyVars LMonoTy.freeVars ss _ hcall v
      (cmdCollect_noExprs_sub annotTyVars LMonoTy.freeVars _ v hv))
  have hvars := call_instantiation_tyVarsWithin (tvars := proc.header.typeArgs) calleeTypeArgs
    σvals hnd hlen hbound
  have hwk : ∀ t ∈ σvals, Cc.WellKindedTy t := by
    intro t ht
    obtain ⟨a, ha, hsubst⟩ := call_instantiation_mem calleeTypeArgs σvals hnd hlen t ht
    cases hwt with
    | call _ _ _ _ _ _ _ _ _ _ _ _ _ hwkArgs _ =>
      refine hwkArgs _ rfl (.forAll [] t) (List.mem_map.mpr ⟨a, ha, ?_⟩)
      rw [hsubst]
  refine ⟨sizeOf σvals, mem_support_mapM_sampleTyArg Cc.knownTypes calleeTypeArgs (sizeOf σvals) gt
    σvals hlen fun t ht => ?_⟩
  exact genKnownTy_complete Cc.knownTypes proc.header.typeArgs (sizeOf σvals) t
    (List.sizeOf_lt_of_mem ht) (allFtvarsIn_of_tyVarsWithin (hvars t ht)) (hwk t ht)
    (hnobv t ht)

-- ── The size-free call condition ────────────────────────────────────────────

/-- The type instantiation `σvals` of the callee's type parameters is drawn by the type sampler at
    some size. -/
abbrev TyInstFree (kt : Lambda.KnownTypes) (ctx : VarCtx) (typeArgs : List TyIdentifier)
    (σvals : List LMonoTy) : Prop :=
  ∃ size, TyInstAt (octx := octx) (tvars := tvars) kt ctx size typeArgs σvals

/-- Each by-value input is reached by `genLExpr` at its type, at every large enough depth. -/
abbrev InputsReach (ctx : VarCtx) (exprs : List Expression.Expr) (tys : List LMonoTy) : Prop :=
  List.Forall₂ (fun e τ => ExprReach (octx := octx) (tvars := tvars) (pctx := pctx)
      (maxPolyArity := maxPolyArity) ctx τ e)
    exprs tys

/-- `CallLeaf` with `ExprReach` in place of reachability at one depth for the by-value inputs, and
    with the type sampler drawing at some size. Every other clause of the call recipe is
    unchanged. -/
def CallLeafE (imm : List (Identifier Unit)) (procs : ProcSigCtx) (kt : Lambda.KnownTypes)
    (ctx : VarCtx) (pname : String) (tyArgs : Option (List LTy))
    (args : List (CallArg Expression)) : Prop :=
  ∃ (s : ProcSig) (σvals : List LMonoTy) (exprs : List Expression.Expr) (mask : List Bool),
    CallRecipe imm procs ctx pname tyArgs args s σvals
      (outTargets imm ctx (StrataGenerators.Stmt.substSig (s.typeArgs.zip σvals) s.O))
      exprs mask
      (TyInstFree (octx := octx) (tvars := tvars) kt ctx s.typeArgs σvals ∧
        InputsReach (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity)
            ctx exprs
          (StrataGenerators.Stmt.substSig (s.typeArgs.zip σvals) s.I).values)

/-- A call condition without a size, at each call of a statement, threading the scope with
    `stepCtx`. -/
def CallOkFree (LF : CallLeafFreePred) (kt : Lambda.KnownTypes) (ctx : VarCtx) (s : Statement) :
    Prop :=
  CallOkWith (fun kt ctx _ => LF kt ctx) kt ctx 0 s

/-- `CallOkFree` lifted to a statement chain, threading the scope with `stepCtx`. -/
def CallOkFreeList (LF : CallLeafFreePred) (kt : Lambda.KnownTypes) (ctx : VarCtx)
    (ss : List Statement) : Prop :=
  CallOkWithList (fun kt ctx _ => LF kt ctx) kt ctx 0 ss

/-- `CallOk` without a size: `CallLeafE` at each call, threading the scope with `stepCtx`. -/
def CallOkE (imm : List (Identifier Unit)) (procs : ProcSigCtx) (kt : Lambda.KnownTypes)
    (ctx : VarCtx) (s : Statement) : Prop :=
  CallOkFree (CallLeafE (octx := octx) (tvars := tvars) (pctx := pctx)
      (maxPolyArity := maxPolyArity) imm procs) kt ctx s

/-- `CallOkE` lifted to a statement chain, threading the scope with `stepCtx`. -/
def CallOkEList (imm : List (Identifier Unit)) (procs : ProcSigCtx) (kt : Lambda.KnownTypes)
    (ctx : VarCtx) (ss : List Statement) : Prop :=
  CallOkFreeList (CallLeafE (octx := octx) (tvars := tvars) (pctx := pctx)
      (maxPolyArity := maxPolyArity) imm procs) kt ctx ss

mutual
/-- A call condition that holds with no size holds at every large enough size, when each call
    condition `LF` without a size gives its sized form `LN` at every large enough size. -/
theorem callOkWith_eventually
    (LF : CallLeafFreePred)
    (LN : CallLeafPred)
    (hleaf : ∀ kt ctx pname tyArgs args, LF kt ctx pname tyArgs args →
      Eventually fun n => LN kt ctx n pname tyArgs args) :
    ∀ (kt : Lambda.KnownTypes) (ctx : VarCtx) (m : Nat) (s : Statement),
      CallOkWith (fun kt ctx _ => LF kt ctx) kt ctx m s →
      Eventually fun n => CallOkWith LN kt ctx n s
  | kt, ctx, _, .cmd (CmdExt.call pname tyArgs args _), h => hleaf kt ctx pname tyArgs args h
  | _, _, _, .cmd (CmdExt.cmd _), _ => .of_forall fun _ => trivial
  | kt, ctx, m, .block _ body _, h =>
    (callOkWithList_eventually LF LN hleaf kt ctx (m - 1) body h).pred
  | kt, ctx, m, .ite _ t e _, ⟨ht, he⟩ =>
    (callOkWithList_eventually LF LN hleaf kt ctx (m - 1) t ht).pred.and
      (callOkWithList_eventually LF LN hleaf kt ctx (m - 1) e he).pred
  | kt, ctx, m, .loop _ _ _ body _, h =>
    (callOkWithList_eventually LF LN hleaf kt ctx (m - 1) body h).pred
  | _, _, _, .exit _ _, _ => .of_forall fun _ => trivial

/-- The chain form of `callOkWith_eventually`. -/
theorem callOkWithList_eventually
    (LF : CallLeafFreePred)
    (LN : CallLeafPred)
    (hleaf : ∀ kt ctx pname tyArgs args, LF kt ctx pname tyArgs args →
      Eventually fun n => LN kt ctx n pname tyArgs args) :
    ∀ (kt : Lambda.KnownTypes) (ctx : VarCtx) (m : Nat) (ss : List Statement),
      CallOkWithList (fun kt ctx _ => LF kt ctx) kt ctx m ss →
      Eventually fun n => CallOkWithList LN kt ctx n ss
  | _, _, _, [], _ => .of_forall fun _ => trivial
  | kt, ctx, m, s :: ss, ⟨hs, hss⟩ =>
    (callOkWith_eventually LF LN hleaf kt ctx m s hs).and
      (callOkWithList_eventually LF LN hleaf kt (stepCtx ctx s) m ss hss)
end

/-- A type instantiation drawn at some size is drawn at every larger size, so a free instantiation
    and reachable inputs are both drawn at every large enough size. -/
theorem tyInst_inputs_eventually (kt : Lambda.KnownTypes) (ctx : VarCtx)
    (typeArgs : List TyIdentifier) (σvals : List LMonoTy) (exprs : List Expression.Expr)
    (tys : List LMonoTy)
    (hσ : TyInstFree (octx := octx) (tvars := tvars) kt ctx typeArgs σvals)
    (hF : InputsReach (octx := octx) (tvars := tvars) (pctx := pctx)
        (maxPolyArity := maxPolyArity) ctx exprs tys) :
    Eventually fun n =>
      TyInstAt (octx := octx) (tvars := tvars) kt ctx n typeArgs σvals ∧
        InputsAt (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity) ctx
            n exprs tys := by
  obtain ⟨size, hsize⟩ := hσ
  exact ((Eventually.forall₂ hF).and (le_eventually size)).mono fun _ ⟨hin, hn⟩ =>
    ⟨(mem_support_mapM_iff _ _ σvals).mpr
        (((mem_support_mapM_iff _ _ σvals).mp hsize).imp fun _ _ hm =>
          sampleTyArg_mem_mono hn _ _ _ hm), hin⟩

/-- A call that meets `CallLeafE` meets `CallLeaf` at every large enough size: the sampler draws the
    instantiation at every size from the size where it first draws it, and each input is reached at
    every large enough depth. -/
theorem callLeafE_eventually (imm : List (Identifier Unit)) (procs : ProcSigCtx)
    (kt : Lambda.KnownTypes) (ctx : VarCtx) (pname : String) (tyArgs : Option (List LTy))
    (args : List (CallArg Expression))
    (h : CallLeafE (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity)
        imm procs kt ctx pname tyArgs
      args) :
    Eventually fun n =>
      CallLeaf (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity) imm
          procs kt ctx n pname tyArgs
        args := by
  obtain ⟨sg, σvals, exprs, mask, hsmem, hpname, hargs, htyArgs, hMusable, hσ, hF⟩ := h
  exact (tyInst_inputs_eventually kt ctx sg.typeArgs σvals exprs _ hσ hF).mono fun _ hn =>
    ⟨sg, σvals, exprs, mask, hsmem, hpname, hargs, htyArgs, hMusable, hn⟩

/-- The size-free call condition `CallOkE` gives the sized condition `CallOk` at every large
    enough size. -/
theorem callOkE_eventually (imm : List (Identifier Unit)) (procs : ProcSigCtx)
    (kt : Lambda.KnownTypes) (ctx : VarCtx) (s : Statement)
    (h : CallOkE (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity) imm
        procs kt ctx s) :
    Eventually fun n =>
      CallOk (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity) imm
          procs kt ctx n s :=
  callOkWith_eventually _ _
    (fun kt ctx pname tyArgs args h => callLeafE_eventually imm procs kt ctx pname tyArgs args h)
    kt ctx 0 s h

/-- The chain form of `callOkE_eventually`. -/
theorem callOkEList_eventually (imm : List (Identifier Unit)) (procs : ProcSigCtx)
    (kt : Lambda.KnownTypes) (ctx : VarCtx) (ss : List Statement)
    (h : CallOkEList (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity)
        imm procs kt ctx ss) :
    Eventually fun n =>
      CallOkList (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity) imm
          procs kt ctx n ss :=
  callOkWithList_eventually _ _
    (fun kt ctx pname tyArgs args h => callLeafE_eventually imm procs kt ctx pname tyArgs args h)
    kt ctx 0 ss h

-- ── Statement chains at a fixed size and body-length cap ────────────────────

/-- `spec_complete_at_with` for a statement chain, at a fixed size `n` and body-length cap `k`:
    each statement of a well-typed chain meets the side conditions, so the chain is in
    `genStmtChain`'s support at its own length. The call condition is `Leaf`, and `hleaf` says that
    each call that meets it is in `genStmt`'s support. -/
theorem spec_complete_chain_at_with (P : Program) (imm : List (Identifier Unit))
    (procs : ProcSigCtx) (Leaf : CallLeafPred) (k : Nat)
    (hleaf : ∀ (C : LContext CoreLParams) (ts : TypeScopes) (L : List String) (ts' : TypeScopes)
      (ctx : VarCtx) (n : Nat) (pname : String) (tyArgs : Option (List LTy))
      (callArgs : List (CallArg Expression)),
      CmdExtWellTyped C P ts (CmdExt.call pname tyArgs callArgs default) ts' →
      Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types →
      Leaf C.knownTypes ctx n pname tyArgs callArgs →
      (⟨[Statement.call pname tyArgs callArgs default], ctx⟩ : GenStmtResult) ∈
        SPMF.support (genStmt (G := SPMF) (maxPolyArity := maxPolyArity) octx tvars imm procs L C
            ctx pctx n k)) :
    ∀ (ss : List Statement) (C : LContext CoreLParams) (ts : TypeScopes) (L : List String)
      (ts' : TypeScopes), StatementsWellTyped P C ts L ss ts' →
    ∀ (ctx : VarCtx) (n : Nat), Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types →
      InGenShapeList ss → WritesOkList imm ss → AlphabetOkList tvars k n ss →
      CallOkWithList Leaf C.knownTypes ctx n ss →
      ExprOkList (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity) ctx
          n ss →
      ∃ ctx', Strata.Util.HMaps.Equiv ts' (procToTCtx ctx').types ∧ ctx' = stepCtxList ctx ss ∧
        ((ss, ctx') : List Statement × VarCtx) ∈
          SPMF.support (genStmtChain (G := SPMF) (maxPolyArity := maxPolyArity) octx tvars imm
              procs L C ctx pctx n ss.length k)
  | [], C, _, _, _, hss, ctx, n, hΓ, _, _, _, _, _ => by
    cases hss with
    | nil _ _ _ hequiv => exact ⟨ctx, hequiv.trans hΓ, rfl, genStmtChain_nil_mem procs C ctx n⟩
  | s :: ss, C, ts, L, ts', hss, ctx, n, hΓ, ⟨hnf, hnfs⟩, ⟨hwr, hwrs⟩, ⟨hok, hoks⟩,
      ⟨hcall, hcalls⟩, ⟨hexpr, hexprs⟩ => by
    cases hss with
    | cons _ ts₁ _ _ _ _ hs hss =>
      obtain ⟨ctx₁, hctx₁, rfl, hsmem⟩ :=
        spec_complete_at_with (maxStmtSeqLen := k) P imm procs Leaf hleaf C ts L s ts₁ hs
          ctx n hΓ hnf hwr hok hcall hexpr
      obtain ⟨ctx₂, hctx₂, hstep, hssmem⟩ :=
        spec_complete_chain_at_with P imm procs Leaf k hleaf ss C ts₁ L ts' hss
          (stepCtx ctx s) n hctx₁ hnfs hwrs hoks hcalls hexprs
      refine ⟨ctx₂, hctx₂, by rw [hstep]; rfl, ?_⟩
      simpa using genStmtChain_cons_mem procs C ctx n ss.length ⟨[s], stepCtx ctx s⟩ ss
        ctx₂ hsmem hssmem

/-- `spec_complete_chain_at_with` for the call condition `CallOkList`. -/
theorem spec_complete_chain_at (P : Program) (imm : List (Identifier Unit)) (procs : ProcSigCtx)
    (k : Nat) :
    ∀ (ss : List Statement) (C : LContext CoreLParams) (ts : TypeScopes) (L : List String)
      (ts' : TypeScopes), StatementsWellTyped P C ts L ss ts' →
    ∀ (ctx : VarCtx) (n : Nat), Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types →
      InGenShapeList ss → WritesOkList imm ss → AlphabetOkList tvars k n ss →
      CallOkList (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity) imm
          procs C.knownTypes ctx n ss →
      ExprOkList (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity) ctx
          n ss →
      ∃ ctx', Strata.Util.HMaps.Equiv ts' (procToTCtx ctx').types ∧ ctx' = stepCtxList ctx ss ∧
        ((ss, ctx') : List Statement × VarCtx) ∈
          SPMF.support (genStmtChain (G := SPMF) (maxPolyArity := maxPolyArity) octx tvars imm
              procs L C ctx pctx n ss.length k) :=
  fun ss C ts L ts' hss ctx n hΓ hnf hwr hok hcall hexpr =>
    spec_complete_chain_at_with P imm procs _ k
      (fun C ts L ts' ctx n pname tyArgs callArgs hwt hΓ hl =>
        callLeaf_complete (maxStmtSeqLen := k) P imm procs C ts L ts' ctx n pname tyArgs callArgs
          hwt hΓ hl)
      ss C ts L ts' hss ctx n hΓ hnf hwr hok hcall hexpr

-- ── Completeness at every large enough size and body-length cap ─────────────

/-- **Completeness of `genStmtChain`, at every large enough size and body-length cap, for a call
    condition `LF` without a size.** Each call that meets `LF` meets the sized condition `LN` at
    every large enough size (`hev`), and each call that meets `LN` at a size is in `genStmt`'s
    support at that size and at each body-length cap (`hleaf`). The statement of
    `spec_complete_chain_ev`, for any such pair. -/
theorem spec_complete_chain_ev_with (P : Program) (imm : List (Identifier Unit))
    (procs : ProcSigCtx)
    (LF : CallLeafFreePred)
    (LN : CallLeafPred)
    (hev : ∀ kt ctx pname tyArgs args, LF kt ctx pname tyArgs args →
      Eventually fun n => LN kt ctx n pname tyArgs args)
    (hleaf : ∀ (k : Nat) (C : LContext CoreLParams) (ts : TypeScopes) (L : List String)
      (ts' : TypeScopes) (ctx : VarCtx) (n : Nat) (pname : String) (tyArgs : Option (List LTy))
      (callArgs : List (CallArg Expression)),
      CmdExtWellTyped C P ts (CmdExt.call pname tyArgs callArgs default) ts' →
      Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types →
      LN C.knownTypes ctx n pname tyArgs callArgs →
      (⟨[Statement.call pname tyArgs callArgs default], ctx⟩ : GenStmtResult) ∈
        SPMF.support (genStmt (G := SPMF) (maxPolyArity := maxPolyArity) octx tvars imm procs L C
            ctx pctx n k))
    (ss : List Statement) (C : LContext CoreLParams) (ts : TypeScopes) (L : List String)
    (ts' : TypeScopes) (hss : StatementsWellTyped P C ts L ss ts')
    (ctx : VarCtx) (hΓ : Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types)
    (hshape : InGenShapeList ss) (hwr : WritesOkList imm ss) (hok : AlphabetOkEList tvars ss)
    (hcall : CallOkWithList (fun kt ctx _ => LF kt ctx) C.knownTypes ctx 0 ss)
    (hexpr : ExprOkEList (octx := octx) (tvars := tvars) (pctx := pctx)
        (maxPolyArity := maxPolyArity) ctx ss) :
    ∃ K, Eventually fun n => ∀ k, K ≤ k →
      ∃ ctx', Strata.Util.HMaps.Equiv ts' (procToTCtx ctx').types ∧ ctx' = stepCtxList ctx ss ∧
        ((ss, ctx') : List Statement × VarCtx) ∈
          SPMF.support
            (genStmtChain (G := SPMF) (maxPolyArity := maxPolyArity) octx tvars imm procs L C ctx
                pctx n ss.length k) := by
  obtain ⟨K, ha⟩ := alphabetOkEList_eventually ss hok
  exact ⟨K, (ha.and ((callOkWithList_eventually LF LN hev C.knownTypes ctx 0 ss hcall).and
    (exprOkEList_eventually ctx ss hexpr))).mono fun n ⟨hA, hC, hE⟩ k hk =>
      spec_complete_chain_at_with P imm procs LN k (hleaf k) ss C ts L ts' hss ctx n hΓ
        hshape hwr (hA k hk) hC hE⟩

/-- **Completeness of `genStmtChain`, at every large enough size and body-length cap.** A
    well-typed chain that meets the size-free side conditions is in `genStmtChain`'s support at its
    own length, at every body-length cap `k ≥ K` and every size `n` from some threshold on. This is
    the form a caller that fixes the size and the body-length cap for other reasons, such as a
    procedure, uses. -/
theorem spec_complete_chain_ev (P : Program) (imm : List (Identifier Unit)) (procs : ProcSigCtx)
    (ss : List Statement) (C : LContext CoreLParams) (ts : TypeScopes) (L : List String)
    (ts' : TypeScopes) (hss : StatementsWellTyped P C ts L ss ts')
    (ctx : VarCtx) (hΓ : Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types)
    (hshape : InGenShapeList ss) (hwr : WritesOkList imm ss) (hok : AlphabetOkEList tvars ss)
    (hcall : CallOkEList (octx := octx) (tvars := tvars) (pctx := pctx)
        (maxPolyArity := maxPolyArity) imm procs C.knownTypes ctx
      ss)
    (hexpr : ExprOkEList (octx := octx) (tvars := tvars) (pctx := pctx)
        (maxPolyArity := maxPolyArity) ctx ss) :
    ∃ K, Eventually fun n => ∀ k, K ≤ k →
      ∃ ctx', Strata.Util.HMaps.Equiv ts' (procToTCtx ctx').types ∧ ctx' = stepCtxList ctx ss ∧
        ((ss, ctx') : List Statement × VarCtx) ∈
          SPMF.support (genStmtChain (G := SPMF) (maxPolyArity := maxPolyArity) octx tvars imm
              procs L C ctx pctx n ss.length k) :=
  spec_complete_chain_ev_with P imm procs _ _
    (fun kt ctx pname tyArgs args h => callLeafE_eventually imm procs kt ctx pname tyArgs args h)
    (fun k C ts L ts' ctx n pname tyArgs callArgs hwt hΓ hl =>
      callLeaf_complete (maxStmtSeqLen := k) P imm procs C ts L ts' ctx n pname tyArgs callArgs hwt
        hΓ hl)
    ss C ts L ts' hss ctx hΓ hshape hwr hok hcall hexpr

/-- **Completeness of `genStmt`, for some size and some body-length cap.** Every well-typed
    statement in generator shape (`InGenShape`) that writes no immutable variable (`WritesOk`) and
    whose names, `init` types, call recipes and expressions meet the size-free conditions
    `AlphabetOkE`, `CallOkE` and `ExprOkE` is in the support of `genStmt … n k` for some size `n` and
    some body-length cap `k`, with an output scope equivalent to the typing's. None of the side
    conditions mentions a size or a body-length cap. -/
theorem spec_complete (P : Program) (imm : List (Identifier Unit)) (procs : ProcSigCtx)
    (C : LContext CoreLParams) (ts : TypeScopes) (labels : List String)
    (s : Statement) (ts' : TypeScopes)
    (h : StatementWellTyped P C ts labels s ts') (ctx : VarCtx)
    (hΓ : Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types)
    (hshape : InGenShape s) (hwr : WritesOk imm s) (hok : AlphabetOkE tvars s)
    (hcall : CallOkE (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity)
        imm procs C.knownTypes ctx s)
    (hexpr : ExprOkE (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity)
        ctx s) :
    ∃ k n ctx', Strata.Util.HMaps.Equiv ts' (procToTCtx ctx').types ∧
      ctx' = stepCtx ctx s ∧
      (⟨[s], ctx'⟩ : GenStmtResult) ∈
        SPMF.support (genStmt (G := SPMF) (maxPolyArity := maxPolyArity) octx tvars imm procs
            labels C ctx pctx n k) := by
  obtain ⟨K, ha⟩ := alphabetOkE_eventually s hok
  obtain ⟨N, hN⟩ := (ha.and ((callOkE_eventually imm procs C.knownTypes ctx s hcall).and
    (exprOkE_eventually ctx s hexpr)))
  obtain ⟨hA, hC, hE⟩ := hN N le_rfl
  exact ⟨K, N, spec_complete_at (maxStmtSeqLen := K) P imm procs C ts labels s ts' h ctx N hΓ
    hshape hwr (hA K le_rfl) hC hE⟩

-- ── Calls whose out arguments are any writable variable ─────────────────────

/-- Distinct candidates, one for each formal, are a draw of `pickOutTargets`. -/
theorem pickOutTargets_complete :
    ∀ (formals : List (Identifier Unit × LMonoTy)) (cands T : List (Identifier Unit × LMonoTy)),
      T.length = formals.length → (T.map (·.1)).Nodup → (∀ q ∈ T, q ∈ cands) →
      T.map some ∈ SPMF.support (pickOutTargets (G := SPMF) cands formals)
  | [], cands, T, hlen, _, _ => by
    cases T with
    | nil => simp only [pickOutTargets, List.map_nil, mem_support_pure_iff]
    | cons _ _ => simp at hlen
  | _ :: rest, cands, [], hlen, _, _ => by simp at hlen
  | _ :: rest, cands, t :: ts, hlen, hnd, hmem => by
    simp only [pickOutTargets, mem_support_bind_iff, mem_support_pure_iff]
    refine ⟨some t, ?_, ts.map some, ?_, rfl⟩
    · rw [mem_support_elements_iff]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, hmem t (by simp), rfl⟩)
    · simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      refine pickOutTargets_complete rest _ ts (by simpa using hlen) hnd.2 fun q hq => ?_
      refine List.mem_filter.mpr ⟨hmem q (List.mem_cons_of_mem _ hq), ?_⟩
      have hne : q.1 ≠ t.1 := fun h => hnd.1 ⟨q, hq, h⟩
      simp [hne]


/-- A `mapM` in `Option` succeeds when the function succeeds on each input, and the outputs then
    inherit a property that each single output has. -/
theorem option_mapM_of_forall {α β : Type} (f : α → Option β) (Φ : β → Prop) :
    ∀ l : List α, (∀ x ∈ l, ∃ y, f x = some y ∧ Φ y) →
      ∃ r, l.mapM f = some r ∧ ∀ y ∈ r, Φ y
  | [], _ => ⟨[], by simp, by simp⟩
  | a :: rest, h => by
    obtain ⟨y, hy, hΦ⟩ := h a (List.mem_cons_self)
    obtain ⟨r, hr, hΦr⟩ := option_mapM_of_forall f Φ rest fun x hx =>
      h x (List.mem_cons_of_mem _ hx)
    refine ⟨y :: r, ?_, ?_⟩
    · simp only [List.mapM_cons, hy, hr, Option.pure_def]
      rfl
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hΦ
      · exact hΦr z hz

/-- The formals of an out block, each matched against the type of a chosen variable, have a
    unifier when each single match has one. -/
theorem matchTargets_of_forall (Φ : Lambda.Subst → Prop)
    (formals : List (Identifier Unit × LMonoTy))
    (T : List (Identifier Unit × LMonoTy))
    (h : ∀ p ∈ formals.zip T, ∃ Su, unifyTypes p.1.2 p.2.2 = some Su ∧
      p.2.2.freeVars.all (fun x => (Strata.Util.HMaps.find? Su x).isNone) = true ∧ Φ Su) :
    ∃ substs, matchTargets formals (T.map some) = some substs ∧ ∀ sb ∈ substs, Φ sb := by
  unfold matchTargets
  rw [List.zip_map_right]
  refine option_mapM_of_forall _ Φ _ fun x hx => ?_
  obtain ⟨⟨q, v⟩, hqv, rfl⟩ := List.mem_map.mp hx
  obtain ⟨Su, hSu, hguard, hΦ⟩ := h (q, v) hqv
  refine ⟨Su, ?_, hΦ⟩
  simp only [Prod.map, id_eq, hSu]
  exact ite_eq_left hguard


/-- The type that an instantiation chooses for a type parameter is a draw of `matchedTyArg` when
    each unifier that binds the parameter binds it to that type and the sampler draws the type. -/
theorem matchedTyArg_complete (kt : Lambda.KnownTypes) (size : Nat) (generableTys : List LMonoTy)
    (substs : List Lambda.Subst) (f : TyIdentifier) (t : LMonoTy)
    (hbound : ∀ t', substs.findSome? (fun sb => Strata.Util.HMaps.find? sb f) = some t' → t' = t)
    (hsamp : t ∈ SPMF.support (sampleTyArg (G := SPMF) kt tvars size generableTys)) :
    t ∈ SPMF.support (matchedTyArg (G := SPMF) kt tvars size generableTys substs f) := by
  unfold matchedTyArg
  rcases hfs : substs.findSome? (fun sb => Strata.Util.HMaps.find? sb f) with _ | t'
  · exact hsamp
  · dsimp only
    have hteq : t' = t := hbound t' hfs
    subst hteq
    rw [ite_eq_left (sampleTyArg_tyVarsWithin kt size generableTys t' hsamp)]
    exact mem_support_pure_iff.mpr rfl

/-- Choosing, for each output formal, the entry of `T` of the same type gives the targets that
    `matchOutTargets` returns. -/
theorem matchOutTargets_eq (base : Nat) (Oσ T : @LMonoTySignature Unit)
    (h : Oσ.toList.map Prod.snd = T.toList.map Prod.snd) :
    matchOutTargets base Oσ (T.toList.map some) = T := by
  unfold matchOutTargets
  suffices haux : ∀ (k : Nat) (Oσ T : List (Identifier Unit × LMonoTy)),
      Oσ.map Prod.snd = T.map Prod.snd →
      List.map (fun ((q, c), i) =>
        match c with
        | some v => (v.1, q.2)
        | none => freshOut base i q.2) ((Oσ.zip (T.map some)).zipIdx k) = T from
      haux 0 Oσ.toList T.toList h
  intro k Oσ
  induction Oσ generalizing k with
  | nil =>
    intro T hT
    cases T with
    | nil => rfl
    | cons _ _ => simp at hT
  | cons q qs ih =>
    intro T hT
    cases T with
    | nil => simp at hT
    | cons t ts =>
      simp only [List.map_cons, List.cons.injEq] at hT
      simp only [List.map_cons, List.zip_cons_cons, List.zipIdx_cons, hT.1]
      refine congrArg₂ List.cons ?_ (ih (k + 1) ts hT.2)
      rfl

/-- Each formal whose chosen variable has the formal's own type passes `targetsMatched`. -/
theorem targetsMatched_of_values (Oσ T : @LMonoTySignature Unit)
    (h : Oσ.toList.map Prod.snd = T.toList.map Prod.snd) :
    targetsMatched Oσ (T.toList.map some) = true := by
  unfold targetsMatched
  suffices haux : ∀ (Oσ T : List (Identifier Unit × LMonoTy)), Oσ.map Prod.snd = T.map Prod.snd →
      (Oσ.zip (T.map some)).all (fun (q, c) =>
        match c with
        | none => true
        | some v => q.2 == v.2) = true from haux Oσ.toList T.toList h
  clear h
  intro Oσ
  induction Oσ with
  | nil => intro T _; simp
  | cons q qs ih =>
    intro T h
    cases T with
    | nil => simp at h
    | cons t ts =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.map_cons, List.zip_cons_cons, List.all_cons, h.1, beq_self_eq_true,
        Bool.true_and]
      exact ih ts h.2


/-- The fresh names of `freshTyArgs` are distinct. -/
theorem freshTyArgs_nodup (avoid : List TyIdentifier) (n : Nat) : (freshTyArgs avoid n).Nodup := by
  unfold freshTyArgs
  exact (List.take_sublist _ _).nodup
    ((freshNameSupply_nodup (avoid.length + n)).filter _)

/-- A fresh name of `freshTyArgs` is not in the names to avoid. -/
theorem freshTyArgs_not_mem (avoid : List TyIdentifier) (n : Nat) :
    ∀ x ∈ freshTyArgs avoid n, x ∉ avoid := by
  intro x hx
  unfold freshTyArgs at hx
  have hxf := List.mem_filter.mp (List.mem_of_mem_take hx)
  simpa using hxf.2

/-- A pairwise fact about two lists that are related through a map on each side. -/
theorem zip_map_eq_of_map_eq {α β γ : Type} (f : α → γ) (g : β → γ) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.map f = l₂.map g → ∀ p ∈ l₁.zip l₂, f p.1 = g p.2
  | [], _, _, _, hp => by simp at hp
  | _ :: _, [], _, _, hp => by simp at hp
  | a :: l₁, b :: l₂, h, p, hp => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact zip_map_eq_of_map_eq f g l₁ l₂ h.2 p hp


/-- A free variable of a list of types is a free variable of one of its types. -/
theorem mem_freeVars_list_iff {tys : List LMonoTy} {v : TyIdentifier} :
    v ∈ LMonoTys.freeVars tys ↔ ∃ ty ∈ tys, v ∈ ty.freeVars := by
  induction tys with
  | nil => simp [LMonoTys.freeVars]
  | cons ty rest ih =>
    simp only [LMonoTys.freeVars, List.mem_append, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨t, ht, hv⟩)
      · exact ⟨ty, Or.inl rfl, h⟩
      · exact ⟨t, Or.inr ht, hv⟩
    · rintro ⟨t, rfl | ht, hv⟩
      · exact Or.inl hv
      · exact Or.inr ⟨t, ht, hv⟩

/-- A free variable of the image of a variable of `pat` under `S` is a free variable of the image
    of `pat`. -/
theorem freeVars_subst_of_mem (S : Lambda.Subst) :
    ∀ (pat : LMonoTy) (g : TyIdentifier), g ∈ pat.freeVars →
      ∀ v ∈ (LMonoTy.subst S (.ftvar g)).freeVars, v ∈ (LMonoTy.subst S pat).freeVars
  | .ftvar x, g, hg, v, hv => by
    simp only [LMonoTy.freeVars, List.mem_singleton] at hg
    subst hg
    exact hv
  | .bitvec n, g, hg, v, hv => by simp [LMonoTy.freeVars] at hg
  | .tcons nm args, g, hg, v, hv => by
    rw [LMonoTy.subst_tcons_map]
    simp only [LMonoTy.freeVars] at hg ⊢
    obtain ⟨a, ha, hga⟩ := mem_freeVars_list_iff.mp hg
    have hva := freeVars_subst_of_mem S a g hga v hv
    exact mem_freeVars_list_iff.mpr ⟨_, List.mem_map_of_mem ha, hva⟩


open Strata.Util in
/-- **One-way matching, with the bindings of the unifier.** When `τ` is an instance of `pat`
    (`subst S pat = τ`) and the two share no type variable, `unifyTypes pat τ` succeeds with a
    substitution that maps `pat` to `τ` and binds only type variables of `pat`. The proof uses the
    most general unifier: every unifier of `pat` and `τ` is an instance of the result, and the
    unifier that `S` induces on the variables of `pat` binds nothing else. -/
theorem unifyTypes_matching_keys (pat τ : LMonoTy) (S : Lambda.Subst)
    (hdisj : ∀ v ∈ pat.freeVars, v ∉ τ.freeVars) (hmatch : LMonoTy.subst S pat = τ) :
    ∃ Su : Lambda.Subst, unifyTypes pat τ = some Su ∧ LMonoTy.subst Su pat = τ ∧
      ∀ v ∈ HMaps.keys Su, v ∈ pat.freeVars := by
  obtain ⟨si, hunify, hsubst⟩ := Constraints_unify_matching_complete pat τ S hdisj hmatch
  refine ⟨si.subst, by simp only [unifyTypes, hunify], hsubst, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv, hvpat⟩ := hcon
  let R0 : Lambda.Subst :=
    [HMap.ofList (pat.freeVars.map (fun x => (x, LMonoTy.subst S (.ftvar x))))]
  have hR0keys : ∀ x ∈ HMaps.keys R0, x ∈ pat.freeVars := by
    intro x hx
    simp only [R0, HMaps.keys, List.append_nil] at hx
    simpa using HMap.mem_keys_ofList _ x hx
  have hR0val : ∀ x ∈ pat.freeVars,
      LMonoTy.subst R0 (.ftvar x) = LMonoTy.subst S (.ftvar x) := by
    intro x hx
    rw [LMonoTy.subst_unfold]
    show (match HMaps.find? [HMap.ofList (pat.freeVars.map
        (fun x => (x, LMonoTy.subst S (.ftvar x))))] x with
      | some sty => sty | none => LMonoTy.ftvar x) = LMonoTy.subst S (.ftvar x)
    rw [HMaps.find?_single_scope,
      HMap.find?_ofList_self_map pat.freeVars (fun x => LMonoTy.subst S (LMonoTy.ftvar x)) x hx]
  have hR0pat : LMonoTy.subst R0 pat = τ := by
    rw [← hmatch]
    exact agree_on_freeVars_implies_subst_eq (fun x hx => hR0val x hx)
  have hR0τ : LMonoTy.subst R0 τ = τ :=
    LMonoTy.subst_no_relevant_keys R0 τ (fun x hx hk => hdisj x (hR0keys x hk) hx)
  have habs : Subst.absorbs R0 si.subst := by
    refine Constraints.unify_mgu [(pat, τ)] SubstInfo.empty si hunify R0 ?_ ?_
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact hR0pat.trans hR0τ.symm
    · intro a t h
      simp [SubstInfo.empty, Subst.empty, HMaps.find?] at h
  obtain ⟨w, hw⟩ := HMaps.find?_of_mem_keys _ v hv
  have habsw := habs v w hw
  have hR0v : LMonoTy.subst R0 (.ftvar v) = .ftvar v :=
    LMonoTy.subst_ftvar_of_none
      (HMaps.not_mem_keys_find?_none R0 v (fun hk => hvpat (hR0keys v hk)))
  rw [hR0v] at habsw
  have hwf := si.isWF
  simp only [SubstWF, List.all_eq_true, decide_eq_true_eq] at hwf
  cases w with
  | ftvar g =>
    cases hg : HMaps.find? R0 g with
    | none =>
      rw [LMonoTy.subst_ftvar_of_none hg] at habsw
      have hgv : g = v := LMonoTy.ftvar.inj habsw
      subst hgv
      refine hwf g hv ?_
      exact Subst.freeVars_of_find_subset _ hw (by simp [LMonoTy.freeVars])
    | some t0 =>
      rw [LMonoTy.subst_ftvar_of_some hg] at habsw
      have hgpat := hR0keys g (HMaps.find?_mem_keys _ hg)
      have ht0 : LMonoTy.subst R0 (.ftvar g) = t0 := LMonoTy.subst_ftvar_of_some hg
      have hvS : v ∈ (LMonoTy.subst S (.ftvar g)).freeVars := by
        rw [← hR0val g hgpat, ht0, habsw]
        simp [LMonoTy.freeVars]
      have hvτ : v ∈ (LMonoTy.subst si.subst pat).freeVars := by
        rw [hsubst, ← hmatch]
        exact freeVars_subst_of_mem S pat g hgpat v hvS
      have hkeys := LMonoTy.subst_keys_not_in_substituted_type si.isWF pat
      simp only [List.all_eq_true, decide_eq_true_eq] at hkeys
      exact hkeys v hv hvτ
  | bitvec n =>
    rw [LMonoTy.subst_bitvec] at habsw
    exact LMonoTy.noConfusion habsw
  | tcons nm args =>
    rw [LMonoTy.subst_tcons_map] at habsw
    exact LMonoTy.noConfusion habsw

open Strata.Util in
/-- A matching unifier binds no type variable of the target type, and each of its bindings agrees
    with the matcher `S` that exists. -/
theorem unifyTypes_matching_bindings (pat τ : LMonoTy) (S : Lambda.Subst)
    (hdisj : ∀ v ∈ pat.freeVars, v ∉ τ.freeVars) (hmatch : LMonoTy.subst S pat = τ) :
    ∃ Su : Lambda.Subst, unifyTypes pat τ = some Su ∧
      τ.freeVars.all (fun x => (HMaps.find? Su x).isNone) = true ∧
      ∀ f t, HMaps.find? Su f = some t → f ∈ pat.freeVars ∧ LMonoTy.subst S (.ftvar f) = t := by
  obtain ⟨Su, hSu, hpat, hkeys⟩ := unifyTypes_matching_keys pat τ S hdisj hmatch
  refine ⟨Su, hSu, ?_, ?_⟩
  · refine List.all_eq_true.mpr fun x hx => ?_
    have hnk : x ∉ HMaps.keys Su := fun hk => hdisj x (hkeys x hk) hx
    simp only [HMaps.not_mem_keys_find?_none Su x hnk, Option.isNone_none]
  · intro f t hf
    have hfpat := hkeys f (HMaps.find?_mem_keys Su hf)
    refine ⟨hfpat, ?_⟩
    have hagree := subst_eq_implies_agree_on_freeVars (S₁ := Su) (S₂ := S) (ty := pat)
      (hpat.trans hmatch.symm) f hfpat
    rw [← hagree]
    exact LMonoTy.subst_ftvar_of_some hf


open Strata.Util in
/-- The names of a list, renamed one-for-one, are the free variables of a renamed type whose
    variables are among the names. -/
theorem freeVars_subst_rename_subset (typeArgs fresh : List TyIdentifier)
    (hlen : fresh.length = typeArgs.length) (ty : LMonoTy)
    (hclosed : ∀ v ∈ ty.freeVars, v ∈ typeArgs) :
    ∀ x ∈ (LMonoTy.subst (HMaps.ofScopes [typeArgs.zip (fresh.map LMonoTy.ftvar)]) ty).freeVars,
      x ∈ fresh := by
  intro x hx
  rcases LMonoTy.mem_freeVars_subst _ ty x hx with hrange | ⟨hfree, hnone⟩
  · obtain ⟨w, hw, hxw⟩ := List.mem_flatMap.mp hrange
    have hwmem : w ∈ fresh.map LMonoTy.ftvar := Subst.mem_values_ofZip hw
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hwmem
    simp only [LMonoTy.freeVars, List.mem_singleton] at hxw
    exact hxw ▸ hg
  · have hsome := Subst.find?_ofZip_isSome_of_mem
      (vars := typeArgs) (vals := fresh.map LMonoTy.ftvar) (by simp [hlen]) (hclosed x hfree)
    have hnone' : HMaps.find? (Subst.ofZip typeArgs (fresh.map LMonoTy.ftvar)) x = none := hnone
    rw [hnone'] at hsome
    exact absurd hsome (by simp)

open Strata.Util in
/-- **The unifier of one formal against the type of its target.** Rename the type parameters of a
    callee to fresh names. When the instantiation `σvals` of the parameters turns `ty` into `τ`
    and `τ` has none of the fresh names, the renamed `ty` matches `τ`. The unifier binds no
    variable of `τ`, and each of its bindings is a binding of a fresh name to the instantiation. -/
theorem matchPair_unifier (typeArgs fresh : List TyIdentifier) (σvals : List LMonoTy)
    (hnd : typeArgs.Nodup) (hfnd : fresh.Nodup) (hlf : fresh.length = typeArgs.length)
    (hlσ : σvals.length = typeArgs.length) (ty τ : LMonoTy)
    (hclosed : ∀ v ∈ ty.freeVars, v ∈ typeArgs)
    (hsub : LMonoTy.subst (HMaps.ofScopes [typeArgs.zip σvals]) ty = τ)
    (hfresh : ∀ f ∈ fresh, f ∉ τ.freeVars) :
    ∃ Su : Lambda.Subst,
      unifyTypes (LMonoTy.subst (HMaps.ofScopes [typeArgs.zip (fresh.map LMonoTy.ftvar)]) ty) τ
        = some Su ∧
      τ.freeVars.all (fun x => (HMaps.find? Su x).isNone) = true ∧
      ∀ f t, HMaps.find? Su f = some t → HMaps.find? (Subst.ofZip fresh σvals) f = some t := by
  have hcomp : LMonoTy.subst (Subst.ofZip fresh σvals)
      (LMonoTy.subst (HMaps.ofScopes [typeArgs.zip (fresh.map LMonoTy.ftvar)]) ty) = τ := by
    rw [← hsub]
    refine LMonoTy.subst_subst_of_pointwise _ _ _ ty fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hclosed x hx)
    have hif : i < fresh.length := by omega
    have hiσ : i < σvals.length := by omega
    have hren : HMaps.find? (HMaps.ofScopes [typeArgs.zip (fresh.map LMonoTy.ftvar)]) typeArgs[i]
        = some (LMonoTy.ftvar fresh[i]) := by
      refine Subst.find?_ofZip_of_mem_zip (vars := typeArgs) (vals := fresh.map LMonoTy.ftvar)
        hnd ?_
      exact List.mem_iff_getElem.mpr ⟨i, by simp [hif, hi], by simp [List.getElem_zip]⟩
    have hS : HMaps.find? (Subst.ofZip fresh σvals) fresh[i] = some σvals[i] := by
      refine Subst.find?_ofZip_of_mem_zip hfnd ?_
      exact List.mem_iff_getElem.mpr ⟨i, by simp [hif, hiσ], by simp [List.getElem_zip]⟩
    have hσ : HMaps.find? (HMaps.ofScopes [typeArgs.zip σvals]) typeArgs[i] = some σvals[i] := by
      refine Subst.find?_ofZip_of_mem_zip (vars := typeArgs) (vals := σvals) hnd ?_
      exact List.mem_iff_getElem.mpr ⟨i, by simp [hi, hiσ], by simp [List.getElem_zip]⟩
    rw [LMonoTy.subst_ftvar_of_some hren, LMonoTy.subst_ftvar_of_some hS,
      LMonoTy.subst_ftvar_of_some hσ]
  have hpatfv := freeVars_subst_rename_subset typeArgs fresh hlf ty hclosed
  obtain ⟨Su, hSu, hguard, hbind⟩ := unifyTypes_matching_bindings _ τ (Subst.ofZip fresh σvals)
    (fun v hv hvτ => hfresh v (hpatfv v hv) hvτ) hcomp
  refine ⟨Su, hSu, hguard, fun f t hf => ?_⟩
  obtain ⟨hfpat, hfS⟩ := hbind f t hf
  have hfmem := hpatfv f hfpat
  have hsome := Subst.find?_ofZip_isSome_of_mem (vars := fresh) (vals := σvals)
    (by omega) hfmem
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
  rw [LMonoTy.subst_ftvar_of_some hw] at hfS
  rw [hw, hfS]


open Strata.Util in
/-- **A call with given existing out targets is generated by `genCallStmtMatch`.** Take a callee
    `sg` of the procedures, an instantiation `σvals` of its type parameters that the type sampler
    draws, and one out target of `T` for each output-only formal, each a mutable variable of the
    scope that has the formal's instantiated type. Whatever
    group `genCallTail` assembles for these targets is also a `genCallStmtMatch` result. The
    callee's output types mention only its own type parameters, and its type parameters are
    distinct. -/
theorem genCallStmtMatch_mem_of_tail (imm : List (Identifier Unit)) (procs : ProcSigCtx)
    (C : LContext CoreLParams) (ctx : VarCtx) (d : Nat) (sg : ProcSig) (hsg : sg ∈ procs)
    (σvals : List LMonoTy)
    (hσ : σvals ∈ SPMF.support
      (sg.typeArgs.mapM (fun _ =>
        sampleTyArg C.knownTypes tvars d (generableTypesFromCtx ctx.values [] octx)) :
        SPMF (List LMonoTy)))
    (hnd : sg.typeArgs.Nodup)
    (hclosed : ∀ q ∈ sg.O.toList, ∀ v ∈ q.2.freeVars, v ∈ sg.typeArgs)
    (T : @LMonoTySignature Unit)
    (hTval : T.values = (StrataGenerators.Stmt.substSig (sg.typeArgs.zip σvals) sg.O).values)
    (hTscope : ∀ q ∈ T.toList, Map.find? (VarCtx.writable imm ctx) q.1 = some q.2)
    (hTnd : T.keys.Nodup) (r : GenStmtResult)
    (hr : r ∈ SPMF.support (genCallTail (G := SPMF) (maxPolyArity := maxPolyArity) octx tvars imm
        C ctx d pctx sg
      (sg.typeArgs.zip σvals) T)) :
    r ∈ SPMF.support (genCallStmtMatch (G := SPMF) (maxPolyArity := maxPolyArity) octx tvars imm
        procs C ctx d pctx) := by
  have hmapM := (mem_support_mapM_iff _ _ σvals).mp hσ
  have hlenσ : σvals.length = sg.typeArgs.length := hmapM.length_eq
  have hfreshlen : (matchFreshArgs octx tvars ctx sg).length = sg.typeArgs.length :=
    freshTyArgs_length _ _
  have hfreshnd : (matchFreshArgs octx tvars ctx sg).Nodup := freshTyArgs_nodup _ _
  have hfreshavoid : ∀ f ∈ matchFreshArgs octx tvars ctx sg, ∀ t ∈ ctx.values, f ∉ t.freeVars := by
    intro f hf t ht hft
    refine freshTyArgs_not_mem _ _ f hf ?_
    rw [List.mem_eraseDups]
    simp only [List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl (Or.inl ⟨t, ht, hft⟩))
  have hTctx : ∀ q ∈ T.toList, List.Mem q ctx ∧ imm.contains q.1 = false := by
    intro q hq
    have hmem := Map.find?_mem _ _ _ (hTscope q hq)
    have hfil := List.mem_filter.mp hmem
    exact ⟨hfil.1, by simpa using hfil.2⟩
  have hTlen : T.toList.length = sg.O.toList.length := by
    have h1 := congrArg List.length hTval
    simp only [lm_values_length, StrataGenerators.Stmt.substSig_length] at h1
    exact h1
  have hOvals : sg.O.toList.map (fun o => LMonoTy.subst
      (HMaps.ofScopes [sg.typeArgs.zip σvals]) o.2) = T.toList.map Prod.snd := by
    have h1 := hTval.symm
    rw [ListMap.values_eq_map_snd, ListMap.values_eq_map_snd] at h1
    have e : List.map Prod.snd (List.map (fun p : Identifier Unit × LMonoTy =>
        (p.1, LMonoTy.subst (HMaps.ofScopes [sg.typeArgs.zip σvals]) p.2))
        (sg.O : List (Identifier Unit × LMonoTy))) = List.map
        (fun o : Identifier Unit × LMonoTy =>
          LMonoTy.subst (HMaps.ofScopes [sg.typeArgs.zip σvals]) o.2)
        (sg.O : List (Identifier Unit × LMonoTy)) := by
      exact List.map_map
    exact e.symm.trans h1
  have hpick : T.toList.map some ∈ SPMF.support (pickOutTargets (G := SPMF)
      (ctx.filter (fun q => !imm.contains q.1))
      sg.O) := by
    refine pickOutTargets_complete sg.O _ T.toList hTlen ?_ fun q hq => ?_
    · simpa [ListMap.keys_eq_map_fst, ListMap.toList] using hTnd
    · refine List.mem_filter.mpr ⟨(hTctx q hq).1, ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact (hTctx q hq).2
  have hpairs : ∀ p ∈ (StrataGenerators.Stmt.substSig (matchRenaming octx tvars ctx sg) sg.O).zip
      T.toList, ∃ Su, unifyTypes p.1.2 p.2.2 = some Su ∧
        p.2.2.freeVars.all (fun x => (HMaps.find? Su x).isNone) = true ∧
        ∀ f t, HMaps.find? Su f = some t →
          HMaps.find? (Subst.ofZip (matchFreshArgs octx tvars ctx sg) σvals) f = some t := by
    intro p hp
    have hzip : (StrataGenerators.Stmt.substSig (matchRenaming octx tvars ctx sg) sg.O).zip
        T.toList = (sg.O.toList.zip T.toList).map (fun x => ((x.1.1,
          LMonoTy.subst (HMaps.ofScopes [matchRenaming octx tvars ctx sg]) x.1.2), x.2)) := by
      exact List.zip_map_left ..
    rw [hzip] at hp
    obtain ⟨⟨o, t⟩, hot, rfl⟩ := List.mem_map.mp hp
    have hsub := zip_map_eq_of_map_eq _ _ _ _ hOvals (o, t) hot
    refine matchPair_unifier sg.typeArgs (matchFreshArgs octx tvars ctx sg) σvals hnd
      hfreshnd hfreshlen hlenσ o.2 t.2 (hclosed o (List.of_mem_zip hot).1) hsub ?_
    intro f hf
    refine hfreshavoid f hf t.2 ?_
    rw [Map.values_eq_map_snd]
    exact List.mem_map_of_mem (hTctx t (List.of_mem_zip hot).2).1
  obtain ⟨substs, hsubsts, hΦ⟩ := matchTargets_of_forall
    (fun Su => ∀ f t, HMaps.find? Su f = some t →
      HMaps.find? (Subst.ofZip (matchFreshArgs octx tvars ctx sg) σvals) f = some t)
    (StrataGenerators.Stmt.substSig (matchRenaming octx tvars ctx sg) sg.O) T.toList hpairs
  have hvals : (StrataGenerators.Stmt.substSig (sg.typeArgs.zip σvals) sg.O).toList.map Prod.snd
      = T.toList.map Prod.snd := by
    have h1 := hTval.symm
    rw [ListMap.values_eq_map_snd, ListMap.values_eq_map_snd] at h1
    exact h1
  cases procs with
  | nil => exact absurd hsg (by simp)
  | cons p₀ ps =>
    simp only [genCallStmtMatch, mem_support_bind_iff]
    refine ⟨sg, (mem_support_elements_iff (by simp)).mpr hsg, T.toList.map some, hpick, ?_⟩
    rw [hsubsts]
    simp only [mem_support_bind_iff]
    refine ⟨σvals, ?_, ?_⟩
    · refine (mem_support_mapM_iff _ _ σvals).mpr ?_
      obtain ⟨-, hmapMget⟩ := List.forall₂_iff_get.mp hmapM
      refine List.forall₂_iff_get.mpr ⟨by omega, fun i h1 h2 => ?_⟩
      refine matchedTyArg_complete _ _ _ substs _ _ (fun t' ht' => ?_) (hmapMget i h1 (by omega))
      obtain ⟨l₁, sb, l₂, hsubs, hsb, -⟩ := List.findSome?_eq_some_iff.mp ht'
      have hsbmem : sb ∈ substs := by rw [hsubs]; simp
      have hS : HMaps.find? (Subst.ofZip (matchFreshArgs octx tvars ctx sg) σvals)
          ((matchFreshArgs octx tvars ctx sg).get ⟨i, h2⟩) = some (σvals.get ⟨i, h1⟩) := by
        refine Subst.find?_ofZip_of_mem_zip hfreshnd ?_
        exact List.mem_iff_getElem.mpr ⟨i, by simp [h1, h2], by simp [List.getElem_zip]⟩
      have hsbS := hΦ sb hsbmem _ _ hsb
      rw [hS] at hsbS
      exact (Option.some.inj hsbS).symm
    · rw [ite_eq_left (targetsMatched_of_values _ _ hvals), matchOutTargets_eq _ _ _ hvals]
      exact hr


/-- The clauses of the call recipe of `genCallStmtMatch` that mention no size: the callee, the
    argument list `mkArgs` over the out targets `T`, the stored type arguments, a usable in-out
    block, and, for each out target, a mutable variable of the scope at the formal's instantiated
    type. The callee's type parameters are distinct, and
    the types of its output-only formals mention only those parameters. -/
def CallShapeM (imm : List (Identifier Unit)) (procs : ProcSigCtx)
    (ctx : VarCtx) (pname : String) (tyArgs : Option (List LTy)) (args : List (CallArg Expression))
    (sg : ProcSig) (σvals : List LMonoTy) (exprs : List Expression.Expr) (mask : List Bool)
    (T : @LMonoTySignature Unit) : Prop :=
  CallRecipe imm procs ctx pname tyArgs args sg σvals T exprs mask
    (T.values = (StrataGenerators.Stmt.substSig (sg.typeArgs.zip σvals) sg.O).values ∧
      (∀ q ∈ T.toList, Map.find? (VarCtx.writable imm ctx) q.1 = some q.2) ∧
      sg.typeArgs.Nodup ∧
      (∀ q ∈ sg.O.toList, ∀ v ∈ q.2.freeVars, v ∈ sg.typeArgs))

/-- The call condition of `genCallStmtMatch` at size `n`: `CallShapeM`, a type instantiation that
    the sampler draws at size `n`, and by-value inputs that `genLExpr` draws at size `n`. -/
def CallLeafM (imm : List (Identifier Unit)) (procs : ProcSigCtx)
    (kt : Lambda.KnownTypes) (ctx : VarCtx) (n : Nat) (pname : String)
    (tyArgs : Option (List LTy)) (args : List (CallArg Expression)) : Prop :=
  ∃ (sg : ProcSig) (σvals : List LMonoTy) (exprs : List Expression.Expr) (mask : List Bool)
    (T : @LMonoTySignature Unit),
    CallShapeM imm procs ctx pname tyArgs args sg σvals exprs mask T ∧
    TyInstAt (octx := octx) (tvars := tvars) kt ctx n sg.typeArgs σvals ∧
    InputsAt (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity) ctx n
        exprs
      (StrataGenerators.Stmt.substSig (sg.typeArgs.zip σvals) sg.I).values

/-- `CallLeafM` without a size: the sampler draws the instantiation at some size, and each input is
    reached by `genLExpr` at every large enough depth. -/
def CallLeafMFree (imm : List (Identifier Unit)) (procs : ProcSigCtx)
    (kt : Lambda.KnownTypes) (ctx : VarCtx) (pname : String) (tyArgs : Option (List LTy))
    (args : List (CallArg Expression)) : Prop :=
  ∃ (sg : ProcSig) (σvals : List LMonoTy) (exprs : List Expression.Expr) (mask : List Bool)
    (T : @LMonoTySignature Unit),
    CallShapeM imm procs ctx pname tyArgs args sg σvals exprs mask T ∧
    TyInstFree (octx := octx) (tvars := tvars) kt ctx sg.typeArgs σvals ∧
    InputsReach (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity) ctx
        exprs
      (StrataGenerators.Stmt.substSig (sg.typeArgs.zip σvals) sg.I).values

/-- The size-free call condition that a well-typed call meets when `genCallStmtMatch` generates
    it: `CallLeafMFree` at each call, threading the scope with `stepCtx`. The call rule fixes only
    the existence, type and writability of an out argument, not its name, so each out argument is
    any mutable variable of the scope at the instantiated
    declared type. -/
def CallOkM (imm : List (Identifier Unit)) (procs : ProcSigCtx)
    (kt : Lambda.KnownTypes) (ctx : VarCtx) (s : Statement) : Prop :=
  CallOkFree (CallLeafMFree (octx := octx) (tvars := tvars) (pctx := pctx)
      (maxPolyArity := maxPolyArity) imm procs) kt ctx s

/-- `CallOkM` lifted to a statement chain, threading the scope with `stepCtx`. -/
def CallOkMList (imm : List (Identifier Unit)) (procs : ProcSigCtx)
    (kt : Lambda.KnownTypes) (ctx : VarCtx) (ss : List Statement) : Prop :=
  CallOkFreeList (CallLeafMFree (octx := octx) (tvars := tvars) (pctx := pctx)
      (maxPolyArity := maxPolyArity) imm procs)
    kt ctx ss

/-- A call that meets `CallLeafMFree` meets `CallLeafM` at every large enough size. -/
theorem callLeafM_eventually (imm : List (Identifier Unit))
    (procs : ProcSigCtx) (kt : Lambda.KnownTypes) (ctx : VarCtx) (pname : String)
    (tyArgs : Option (List LTy)) (args : List (CallArg Expression))
    (h : CallLeafMFree (octx := octx) (tvars := tvars) (pctx := pctx)
        (maxPolyArity := maxPolyArity) imm procs kt ctx pname
      tyArgs args) :
    Eventually fun n =>
      CallLeafM (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity) imm
          procs kt ctx n pname tyArgs
        args := by
  obtain ⟨sg, σvals, exprs, mask, T, hshape, hσ, hF⟩ := h
  exact (tyInst_inputs_eventually kt ctx sg.typeArgs σvals exprs _ hσ hF).mono fun _ hn =>
    ⟨sg, σvals, exprs, mask, T, hshape, hn⟩

/-- A `genCallStmtMatch` result is reachable by `genStmt` at the same size. -/
theorem genCallStmtMatch_mem {maxStmtSeqLen : Nat} (imm : List (Identifier Unit))
    (procs : ProcSigCtx) (C : LContext CoreLParams) (ctx : VarCtx) (n : Nat) (L : List String)
    (r : GenStmtResult)
    (hr : r ∈ SPMF.support
      (genCallStmtMatch (G := SPMF) (maxPolyArity := maxPolyArity) octx tvars imm procs C ctx n
          pctx)) :
    r ∈ SPMF.support (genStmt (G := SPMF) (maxPolyArity := maxPolyArity) octx tvars imm procs L C
        ctx pctx n maxStmtSeqLen) := by
  cases procs with
  | nil => simp only [genCallStmtMatch, SPMF.mem_support_bot_iff] at hr
  | cons hd tl =>
    cases n with
    | zero =>
      rw [genStmt, mem_support_frequency_iff]
      exact ⟨_, _, .tail _ (.tail _ (.tail _ (.head _))), by simp, hr⟩
    | succ size =>
      rw [genStmt, mem_support_frequency_iff]
      exact ⟨_, _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.head _))))))), by simp, hr⟩

/-- **Completeness of a call at the recipe of `genCallStmtMatch`.** A well-typed call that meets
    `CallLeafM` is in the support of `genStmt` at the size of its recipe, with the output scope
    unchanged. Its out targets are existing variables, so the emitted group declares none of
    them. -/
theorem callLeafM_complete {maxStmtSeqLen : Nat} (P : Program) (imm : List (Identifier Unit))
    (procs : ProcSigCtx) (C : LContext CoreLParams) (ts : TypeScopes)
    (L : List String) (ts' : TypeScopes) (ctx : VarCtx) (n : Nat) (pname : String)
    (tyArgs : Option (List LTy)) (callArgs : List (CallArg Expression))
    (hwt : CmdExtWellTyped C P ts (CmdExt.call pname tyArgs callArgs default) ts')
    (hΓ : Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types)
    (hleaf : CallLeafM (octx := octx) (tvars := tvars) (pctx := pctx)
        (maxPolyArity := maxPolyArity) imm procs C.knownTypes
      ctx n pname tyArgs callArgs) :
    (⟨[Statement.call pname tyArgs callArgs default], ctx⟩ : GenStmtResult) ∈
      SPMF.support (genStmt (G := SPMF) (maxPolyArity := maxPolyArity) octx tvars imm procs L C
          ctx pctx n maxStmtSeqLen) := by
  obtain ⟨sg, σvals, exprs, mask, T, ⟨hsmem, hpname, hargs, htyArgs, hMusable, hTval, hTscope,
    hnd, hclosed⟩, hσ, hForall⟩ := hleaf
  obtain ⟨hNodup, hEmpty, hgen⟩ := call_recipe_guards (σ := sg.typeArgs.zip σvals) hwt hΓ
    hargs
  have hmem := genCallTail_mem (octx := octx) (tvars := tvars) (pctx := pctx)
      (maxPolyArity := maxPolyArity)
    (immutableVars := imm) (C := C) (ctx := ctx) (d := n) (s := sg)
    (σ := sg.typeArgs.zip σvals) (T := T) hMusable hNodup exprs mask hForall hgen
  have hTnd : T.keys.Nodup := by
    have h := hNodup
    rw [lm_keys_append] at h
    exact (List.nodup_append.mp h).2.1
  have hmatch := genCallStmtMatch_mem_of_tail imm procs C ctx n sg hsmem σvals hσ hnd hclosed T
    hTval hTscope hTnd _ hmem
  exact mem_of_bare_call hpname hargs htyArgs hEmpty
    (genCallStmtMatch_mem (maxStmtSeqLen := maxStmtSeqLen) imm procs C ctx n L _ hmatch)

/-- **Completeness of `genStmtChain`, at every large enough size and body-length cap, for calls
    with free out targets.** The statement of `spec_complete_chain_ev` with the call condition
    `CallOkM`, which names no particular out target, in place of `CallOkE`. -/
theorem spec_complete_chain_ev_match (P : Program) (imm : List (Identifier Unit))
    (procs : ProcSigCtx)
    (ss : List Statement) (C : LContext CoreLParams) (ts : TypeScopes) (L : List String)
    (ts' : TypeScopes) (hss : StatementsWellTyped P C ts L ss ts')
    (ctx : VarCtx) (hΓ : Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types)
    (hshape : InGenShapeList ss) (hwr : WritesOkList imm ss) (hok : AlphabetOkEList tvars ss)
    (hcall : CallOkMList (octx := octx) (tvars := tvars) (pctx := pctx)
        (maxPolyArity := maxPolyArity) imm procs
      C.knownTypes ctx ss)
    (hexpr : ExprOkEList (octx := octx) (tvars := tvars) (pctx := pctx)
        (maxPolyArity := maxPolyArity) ctx ss) :
    ∃ K, Eventually fun n => ∀ k, K ≤ k →
      ∃ ctx', Strata.Util.HMaps.Equiv ts' (procToTCtx ctx').types ∧ ctx' = stepCtxList ctx ss ∧
        ((ss, ctx') : List Statement × VarCtx) ∈
          SPMF.support (genStmtChain (G := SPMF) (maxPolyArity := maxPolyArity) octx tvars imm
              procs L C ctx pctx n ss.length k) :=
  spec_complete_chain_ev_with P imm procs
    (fun kt ctx pname tyArgs args =>
      CallLeafMFree (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity)
          imm
        procs kt ctx pname tyArgs args)
    (CallLeafM (octx := octx) (tvars := tvars) (pctx := pctx) (maxPolyArity := maxPolyArity) imm
        procs)
    (fun kt ctx pname tyArgs args h => callLeafM_eventually imm procs kt ctx pname tyArgs args h)
    (fun k C ts L ts' ctx n pname tyArgs callArgs hwt hΓ hl =>
      callLeafM_complete (maxStmtSeqLen := k) P imm procs C ts L ts' ctx n pname tyArgs callArgs
        hwt hΓ hl)
    ss C ts L ts' hss ctx hΓ hshape hwr hok hcall hexpr

end StrataGenerators.Stmt.SpecComplete
