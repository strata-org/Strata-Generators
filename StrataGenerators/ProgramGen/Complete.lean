import StrataGenerators.ProgramGen
import StrataGenerators.ProgramGen.RecFuncBlockSupport
import Basalt.Walk.Complete

/-!
# Completeness of the whole-program generator (fold inversion)

A monolithic "every `ProgramWellTyped` program is reachable" theorem is false for a *bounded
sampler* without per-declaration reachability side conditions.

One claim is cleanly provable, and it is the useful contribution about completeness: the **fold composes**. If
each step for one declaration is reachable from its input state, then `genDeclsFold` reaches the whole
declaration list, and
hence the assembled `Program` by `genProgram`. Composed with the sub-generators'
own completeness lemmas (`genFunction_complete`, `genArgTy_complete_of_MutualADTWF`,
`genLExpr_complete`), this reduces program reachability to per-declaration
reachability with no new program-level obligation.

This file proves that composition, plus a *declaration-extension lemma* for each kind of
declaration: a lemma that one step of `genDeclStep` can extend the generator state with a given
declaration, giving a given next state. A caller composes these lemmas through the fold.

## Status: all 8 declaration kinds

This file has declaration-extension lemmas for **axioms, abstract types, aliases, `distinct`,
datatype blocks, functions, procedures and recursive function blocks** (the `genDecl*_complete`
theorems below). `StrataGenerators.ProgramGen.CompleteEventually` composes the steps into a
whole-program theorem for some `Bounds`.

The lemmas for four of the eight kinds have a useful property: their generators never call
`genLExpr`, so they do not depend on the completeness of the expression generator
at all. The `distinct` step does contain expressions, but `genDistinct` builds each of them
directly, as an annotated `.fvar` node, and a datatype block holds types only. The lemmas for an
axiom, a function and a recursive function block take a hypothesis that the axiom body, the
function, or each member's parts, are reachable, and the caller discharges it from the completeness
of the expression generator (for a function, `genFunction_complete`). The procedure step takes a
hypothesis that `genProcedure` reaches the procedure, which `genProcedure_complete` gives.

`genNonRecursiveArgTy_complete` is a completeness lemma for `genNonRecursiveArgTy`, with an
existential size. It follows from `genArgTy_complete_of_wf` at the empty block, and it is what an
alias body and the monotype of `distinct` need.

The alias and datatype steps each have two lemmas. `genDeclAlias_complete_of_body` is
`genDeclAlias_complete` with the type parameters fixed to the body's free variables, as
`mkAliasDecl` computes them. `genDeclDatatype_complete` takes the reachability of the block by the
datatype generator at the sizes in the bounds. `genDeclDatatype_complete_of_MutualADTWF` discharges
that hypothesis through `genMutuallyRecursiveDatatypes_complete_of_MutualADTWF`, from `MutualADTWF`
together with conditions on the names, the lengths against the bounds, `VocabOk` and
`BitvecWidthOnly`, and the size in its conclusion is then existential.

The two `example`s at the end of this file compose a declaration-extension lemma through the
dispatch, the fold and the assembly of a program, for an abstract-type step and for
a datatype step. The result is a reachable whole program, so the interface of these
lemmas holds up in use.
-/

open Lambda RandomChoice Core Imperative
open DatatypeGen
open StrataGenerators.Stmt (isLocalTypeName)

namespace ProgramGen

/-! ## Fold inversion -/

/-- **Fold step composition.** Prepending a reachable step to a reachable fold
    tail gives a reachable `n+1`-step fold. -/
theorem genDeclsFold_cons_complete {s s₁ s₂ : GenState} {b : Bounds} {n : Nat}
    {ds₁ rest : List Decl}
    (hstep : (ds₁, s₁) ∈ SPMF.support (genDeclStep (G := SPMF) s b))
    (hrest : (rest, s₂) ∈ SPMF.support (genDeclsFold (G := SPMF) s₁ b n)) :
    (ds₁ ++ rest, s₂) ∈ SPMF.support (genDeclsFold (G := SPMF) s b (n + 1)) := by
  simp only [genDeclsFold, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq]
  exact ⟨(ds₁, s₁), hstep, (rest, s₂), hrest, rfl, rfl⟩

/-- **Reachability of a step kind implies reachability through the dispatch.** If
    `(ds, s')` is reachable by *any* of the eight declaration generators, it is
    reachable by `genDeclStep`.

    The statement names **no weight of the dispatch**. A weight does not affect reachability, because
    `mem_support_frequency_iff` needs only a positive weight for the chosen entry, and each weight of
    `genDeclStep` is positive. A statement that named a weight would therefore break after each change to the
    distribution. The proof discharges the condition about a positive weight inside the
    proof instead, one `exact` per branch. -/
theorem genDeclStep_complete_of_mem {s s' : GenState} {b : Bounds} {ds : List Decl}
    (hmem :
      (ds, s') ∈ SPMF.support (genDeclAbstract (G := SPMF) s b) ∨
      (ds, s') ∈ SPMF.support (genDeclAlias (G := SPMF) s b) ∨
      (ds, s') ∈ SPMF.support (genDeclAxiom (G := SPMF) s b) ∨
      (ds, s') ∈ SPMF.support (genDeclDistinct (G := SPMF) s b) ∨
      (ds, s') ∈ SPMF.support (genDeclDatatype (G := SPMF) s b) ∨
      (ds, s') ∈ SPMF.support (genDeclFunction (G := SPMF) s b) ∨
      (ds, s') ∈ SPMF.support (genDeclProcedure (G := SPMF) s b) ∨
      (ds, s') ∈ SPMF.support (genDeclRecFuncBlock (G := SPMF) s b)) :
    (ds, s') ∈ SPMF.support (genDeclStep (G := SPMF) s b) := by
  simp only [genDeclStep, mem_support_frequency_iff]
  -- One branch per kind, each naming its generator and that generator's weight.
  -- The weights appear *only here*, never in the statement, so re-tuning the
  -- dispatch touches at most these eight witnesses and no downstream user.
  --
  -- The sixth and seventh are `wFunc`/`wProc`, which `genDeclStep` picks by phase
  -- (`(3, 4)` once a function is callable, `(6, 1)` before), so their witness is
  -- the projection of that `if` rather than a literal. `split` takes the
  -- positivity goal to one per phase, which is the whole content of "reachability
  -- does not depend on the weights": both phases keep every entry positive.
  rcases hmem with h | h | h | h | h | h | h | h
  · exact ⟨1, fun () => genDeclAbstract s b, by simp, by omega, h⟩
  · exact ⟨1, fun () => genDeclAlias s b, by simp, by omega, h⟩
  · exact ⟨1, fun () => genDeclAxiom s b, by simp, by omega, h⟩
  · exact ⟨1, fun () => genDeclDistinct s b, by simp, by omega, h⟩
  · exact ⟨3, fun () => genDeclDatatype s b, by simp, by omega, h⟩
  · exact ⟨(if hasCallableFunc s then (3, 4) else (6, 1)).fst,
           fun () => genDeclFunction s b, by simp, by split <;> decide, h⟩
  · exact ⟨(if hasCallableFunc s then (3, 4) else (6, 1)).snd,
           fun () => genDeclProcedure s b, by simp, by split <;> decide, h⟩
  · exact ⟨1, fun () => genDeclRecFuncBlock s b, by simp, by omega, h⟩

/-! ## Declaration names -/

/-- Every name `genFreshName` reaches that uses no reserved prefix is a name `genDeclName`
    reaches. -/
theorem genDeclName_complete {reserved : List String} {nm : String}
    (hnm : nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) reserved))
    (hallowed : isAllowedName nm = true) :
    nm ∈ SPMF.support (genDeclName (G := SPMF) reserved) := by
  simp only [genDeclName, mem_support_bind_iff, mem_support_pure_iff]
  exact ⟨nm, hnm, by rw [ite_eq_left hallowed]⟩

/-- Every name `genFreshName` reaches that uses no reserved prefix and is not a local type name
    is a name `genDeclTypeName` reaches. -/
theorem genDeclTypeName_complete {reserved : List String} {nm : String}
    (hnm : nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) reserved))
    (hallowed : isAllowedName nm = true) (hnotLocal : isLocalTypeName nm = false) :
    nm ∈ SPMF.support (genDeclTypeName (G := SPMF) reserved) := by
  simp only [genDeclTypeName, mem_support_bind_iff, mem_support_pure_iff]
  exact ⟨nm, genDeclName_complete hnm hallowed, by
    simp only [hnotLocal, Bool.false_eq_true, ite_false]⟩

/-- The name lists that `genDeclNames reserved` reaches in order: each name is one that
    `genFreshName` reaches against `reserved` and the names before it, with no reserved prefix. -/
def DeclNamesReach : List String → List String → Prop
  | _, [] => True
  | reserved, nm :: rest =>
    nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) reserved) ∧
      isAllowedName nm = true ∧ DeclNamesReach (nm :: reserved) rest

/-- `genDeclNames` reaches every name list that `DeclNamesReach` describes, at its length. -/
theorem genDeclNames_complete : ∀ {reserved names : List String},
    DeclNamesReach reserved names →
      names ∈ SPMF.support (genDeclNames (G := SPMF) reserved names.length)
  | _, [], _ => by
    simp only [List.length_nil, genDeclNames, mem_support_pure_iff]
  | _, nm :: _, ⟨hnm, hallowed, hrest⟩ => by
    simp only [List.length_cons, genDeclNames, mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨nm, genDeclName_complete hnm hallowed, _, genDeclNames_complete hrest, rfl⟩

/-! ## Extending the state with an axiom -/

/-- The axiom step reaches every axiom whose name `genFreshName` reaches with no reserved prefix
    and whose body `genLExpr` reaches at `bool` over the operators with ground types. -/
theorem genDeclAxiom_complete {s : GenState} {b : Bounds} {nm : String} {e : PExpr}
    (hnm : nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) s.reserved))
    (hnmAllowed : isAllowedName nm = true)
    (he : e ∈ SPMF.support
      (genLExpr (G := SPMF) [] (opsOver [] s.octx) s.pctx [] [] b.exprDepth .bool)) :
    (([mkAxiomDecl nm e]),
        { s with reserved := nm :: s.reserved }) ∈
      SPMF.support (genDeclAxiom (G := SPMF) s b) := by
  simp only [genDeclAxiom, genAxiom, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq]
  exact ⟨(mkAxiomDecl nm e, nm), ⟨nm, genDeclName_complete hnm hnmAllowed, e, he, rfl⟩, rfl, rfl⟩

/-! ## Extending the state with a function -/

/-- The function step reaches every non-recursive function with no measure that `genFunction`
    reaches, under a fresh, allowed name, when the context registers it. `genFunction_complete`
    gives the membership in `genFunction`'s support. -/
theorem genDeclFunction_complete {s : GenState} {b : Bounds} {nm : String} {func : Function}
    {s' : GenState}
    (hfunc : func ∈ SPMF.support (genFunction (G := SPMF) [] s.octx b.funcDepth s.derivedPctx
      (fun x => (StrataGenerators.Stmt.functionNames s.C).contains x) s.dtCons))
    (hname : func.name = ⟨nm, ()⟩) (hnonrec : func.isRecursive = false)
    (hmeasure : func.measure = none)
    (hnm : nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) s.reserved))
    (hnmAllowed : isAllowedName nm = true)
    (hreg : s.registerFuncs [func] = some s') :
    ([.func func .empty], { s' with reserved := nm :: s.reserved }) ∈
      SPMF.support (genDeclFunction (G := SPMF) s b) := by
  have hfix : { func with name := ⟨nm, ()⟩, isRecursive := false, measure := none } = func := by
    rw [← hname, ← hnonrec, ← hmeasure]
  simp only [genDeclFunction, mem_support_bind_iff]
  refine ⟨func, hfunc, nm, genDeclName_complete hnm hnmAllowed, ?_⟩
  rw [hfix, hreg]
  exact mem_support_pure_iff.mpr rfl

/-! ## Extending the state with a procedure -/

/-- The state after the procedure step declares `proc` under the name `nm`: the name is reserved, and
    the call signature is recorded, as `genDeclProcedure` computes it. -/
def procStepState (s : GenState) (proc : Procedure) (nm : String) : GenState :=
  let M := commonPrefix proc.header.inputs proc.header.outputs
  { s with reserved := nm :: s.reserved,
           procs := { pname := nm, typeArgs := proc.header.typeArgs, M := M,
                      I := proc.header.inputs.drop M.length,
                      O := proc.header.outputs.drop M.length } :: s.procs }

/-- The procedure step reaches every procedure that `genProcedure` reaches at the bounds of `b`,
    under a fresh, allowed name. `genProcedure_complete` gives the membership in `genProcedure`'s
    support. -/
theorem genDeclProcedure_complete {s : GenState} {b : Bounds} {proc : Procedure} {nm : String}
    (hproc : proc ∈ SPMF.support (StrataGenerators.Procedure.genProcedure (G := SPMF) s.octx s.procs
      s.C s.Γ b.procSize b.procLen s.derivedPctx (maxStmtSeqLen := b.maxStmtSeqLen)))
    (hname : proc.header.name = ⟨nm, ()⟩)
    (hnm : nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) s.reserved))
    (hnmAllowed : isAllowedName nm = true) :
    ([.proc proc .empty], procStepState s proc nm) ∈
      SPMF.support (genDeclProcedure (G := SPMF) s b) := by
  have hrename : { proc with header := { proc.header with name := ⟨nm, ()⟩ } } = proc := by
    rw [← hname]
  simp only [genDeclProcedure, mem_support_bind_iff, mem_support_pure_iff]
  exact ⟨proc, hproc, nm, genDeclName_complete hnm hnmAllowed, Prod.ext (by rw [hrename]) rfl⟩

/-! ## Extending the state with a recursive function block -/

/-- Dropping `inline` attributes leaves a function with none unchanged. -/
theorem dropInline_of_noInline {f : Function} (h : ∀ a ∈ f.attr, a ≠ .inline) :
    dropInline f = f := by
  have hattr : f.attr.filter (fun a => decide (a ≠ .inline)) = f.attr := by
    apply Array.toList_inj.mp
    rw [Array.toList_filter]
    refine List.filter_eq_self.mpr ?_
    intro a ha
    exact decide_eq_true (h a (Array.mem_toList_iff.mp ha))
  unfold dropInline
  rw [hattr]

/-- The recursive-function-block step reaches a block of non-inline members whose names
    `genDeclNames` reaches, whose stubs `genFuncSig` reaches with formals named after no function
    of the context and no member, whose stubs and members the context accepts, and whose parts
    `genFuncParts` reaches against the stubs' context and schemes. -/
theorem genDeclRecFuncBlock_complete {s : GenState} {b : Bounds} {names : List String}
    {funcs : List Function} {sStub s₁ : GenState}
    (hlen : 1 ≤ names.length) (hlenMax : names.length ≤ max 1 b.maxRecFuncs)
    (hnames : DeclNamesReach s.reserved names)
    (hfnames : funcs.map (fun f => f.name.name) = names)
    (hsigs : ∀ f ∈ funcs, funcStub f ∈ SPMF.support (genFuncSig (G := SPMF)
      f.name.name b.funcDepth
      (fun x => (StrataGenerators.Stmt.functionNames s.C).contains x || names.contains x)
      s.dtCons))
    (hstub : s.registerFuncs (funcs.map funcStub) = some sStub)
    (hparts : ∀ f ∈ funcs, f ∈ SPMF.support (genFuncParts (G := SPMF) (pure true) []
      sStub.octx b.funcDepth ((funcs.map funcStub).filterMap funcPolyOpEntry ++ s.derivedPctx)
      s.dtCons (funcStub f)))
    (hnoInline : ∀ f ∈ funcs, ∀ a ∈ f.attr, a ≠ .inline)
    (hreg : s.registerFuncs funcs = some s₁) :
    ([.recFuncBlock funcs .empty], { s₁ with reserved := names ++ s.reserved }) ∈
      SPMF.support (genDeclRecFuncBlock (G := SPMF) s b) := by
  have hdrop : funcs.map dropInline = funcs := by
    rw [List.map_congr_left (fun f hf => dropInline_of_noInline (hnoInline f hf)), List.map_id']
  have hsigs₂ : List.Forall₂ (fun st nm => st ∈ SPMF.support
      (genFuncSig (G := SPMF) nm b.funcDepth
        (fun x => (StrataGenerators.Stmt.functionNames s.C).contains x || names.contains x)
        s.dtCons)) (funcs.map funcStub) names := by
    subst hfnames
    exact List.forall₂_map_left_iff.mpr
      (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr hsigs))
  have hparts₂ : List.Forall₂ (fun f st => f ∈ SPMF.support
      (genFuncParts (G := SPMF) (pure true) [] sStub.octx b.funcDepth
        ((funcs.map funcStub).filterMap funcPolyOpEntry ++ s.derivedPctx) s.dtCons st))
      funcs (funcs.map funcStub) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr hparts)
  simp only [genDeclRecFuncBlock, mem_support_bind_iff]
  refine ⟨names.length, mem_support_chooseNat_iff.mpr ⟨hlen, hlenMax⟩, names,
    genDeclNames_complete hnames, funcs.map funcStub, (mem_support_mapM_iff _ _ _).mpr hsigs₂, ?_⟩
  rw [hstub]
  simp only [mem_support_bind_iff]
  refine ⟨funcs, (mem_support_mapM_iff _ _ _).mpr hparts₂, ?_⟩
  rw [hdrop, hreg, mem_support_pure_iff]

/-! ## Reachability of `genNonRecursiveArgTy`

An alias body and the monotype of `distinct` both come from
`genNonRecursiveArgTy`, which is `genArgTy` at the *empty* block
(`blockRefs := []`, `recCallsAllowed := false`). The datatype development has the
difficult lemma `genArgTy_complete_of_wf`. Therefore this section must show only
that the block-shaped hypotheses of that lemma degenerate at the empty block.

They degenerate as follows:

* `ConstrArgWF [] ty` holds for **each** type. Each of the two halves needs an
  induction, because the arrow cases recurse. Neither half needs a side condition.
  See `constrArgWF_nil`.
* `BlockAbsent [] ty` is vacuous, because there is nothing to be absent.
* Three of the four fields of `NamesOk` are vacuous. Only
  `∀ kc ∈ tyCons, kc.1 ≠ "arrow"` remains.

Thus the hypotheses that remain are the free variables of the type are in the
supplied parameters, the type obeys the arities of `C` (`ArgsWellKinded`), and each
`bitvec` in it is a width (`BitvecWidthOnly`).

The arity hypotheses are at the same position as in the datatype development, and
they need no more plumbing. `VocabOk` ties the pool the generator draws from to the
arity register of `C`, so upstream's `argsWellKinded` carries the arity discipline.
`BitvecWidthOnly` is the one residual condition. -/

/-- `NotNested` is unconditional at the empty block: there are no block datatypes
    to nest. The arrow case recurses, hence the induction. -/
theorem notNested_nil (ty : LMonoTy) : NotNested [] ty := by
  induction ty using LMonoTy.induct with
  | ftvar v => exact .ftvar v
  | bitvec n => exact .bitvec n
  | tcons k args ih =>
    by_cases hba : IsBinaryArrow (.tcons k args)
    · obtain ⟨t1, t2, heq⟩ := hba
      have hmem : t1 ∈ args ∧ t2 ∈ args := by
        simp only [LMonoTy.arrow, LMonoTy.tcons.injEq] at heq
        obtain ⟨-, rfl⟩ := heq; simp
      rw [heq]
      exact .arrow t1 t2 (ih t1 hmem.1) (ih t2 hmem.2)
    · exact .headOther k args hba (by simp) (by simp) (fun a ha => ih a ha)

/-- `StrictPosUnif` is unconditional at the empty block: the uniformity obligation
    is quantified over block datatypes, of which there are none. -/
theorem strictPosUnif_nil (ty : LMonoTy) : StrictPosUnif [] ty := by
  induction ty using LMonoTy.induct with
  | ftvar v => exact .base _ (by rintro ⟨a, b, h⟩; simp [LMonoTy.arrow] at h) (by simp)
  | bitvec n => exact .base _ (by rintro ⟨a, b, h⟩; simp [LMonoTy.arrow] at h) (by simp)
  | tcons k args ih =>
    by_cases hba : IsBinaryArrow (.tcons k args)
    · obtain ⟨t1, t2, heq⟩ := hba
      have ht2 : t2 ∈ args := by
        simp only [LMonoTy.arrow, LMonoTy.tcons.injEq] at heq
        obtain ⟨-, rfl⟩ := heq; simp
      rw [heq]; exact .arrow t1 t2 (by simp) (ih t2 ht2)
    · exact .base _ hba (by simp)

/-- Every type is a well-formed constructor argument for the empty block. -/
theorem constrArgWF_nil (ty : LMonoTy) : ConstrArgWF [] ty :=
  ⟨notNested_nil ty, strictPosUnif_nil ty⟩

/-- **Reachability of `genNonRecursiveArgTy`.** A type is reachable at some size if
    its free variables are in `tyParams` and it obeys the arities of `C`. This is
    `genArgTy_complete_of_wf` with the empty-block hypotheses discharged. Only the
    arity hypotheses (`VocabOk` on the pool, `ArgsWellKinded` and `BitvecWidthOnly`
    on the type) and the free-variable condition remain.

    The statement has the `∃ size` form, as the completeness statements of the
    datatype generator do. The generator is a bounded sampler, so no *fixed* size
    can reach each type. -/
theorem genNonRecursiveArgTy_complete {baseTypes : BaseTys} {tyCons : TyCons}
    {C : LContext CoreLParams}
    (htyCons : ∀ kc ∈ tyCons, kc.1 ≠ "arrow")
    (hvocab : VocabOk C baseTypes tyCons)
    (tyParams : List TyIdentifier) (ty : LMonoTy)
    (hfv : ∀ v ∈ LMonoTy.freeVars ty, v ∈ tyParams)
    (hwk : ArgsWellKinded C [] ty)
    (hbv : BitvecWidthOnly ty) :
    ∃ size, ty ∈ SPMF.support
      (genNonRecursiveArgTy (G := SPMF) baseTypes tyCons tyParams size) := by
  unfold genNonRecursiveArgTy
  refine genArgTy_complete_of_wf (block := []) (blockRefs := []) ?_ hvocab ?_ ty
    (constrArgWF_nil ty) hfv hwk hbv false (fun _ => fun d hd => absurd hd (by simp))
  · exact ⟨by simp, fun kc hkc => htyCons kc hkc, by simp, by simp⟩
  · simp

/-- A type that `genArgTy` makes over the pool `tyCons ++ dtCons`, and that names no constructor of
    `dtCons`, is made over the pool `tyCons` alone at the same size. The two pools differ only in
    `dtCons`, and the type uses none of its names, so each application it makes comes from
    `tyCons`. -/
theorem genArgTy_restrict_pool {baseTypes : List String} {tyCons dtCons : List KnownTyCon}
    {tyParams : List TyIdentifier} :
    ∀ (size : Nat) (rca : Bool) (ty : LMonoTy),
      ty ∈ SPMF.support (genArgTy (G := SPMF) baseTypes (tyCons ++ dtCons) [] tyParams rca size) →
      (∀ r ∈ getTypeRefs ty, ∀ kc ∈ dtCons, kc.1 ≠ r) →
      ty ∈ SPMF.support (genArgTy (G := SPMF) baseTypes tyCons [] tyParams rca size) := by
  intro size
  induction size using Nat.strongRecOn with
  | _ size ih =>
    intro rca ty hty hno
    rcases (genArgTy_mem_iff _ _ _ _ _ _ _).mp hty with
      hleaf | ⟨hne, t1, t2, rfl, h1, h2⟩ | ⟨hne, k, args, rfl, hk, hargs⟩
    · exact (genArgTy_mem_iff _ _ _ _ _ _ _).mpr (Or.inl hleaf)
    · have hno1 : ∀ r ∈ getTypeRefs t1, ∀ kc ∈ dtCons, kc.1 ≠ r := by
        intro r hr kc hkc
        refine hno r ?_ kc hkc
        simp only [LMonoTy.arrow, getTypeRefs, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl hr)
      have hno2 : ∀ r ∈ getTypeRefs t2, ∀ kc ∈ dtCons, kc.1 ≠ r := by
        intro r hr kc hkc
        refine hno r ?_ kc hkc
        simp only [LMonoTy.arrow, getTypeRefs, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr hr)
      exact (genArgTy_mem_iff _ _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨hne, t1, t2, rfl,
        ih (size / 2) (by omega) false t1 h1 hno1, ih (size / 2) (by omega) rca t2 h2 hno2⟩))
    · have hkpool : (k, args.length) ∈ tyCons := by
        rcases List.mem_append.mp hk with hk' | hk'
        · exact hk'
        · exact absurd rfl (hno k (by simp only [getTypeRefs, List.mem_cons, true_or])
            (k, args.length) hk')
      refine (genArgTy_mem_iff _ _ _ _ _ _ _).mpr (Or.inr (Or.inr ⟨hne, k, args, rfl, hkpool, ?_⟩))
      intro a ha
      refine ih (size / 2) (by omega) false a (hargs a ha) ?_
      intro r hr kc hkc
      refine hno r ?_ kc hkc
      simp only [getTypeRefs, List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨a, ha, hr⟩

/-- **Reachability of `genNonRecursiveArgTy` when the context stores datatypes.** The generator
    draws over `tyCons`, which lacks the datatypes that earlier blocks give, so `VocabOk` is
    stated at the combined pool `tyCons ++ dtCons`. A type that names no constructor of `dtCons`
    is still reachable at some size from `tyCons` alone. The other hypotheses are those of
    `genNonRecursiveArgTy_complete`. -/
theorem genNonRecursiveArgTy_complete_of_datatypePool {baseTypes : BaseTys}
    {tyCons dtCons : TyCons} {C : LContext CoreLParams}
    (htyCons : ∀ kc ∈ tyCons ++ dtCons, kc.1 ≠ "arrow")
    (hvocab : VocabOk C baseTypes (tyCons ++ dtCons))
    (tyParams : List TyIdentifier) (ty : LMonoTy)
    (hfv : ∀ v ∈ LMonoTy.freeVars ty, v ∈ tyParams)
    (hwk : ArgsWellKinded C [] ty)
    (hbv : BitvecWidthOnly ty)
    (hnodt : ∀ r ∈ getTypeRefs ty, ∀ kc ∈ dtCons, kc.1 ≠ r) :
    ∃ size, ty ∈ SPMF.support
      (genNonRecursiveArgTy (G := SPMF) baseTypes tyCons tyParams size) := by
  obtain ⟨size, hsize⟩ := genNonRecursiveArgTy_complete htyCons hvocab tyParams ty hfv hwk hbv
  unfold genNonRecursiveArgTy at hsize ⊢
  exact ⟨size, genArgTy_restrict_pool size false ty hsize hnodt⟩

/-! ## Extending the state with an abstract type

The abstract-type step draws a fresh name and an arity in `[0, maxTyConArity]`. It
then emits `type name (_ … _);` and adds the new type constructor to the state.
The step has no expression and no type body. Thus it is the one step whose
reachability needs only the reachability of the name and a bound on the arity. It
does not depend on `genLExpr` and it needs no arity hypothesis.

The step has two branches. `genDeclAbstract` calls `addKnownTypeWithError`. On
`.error`, the step emits no declaration and keeps the state. To get the branch
that emits a declaration, the caller must supply the `.ok` result as the
hypothesis `hC`. This is not a true restriction, because a fresh name does not
clash. But the generator has both branches, so the support lemma must show which
branch it is about. -/

/-- **Reachability of the abstract-type step, on the branch that emits.** The
    caller supplies a name that `genFreshName` can reach and that is not a local type name, an
    arity not more than `b.maxTyConArity`, and the `.ok` result that shows the name does not
    clash in `s.C`. Then the step emits `[mkAbstractTypeDecl nm ar]` and goes to the state
    `s.addAbstract nm ar C'`. -/
theorem genDeclAbstract_complete {s : GenState} {b : Bounds} {nm : String} {ar : Nat}
    {C' : LContext CoreLParams}
    (hnm : nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) s.reserved))
    (hnmAllowed : isAllowedName nm = true)
    (hnmNotLocal : isLocalTypeName nm = false)
    (har : ar ≤ b.maxTyConArity)
    (hC : s.C.addKnownTypeWithError { name := nm, metadata := ar } default = .ok C') :
    (([mkAbstractTypeDecl nm ar]), s.addAbstract nm ar C') ∈
      SPMF.support (genDeclAbstract (G := SPMF) s b) := by
  rw [SPMF.mem_support_iff_may]; unfold genDeclAbstract genAbstractType
  walk [(mem_law (genDeclTypeName_complete hnm hnmAllowed hnmNotLocal)).obs]
  exact ⟨_, rfl, ar, ⟨Nat.zero_le _, har⟩, by rw [hC]⟩

/-! ## Extending the state with a type alias

The alias step draws a fresh name, a count of parameters, a fresh list of
parameters, and a body over the type constructors in scope *and* those parameters.
It then emits `mkAliasDecl nm body`, whose `typeArgs` field is
`(LMonoTy.freeVars body).uniq`.

Two facts give the lemma its shape:

**1. `typeArgs` is a function of the body, so it is not a free parameter.** Thus
the lemma is about the *body*. If you supply a reachable body, you get the alias
declaration that `mkAliasDecl` makes from that body. The lemma does not apply to a
well-typed alias whose declared `typeArgs` are a permutation or a superset of the
free variables of the body.

**2. The list of drawn parameters must only *include* the free variables of the
body.** The step calls `genNonRecursiveArgTy` with the drawn `tyParams`, so the
free variables of the body must come from that list. But `mkAliasDecl` then
discards `tyParams` and calculates `typeArgs` again from the body. Thus the caller
can use any list that includes those free variables. The usual selection is the
deduplicated free variables of the body. `genDeclAlias_complete_of_body` below
makes this selection. -/

/-- **Reachability of the alias step**, for a given list of drawn parameters. Three
    conditions apply. `genFreshNames` must reach `tyParams` at the length of
    `tyParams`. That length must not be more than `b.maxAliasTyParams`. And
    `genNonRecursiveArgTy` must reach `body` over the type constructors in scope and
    `tyParams`. The alias name, its type arguments and the constructor names of its body must
    use no reserved prefix, and the alias name is not a local type name. -/
theorem genDeclAlias_complete {s : GenState} {b : Bounds} {nm : String}
    {tyParams : List TyIdentifier} {body : LMonoTy}
    (hnm : nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) s.reserved))
    (hnmAllowed : isAllowedName nm = true)
    (hnmNotLocal : isLocalTypeName nm = false)
    (hlen : tyParams.length ≤ b.maxAliasTyParams)
    (hparams : tyParams ∈ SPMF.support
      (DatatypeGen.genFreshNames (G := SPMF) s.reserved tyParams.length))
    (hbody : body ∈ SPMF.support
      (genNonRecursiveArgTy (G := SPMF) s.baseTypes s.tyCons tyParams b.tySize))
    (hallowed : aliasNamesAllowed
      { name := nm, typeArgs := (LMonoTy.freeVars body).uniq, type := body } = true) :
    (([mkAliasDecl nm body]),
        { s with
          Γ := { s.Γ with aliases :=
                   { typeArgs := (LMonoTy.freeVars body).uniq, name := nm, type := body }
                     :: s.Γ.aliases }
          reserved := nm :: s.reserved }) ∈
      SPMF.support (genDeclAlias (G := SPMF) s b) := by
  rw [SPMF.mem_support_iff_may]
  -- Flattening `genAlias` lets the alias step's `match` reduce before the walk. Otherwise the walk
  -- generates the `genDeclAlias.match_1` lemmas here too, and they clash with the copies that
  -- ProgramGen.Sound generates when both modules are imported.
  simp only [genDeclAlias, genAlias, mkAliasDecl, bind_assoc, pure_bind]
  walk [(mem_law (genDeclTypeName_complete hnm hnmAllowed hnmNotLocal)).obs]
  exact ⟨_, rfl, _, ⟨Nat.zero_le _, hlen⟩, _, hparams, _, hbody, by rw [ite_eq_left hallowed]⟩

/-- **Reachability of the alias step at the usual list of parameters.** This is
    `genDeclAlias_complete` with `tyParams := (LMonoTy.freeVars body).uniq`, which
    is the list that `mkAliasDecl` calculates. Thus the caller must supply only a
    reachable body and the bound on the count of parameters. -/
theorem genDeclAlias_complete_of_body {s : GenState} {b : Bounds} {nm : String}
    {body : LMonoTy}
    (hnm : nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) s.reserved))
    (hnmAllowed : isAllowedName nm = true)
    (hnmNotLocal : isLocalTypeName nm = false)
    (hlen : (LMonoTy.freeVars body).uniq.length ≤ b.maxAliasTyParams)
    (hparams : (LMonoTy.freeVars body).uniq ∈ SPMF.support
      (DatatypeGen.genFreshNames (G := SPMF) s.reserved
        (LMonoTy.freeVars body).uniq.length))
    (hbody : body ∈ SPMF.support
      (genNonRecursiveArgTy (G := SPMF) s.baseTypes s.tyCons
        (LMonoTy.freeVars body).uniq b.tySize))
    (hallowed : aliasNamesAllowed
      { name := nm, typeArgs := (LMonoTy.freeVars body).uniq, type := body } = true) :
    (([mkAliasDecl nm body]),
        { s with
          Γ := { s.Γ with aliases :=
                   { typeArgs := (LMonoTy.freeVars body).uniq, name := nm, type := body }
                     :: s.Γ.aliases }
          reserved := nm :: s.reserved }) ∈
      SPMF.support (genDeclAlias (G := SPMF) s b) :=
  genDeclAlias_complete hnm hnmAllowed hnmNotLocal hlen hparams hbody hallowed

/-! ## Extending the state with a `distinct` declaration

The `distinct` step draws a fresh name, one monotype `τ` over the type
constructors in scope, a count of constants, and that many fresh constant names.
It declares each constant as a 0-ary function at `τ`, and then emits
`distinct[nm] c₁ … cₙ`. Each element is the annotated operator
`.op genLoc ⟨c, ()⟩ (some τ)`, which `distinctElems` builds.

This step *does* contain expressions. But `distinctElems` builds each expression
directly as an annotated `.op` node, and the step does not call `genLExpr`. Thus,
as for the two steps above, this step does not depend on the completeness of the
expression generator.

The step has two branches. It declares the constants through `GenState.registerFuncs`, which
adds each constant to the factory and registers it as the function step does, and it emits
nothing when any one of those adds fails. So the caller supplies the `some` result as the
hypothesis `hreg`, just as the abstract-type step takes an `.ok` result. Fresh
names do not clash, so this is no true restriction. -/

/-- **Reachability of the `distinct` step, on the branch that emits.** The caller
    supplies a fresh name, a reachable monotype `τ` whose constructor names use no reserved
    prefix, a reachable list of at least two constant names whose length is not more than
    `max 2 b.maxDistinctVars`, none of which uses a reserved prefix, and the `some` result
    of `registerFuncs` over the constants. Then the step emits the constant declarations followed
    by the `distinct` declaration over those names, each element annotated at `τ`.

    The constant names are drawn against `nm :: s.reserved`, which is what the
    generator does, so they are distinct from each other *and* from the
    declaration's own name. -/
theorem genDeclDistinct_complete {s : GenState} {b : Bounds} {nm : String}
    {τ : LMonoTy} {constNames : List String} {s₁ : GenState}
    (hnm : nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) s.reserved))
    (hnmAllowed : isAllowedName nm = true)
    (hτ : τ ∈ SPMF.support
      (genNonRecursiveArgTy (G := SPMF) s.baseTypes s.tyCons [] b.tySize))
    (hτAllowed : mtyAllTyConsNames isAllowedName τ = true)
    (hlen2 : 2 ≤ constNames.length)
    (hlen : constNames.length ≤ max 2 b.maxDistinctVars)
    (hconsts : constNames ∈ SPMF.support
      (DatatypeGen.genFreshNames (G := SPMF) (nm :: s.reserved) constNames.length))
    (hconstsAllowed : ∀ c ∈ constNames, isAllowedName c = true)
    (hreg : s.registerFuncs (constNames.map (constantFunc · τ)) = some s₁) :
    ((constNames.map (mkConstantDecl · τ) ++ [mkDistinctDecl nm (distinctElems τ constNames)]),
        { s₁ with reserved := constNames ++ nm :: s.reserved }) ∈
      SPMF.support (genDeclDistinct (G := SPMF) s b) := by
  rw [SPMF.mem_support_iff_may]; unfold genDeclDistinct genDistinctAssertion
  walk [(mem_law (genDeclName_complete hnm hnmAllowed)).obs, (mem_law hτ).obs]
  have hgate : (decide (2 ≤ (constNames.filter isAllowedName).length) &&
      mtyAllTyConsNames isAllowedName τ) = true := by
    simp [List.filter_eq_self.mpr hconstsAllowed, hlen2, hτAllowed]
  exact ⟨_, rfl, _, rfl, _, ⟨hlen2, hlen⟩, _, hconsts, by
    rw [ite_eq_left hgate, List.filter_eq_self.mpr hconstsAllowed, hreg]⟩

/-! ## Extending the state with a datatype block

The step for a datatype draws a block over the *combined* pool, which holds the external applied constructors
and the datatypes that an earlier block gives. It then gates the block on `LContext.addMutualBlock`. The
generator fixes the two instances of `CoreLParams` at that gate, so the hypothesis below fixes them
too and matches the generator with no instance-diamond bridge.

Unlike the three steps above, this step *does* generate types, so the arity
hypotheses apply. But it does **not** call `genLExpr`: a datatype block is types
only. That is why
the step is provable, and it is the fourth of the four `genLExpr`-free kinds.

Two lemmas, in the same relation as `genDeclAlias_complete` to
`genDeclAlias_complete_of_body`. The first one takes the reachability of the block at the size in the bounds as
a hypothesis. The second one discharges that hypothesis from `MutualADTWF` alone, through
`genMutuallyRecursiveDatatypes_complete_of_MutualADTWF`, and the size in its conclusion is then existential. -/

/-- **Reachability of the datatype step**, given a reachable block whose names are not local type
    names and the `.ok` branch of the gate. The state grows in six fields: `C` by the block,
    `reserved` and `dtCons` by the names of the block, and the three operator contexts by the
    block's derived functions. Each datatype enters `dtCons` at its own arity, which
    is `typeArgs.length`. -/
theorem genDeclDatatype_complete {s : GenState} {b : Bounds}
    {block : MutualDatatype Unit} {C' : LContext CoreLParams}
    (hblock : block ∈ SPMF.support
      (DatatypeGen.genMutuallyRecursiveDatatypes (G := SPMF)
        s.baseTypes (s.tyCons ++ s.dtCons) b.maxExtraDatatypes b.maxTyParams
        b.maxExtraBaseConstrs b.maxRecConstrs b.maxArgs b.maxDatatypeSize s.reserved))
    (hnamesAllowed : ∀ d ∈ block, isAllowedName d.name = true)
    (hnamesNotLocal : ∀ d ∈ block, isLocalTypeName d.name = false)
    (hC : @LContext.addMutualBlock CoreLParams _ instInhabitedPUnit _
      _ s.C block = .ok C') :
    (([.type (.data block) .empty]),
        { s with C := C'
                 reserved := block.map (·.name) ++ s.reserved
                 dtCons := block.map (fun d => (d.name, d.typeArgs.length)) ++ s.dtCons
                 octx := OpCtx.ofList (adtDerivedOps block b.derivedFamilies ++ s.octx.ops)
                 pctx := adtDerivedPolyOps block b.derivedFamilies ++ s.pctx
                 derivedPctx :=
                   adtDerivedPolyOps block b.derivedFamilies ++ s.derivedPctx }) ∈
      SPMF.support (genDeclDatatype (G := SPMF) s b) := by
  have hgate : ∀ d ∈ block, (isAllowedName d.name && !isLocalTypeName d.name) = true := by
    intro d hd
    simp only [hnamesAllowed d hd, hnamesNotLocal d hd, Bool.not_false, Bool.and_self]
  rw [SPMF.mem_support_iff_may]; unfold genDeclDatatype; walk [(mem_law hblock).obs]
  exact ⟨_, rfl, by rw [ite_eq_left (List.all_eq_true.mpr hgate), hC]⟩

open Core.TypeSpec DatatypeGen in
/-- **The step for a datatype is reachable from `MutualADTWF` alone.** This theorem is
    `genDeclDatatype_complete` with its hypothesis about the block discharged by
    `genMutuallyRecursiveDatatypes_complete_of_MutualADTWF`. The caller gives no order of the datatypes and no
    rank, because that theorem builds them itself.

    The side conditions are the ones of that theorem, at the combined pool and at the reserved set of the state.
    They are the reachability and the freshness of the names and of the parameters,
    `hasDefaultTesterName`, the limits of the generator, `VocabOk` on the pool and
    `BitvecWidthOnly` on each constructor argument type.

    The size is existential, for the same reason as in the theorem that this one uses: an argument type of a
    constructor can have any size, so no fixed size for a datatype reaches each block. Therefore the conclusion
    varies that one field of the bounds. -/
theorem genDeclDatatype_complete_of_MutualADTWF {s : GenState} {b : Bounds}
    {block : MutualDatatype Unit} {C' : LContext CoreLParams}
    (hn : NamesOk s.baseTypes (s.tyCons ++ s.dtCons) (block.map (·.name)))
    (hwf : MutualADTWF s.C block)
    (hnew : ∀ d ∈ block, s.C.datatypes.getType d.name = none)
    (hcount : block.length ≤ b.maxExtraDatatypes + 1)
    (hnamesIdent : ∀ d ∈ block, d.name ∈ SPMF.support (genIdentName (G := SPMF)))
    (hnamesFresh : ∀ d ∈ block,
      d.name ∉ initialReserved s.baseTypes (s.tyCons ++ s.dtCons) s.reserved)
    (hparamsLen : ∀ d ∈ block, d.typeArgs.length ≤ b.maxTyParams)
    (hparamsIdent : ∀ d ∈ block, ∀ p ∈ d.typeArgs,
      p ∈ SPMF.support (genIdentName (G := SPMF)))
    (hparamsFresh : ∀ d ∈ block, ∀ p ∈ d.typeArgs,
      p ∉ block.map (·.name)
        ++ initialReserved s.baseTypes (s.tyCons ++ s.dtCons) s.reserved)
    (hparamsAllowed : ∀ d ∈ block, ∀ p ∈ d.typeArgs, isAllowedName p = true)
    (hnamesAllowed : ∀ d ∈ block, isAllowedName d.name = true)
    (hnamesNotLocal : ∀ d ∈ block, isLocalTypeName d.name = false)
    (hctors_nf : ∀ d ∈ block, ∀ c ∈ d.constrs, hasDefaultTesterName c)
    (hctors_len : ∀ d ∈ block, ∀ c ∈ d.constrs, c.args.length ≤ b.maxArgs)
    (hnames_ident : ∀ d ∈ block, ∀ nm' ∈ ctorsNames d.constrs,
      nm' ∈ SPMF.support (genIdentName (G := SPMF)))
    (hctors_nd : ∀ d ∈ block, (constrNameList d.constrs).Nodup)
    (hfields_nd : ∀ d ∈ block, (fieldNameList d.constrs).Nodup)
    (hctors_fresh : ∀ d ∈ block, ∀ nm' ∈ constrNameList d.constrs,
      nm' ∉ block.map (·.name)
        ++ initialReserved s.baseTypes (s.tyCons ++ s.dtCons) s.reserved)
    (hfields_fresh : ∀ d ∈ block, ∀ nm' ∈ fieldNameList d.constrs,
      nm' ∉ block.map (·.name)
        ++ initialReserved s.baseTypes (s.tyCons ++ s.dtCons) s.reserved)
    (hreclen : ∀ d ∈ block, d.constrs.length ≤ b.maxRecConstrs + 1)
    (hvocab : VocabOk s.C s.baseTypes (s.tyCons ++ s.dtCons))
    (hbv : ∀ d ∈ block, ∀ c ∈ d.constrs, ∀ arg ∈ c.args, BitvecWidthOnly arg.2)
    (hC : @LContext.addMutualBlock CoreLParams _ instInhabitedPUnit _
      _ s.C block = .ok C') :
    ∃ sz, (([.type (.data block) .empty]),
        { s with C := C'
                 reserved := block.map (·.name) ++ s.reserved
                 dtCons := block.map (fun d => (d.name, d.typeArgs.length)) ++ s.dtCons
                 octx := OpCtx.ofList (adtDerivedOps block b.derivedFamilies ++ s.octx.ops)
                 pctx := adtDerivedPolyOps block b.derivedFamilies ++ s.pctx
                 derivedPctx :=
                   adtDerivedPolyOps block b.derivedFamilies ++ s.derivedPctx }) ∈
      SPMF.support
        (genDeclDatatype (G := SPMF) s { b with maxDatatypeSize := sz }) := by
  obtain ⟨sz, hblock⟩ := genMutuallyRecursiveDatatypes_complete_of_MutualADTWF
    (maxExtraDatatypes := b.maxExtraDatatypes) (maxTyParams := b.maxTyParams)
    (maxExtraBaseConstrs := b.maxExtraBaseConstrs) (maxRecConstrs := b.maxRecConstrs)
    (maxArgs := b.maxArgs) (extraReserved := s.reserved)
    hn hwf hnew hcount hnamesIdent hnamesFresh hparamsLen hparamsIdent
    hparamsFresh hparamsAllowed hctors_nf hctors_len hnames_ident hctors_nd hfields_nd
    hctors_fresh hfields_fresh hreclen hvocab hbv
  exact ⟨sz, genDeclDatatype_complete (b := { b with maxDatatypeSize := sz }) hblock
    hnamesAllowed hnamesNotLocal hC⟩

/-! ## Program assembly

`genProgram` is `genDeclsFold` from `initState` wrapped into a `Program`. So a
reachable fold trace gives a reachable program. -/

theorem genProgram_complete_of_fold {numDecls : Nat} {b : Bounds} {decls : List Decl}
    {sf : GenState}
    (h : (decls, sf) ∈ SPMF.support (genDeclsFold (G := SPMF) initState b numDecls)) :
    ({ decls := decls } : Program) ∈ SPMF.support (genProgram (G := SPMF) numDecls b) := by
  simp only [genProgram, mem_support_bind_iff, mem_support_pure_iff]
  exact ⟨(decls, sf), h, rfl⟩

/-! ## The reduction, in use from end to end

This section shows that the lemmas above fit together. Each `example` composes a
reachable step through three lemmas: the weighted dispatch
(`genDeclStep_complete_of_mem`), the fold (`genDeclsFold_cons_complete`), and the
assembly of the program (`genProgram_complete_of_fold`). The result is a reachable
*whole program*.

There are two, at the opposite ends of the range of the steps. The first is the
abstract-type step, which is the most simple kind, and it grows one field of the
state. The second is the datatype step, which grows three (`C`, `reserved` and
`dtCons`) and passes through the `addMutualBlock` gate. The second is therefore the
one that checks that the state a declaration-extension lemma *names* is the state the fold
*threads*, which a one-field step cannot really test.

Both typecheck with no adjustment beyond `simpa` or `simp [genDeclsFold]`, so the
interface of the lemmas holds up in use. These are the paths in the package from a
fact about a declaration to the support of `genProgram`. They remain narrow, because
each has a single declaration. -/

example (b : Bounds) (nm : String) (ar : Nat) (C' : LContext Core.CoreLParams)
    (hnm : nm ∈ SPMF.support
      (DatatypeGen.genFreshName (G := SPMF) initState.reserved))
    (hnmAllowed : isAllowedName nm = true)
    (hnmNotLocal : isLocalTypeName nm = false)
    (har : ar ≤ b.maxTyConArity)
    (hC : initState.C.addKnownTypeWithError { name := nm, metadata := ar } default = .ok C') :
    ({ decls := [mkAbstractTypeDecl nm ar] } : Program) ∈
      SPMF.support (genProgram (G := SPMF) 1 b) := by
  refine genProgram_complete_of_fold (sf := initState.addAbstract nm ar C') ?_
  have hstep :=
    genDeclAbstract_complete (s := initState) (b := b) hnm hnmAllowed hnmNotLocal har hC
  have hdispatch := genDeclStep_complete_of_mem (s := initState) (b := b)
    (ds := [mkAbstractTypeDecl nm ar]) (Or.inl hstep)
  have hfold := genDeclsFold_cons_complete (n := 0) hdispatch
    (show ([], initState.addAbstract nm ar C') ∈
      SPMF.support (genDeclsFold (G := SPMF) (initState.addAbstract nm ar C') b 0) from by
      simp [genDeclsFold])
  simpa using hfold

/-- The same composition for the **datatype** step, which is the step that grows
    six fields of the state at once (`C`, `reserved`, `dtCons` and the three operator
    contexts). It therefore
    checks the part of the interface that the abstract-type path above does not: that
    the state which `genDeclDatatype_complete` names is exactly the state the fold
    threads onward. -/
example (b : Bounds) (block : MutualDatatype Unit) (C' : LContext Core.CoreLParams)
    (hblock : block ∈ SPMF.support
      (DatatypeGen.genMutuallyRecursiveDatatypes (G := SPMF)
        initState.baseTypes (initState.tyCons ++ initState.dtCons)
        b.maxExtraDatatypes b.maxTyParams b.maxExtraBaseConstrs b.maxRecConstrs
        b.maxArgs b.maxDatatypeSize initState.reserved))
    (hnamesAllowed : ∀ d ∈ block, isAllowedName d.name = true)
    (hnamesNotLocal : ∀ d ∈ block, isLocalTypeName d.name = false)
    (hC : @LContext.addMutualBlock Core.CoreLParams _ instInhabitedPUnit _
      _ initState.C block = .ok C') :
    ({ decls := [.type (.data block) .empty] } : Program) ∈
      SPMF.support (genProgram (G := SPMF) 1 b) := by
  have hstep := genDeclDatatype_complete (s := initState) (b := b) hblock hnamesAllowed
    hnamesNotLocal hC
  have hdispatch := genDeclStep_complete_of_mem (s := initState) (b := b)
    (ds := [.type (.data block) .empty])
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hstep)))))
  refine genProgram_complete_of_fold
    (sf := { initState with C := C'
                            reserved := block.map (·.name) ++ initState.reserved
                            dtCons := block.map (fun d => (d.name, d.typeArgs.length))
                              ++ initState.dtCons
                            octx := OpCtx.ofList
                              (adtDerivedOps block b.derivedFamilies ++ initState.octx.ops)
                            pctx :=
                              adtDerivedPolyOps block b.derivedFamilies ++ initState.pctx
                            derivedPctx := adtDerivedPolyOps block b.derivedFamilies
                              ++ initState.derivedPctx }) ?_
  refine genDeclsFold_cons_complete (n := 0) (rest := []) hdispatch ?_
  simp [genDeclsFold]

end ProgramGen
