import StrataGenerators.ProgramGen.Complete
import StrataGenerators.StmtHasTypeAGenCompleteExists

/-!
# Whole-program completeness, for some `Bounds`

`Bounds` collects the size parameters of the program generator, so that a statement about the
generator quantifies over one `Bounds` value instead of reasoning about each size separately.
`genProgram_complete_of_fold` composes declaration-extension lemmas at one *fixed* `b : Bounds`. This
module removes `b` from the statement: `genProgram_complete_eventually` says that if each
declaration step of a trace is reachable at every large enough bound, the whole program is reachable
by `genProgram … b` for *some* `b`.

Every premise of a declaration-extension lemma asks a bound to be *large enough*, so it suffices to
look at `Bounds.uniform N fam allBody cap`, whose numeric fields other than the arity cap `cap` all
equal one number `N`. The families, the body flag and the cap stay fixed along a trace; one cap is
enough because a program has finitely many polymorphic schemes.
"At every large enough bound" is then `Eventually` over `N`, and the steps of a trace combine
through `Eventually.and`.

The lemmas `extend*_eventually` lift each declaration-extension lemma to this form. A premise that
bounds a length by a field holds eventually by itself. A premise about a sub-generator's support at
one field (`genNonRecursiveArgTy` at `tySize`, `genLExpr` at `exprDepth`, `genProcedure` at
`procSize`, `procLen` and `maxStmtSeqLen`, `genFuncSig`, `genFuncParts` and `genFunction` at
`funcDepth`, the datatype generator at its fields) becomes an `Eventually` premise in that field.
-/

open Lambda RandomChoice Core Imperative
open StrataGenerators StrataGenerators.Procedure StrataGenerators.Stmt.SpecComplete

namespace ProgramGen

/-- The `Bounds` value whose numeric fields are all `N`, except the arity cap `cap` of polymorphic
    operators, with the derived-operator families `fam` and the body flag `allBody`. -/
def Bounds.uniform (N : Nat) (fam : DerivedOpFamilies) (allBody : Bool) (cap : Nat) :
    Bounds where
  maxTyConArity := N
  maxAliasTyParams := N
  tySize := N
  exprDepth := N
  funcDepth := N
  maxRecFuncs := N
  maxDistinctVars := N
  maxExtraDatatypes := N
  maxTyParams := N
  maxExtraBaseConstrs := N
  maxRecConstrs := N
  maxArgs := N
  maxDatatypeSize := N
  procSize := N
  procLen := N
  maxStmtSeqLen := N
  derivedFamilies := fam
  allBodyPolyOps := allBody
  maxPolyArity := cap

-- ── Declaration-extension lemmas, at every large enough uniform bound ───────

/-- A type that names no datatype of the pool is reached by `genNonRecursiveArgTy` at every large
    enough size, in a context that stores datatypes. This is
    `genNonRecursiveArgTy_complete_of_datatypePool` with the size made uniform by
    `genArgTy_mono`. -/
theorem genNonRecursiveArgTy_eventually_of_datatypePool {baseTypes : BaseTys}
    {tyCons dtCons : TyCons} {C : LContext CoreLParams}
    (htyCons : ∀ kc ∈ tyCons ++ dtCons, kc.1 ≠ "arrow")
    (hvocab : DatatypeGen.VocabOk C baseTypes (tyCons ++ dtCons))
    (tyParams : List TyIdentifier) (ty : LMonoTy)
    (hfv : ∀ v ∈ LMonoTy.freeVars ty, v ∈ tyParams)
    (hwk : DatatypeGen.ArgsWellKinded C [] ty)
    (hbv : DatatypeGen.BitvecWidthOnly ty)
    (hnodt : ∀ r ∈ getTypeRefs ty, ∀ kc ∈ dtCons, kc.1 ≠ r) :
    Eventually fun d => ty ∈ SPMF.support
      (genNonRecursiveArgTy (G := SPMF) baseTypes tyCons tyParams d) := by
  obtain ⟨size, hsize⟩ := genNonRecursiveArgTy_complete_of_datatypePool htyCons hvocab tyParams ty
    hfv hwk hbv hnodt
  unfold genNonRecursiveArgTy at hsize ⊢
  exact ⟨size, fun _ hn => DatatypeGen.genArgTy_mono _ hsize hn⟩

section steps
variable {fam : DerivedOpFamilies} {allBody : Bool} {cap : Nat} {s : GenState}

/-- An abstract type under a fresh, allowed name that the context accepts is a step of
    `genDeclStep` at every large enough uniform bound. -/
theorem extendAbstract_eventually {nm : String} {ar : Nat} {C' : LContext CoreLParams}
    (hnm : nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) s.reserved))
    (hnmAllowed : isAllowedName nm = true)
    (hC : s.C.addKnownTypeWithError { name := nm, metadata := ar } default = .ok C') :
    Eventually fun N => (([mkAbstractTypeDecl nm ar]), s.addAbstract nm ar C') ∈
      SPMF.support (genDeclStep (G := SPMF) s (Bounds.uniform N fam allBody cap)) :=
  (le_eventually ar).mono fun _ h =>
    genDeclStep_complete_of_mem (.inl (genDeclAbstract_complete hnm hnmAllowed h hC))

/-- An alias under a fresh, allowed name, with fresh type parameters, a body that
    `genNonRecursiveArgTy` eventually reaches over the state's type pools, and names that
    `aliasNamesAllowed` accepts, is a step of `genDeclStep` at every large enough uniform bound. -/
theorem extendAlias_eventually {nm : String} {tyParams : List TyIdentifier} {body : LMonoTy}
    (hnm : nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) s.reserved))
    (hnmAllowed : isAllowedName nm = true)
    (hparams : tyParams ∈ SPMF.support
      (DatatypeGen.genFreshNames (G := SPMF) s.reserved tyParams.length))
    (hbody : Eventually fun d => body ∈ SPMF.support
      (genNonRecursiveArgTy (G := SPMF) s.baseTypes s.tyCons tyParams d))
    (hallowed : aliasNamesAllowed
      { name := nm, typeArgs := (LMonoTy.freeVars body).uniq, type := body } = true) :
    Eventually fun N => (([mkAliasDecl nm body]),
        { s with
          Γ := { s.Γ with aliases :=
                   { typeArgs := (LMonoTy.freeVars body).uniq, name := nm, type := body }
                     :: s.Γ.aliases }
          reserved := nm :: s.reserved }) ∈ SPMF.support
          (genDeclStep (G := SPMF) s (Bounds.uniform N fam allBody cap)) :=
  ((le_eventually tyParams.length).and hbody).mono fun _ ⟨h₁, h₂⟩ =>
    genDeclStep_complete_of_mem (.inr (.inl
      (genDeclAlias_complete hnm hnmAllowed h₁ hparams h₂ hallowed)))

/-- An axiom under a fresh, allowed name, whose boolean expression `genLExpr` at the arity cap
    `cap` eventually reaches over the ground operators of `s.octx` and the schemes of `s.pctx`, is
    a step of `genDeclStep` at every large enough uniform bound. -/
theorem extendAxiom_eventually {nm : String} {e : PExpr}
    (hnm : nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) s.reserved))
    (hnmAllowed : isAllowedName nm = true)
    (he : Eventually fun d => e ∈ SPMF.support
      (genLExpr (G := SPMF) [] (opsOver [] s.octx) s.pctx [] [] d .bool (maxNumArgs := cap))) :
    Eventually fun N => (([mkAxiomDecl nm e]), { s with reserved := nm :: s.reserved }) ∈
      SPMF.support (genDeclStep (G := SPMF) s (Bounds.uniform N fam allBody cap)) :=
  he.mono fun _ h =>
    genDeclStep_complete_of_mem (.inr (.inr (.inl (genDeclAxiom_complete hnm hnmAllowed h))))

/-- A `distinct` group under a fresh, allowed name, over fresh, allowed constant names of an
    element type that `genNonRecursiveArgTy` eventually reaches with allowed constructor names, is
    a step of `genDeclStep` at every large enough uniform bound when the context accepts the
    constants. -/
theorem extendDistinct_eventually {nm : String} {τ : LMonoTy} {constNames : List String}
    {s₁ : GenState}
    (hnm : nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) s.reserved))
    (hnmAllowed : isAllowedName nm = true)
    (hτ : Eventually fun d => τ ∈ SPMF.support
      (genNonRecursiveArgTy (G := SPMF) s.baseTypes s.tyCons [] d))
    (hτAllowed : mtyAllTyConsNames isAllowedName τ = true)
    (hconsts : constNames ∈ SPMF.support
      (DatatypeGen.genFreshNames (G := SPMF) (nm :: s.reserved) constNames.length))
    (hconstsAllowed : ∀ c ∈ constNames, isAllowedName c = true)
    (hreg : s.registerFuncs (constNames.map (constantFunc · τ)) = some s₁) :
    Eventually fun N => ((constNames.map (mkConstantDecl · τ) ++
          [mkDistinctDecl nm (distinctElems τ constNames)]),
        { s₁ with reserved := constNames ++ nm :: s.reserved }) ∈
      SPMF.support (genDeclStep (G := SPMF) s (Bounds.uniform N fam allBody cap)) :=
  (hτ.and (le_eventually constNames.length)).mono fun _ ⟨h₁, h₂⟩ =>
    genDeclStep_complete_of_mem (.inr (.inr (.inr (.inl
      (genDeclDistinct_complete hnm hnmAllowed h₁ hτAllowed (le_max_of_le_right h₂) hconsts
        hconstsAllowed hreg)))))

/-- A datatype block that `genMutuallyRecursiveDatatypes` eventually reaches over the state's
    pools, whose datatype names are allowed and which the context accepts, is a step of
    `genDeclStep` at every large enough uniform bound with the families `fam`. -/
theorem extendDatatype_eventually {block : MutualDatatype Unit} {C' : LContext CoreLParams}
    (hblock : Eventually fun N => block ∈ SPMF.support
      (DatatypeGen.genMutuallyRecursiveDatatypes (G := SPMF)
        s.baseTypes (s.tyCons ++ s.dtCons) N N N N N N s.reserved))
    (hnamesAllowed : ∀ d ∈ block, isAllowedName d.name = true)
    (hC : @LContext.addMutualBlock CoreLParams _ instInhabitedPUnit _
      _ s.C block = .ok C') :
    Eventually fun N => (([.type (.data block) .empty]),
        { s with C := C'
                 reserved := block.map (·.name) ++ s.reserved
                 dtCons := block.map (fun d => (d.name, d.typeArgs.length)) ++ s.dtCons
                 octx := OpCtx.ofList (adtDerivedOps block fam ++ s.octx.ops)
                 pctx := adtDerivedPolyOps block fam ++ s.pctx
                 derivedPctx := adtDerivedPolyOps block fam ++ s.derivedPctx }) ∈
      SPMF.support (genDeclStep (G := SPMF) s (Bounds.uniform N fam allBody cap)) :=
  hblock.mono fun _ h => genDeclStep_complete_of_mem (.inr (.inr (.inr (.inr (.inl
    (genDeclDatatype_complete h hnamesAllowed hC))))))

/-- A procedure under a fresh, allowed name that `genProcedure` at the arity cap `cap` eventually
    reaches over the state's operators and `s.bodyPctx allBody` is a step of `genDeclStep` at every
    large enough uniform bound. -/
theorem extendProcedure_eventually {proc : Procedure} {nm : String}
    (hproc : Eventually fun N => proc ∈ SPMF.support
      (StrataGenerators.Procedure.genProcedure (G := SPMF) s.octx s.procs s.C s.Γ N N
        (s.bodyPctx allBody) (maxStmtSeqLen := N) (maxPolyArity := cap)))
    (hname : proc.header.name = ⟨nm, ()⟩)
    (hnm : nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) s.reserved))
    (hnmAllowed : isAllowedName nm = true) :
    Eventually fun N => ([.proc proc .empty], procStepState s proc nm) ∈
      SPMF.support (genDeclStep (G := SPMF) s (Bounds.uniform N fam allBody cap)) :=
  hproc.mono fun _ h => genDeclStep_complete_of_mem (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    (genDeclProcedure_complete h hname hnm hnmAllowed))))))))

/-- A non-recursive function without a measure that `genFunction` at the arity cap `cap`
    eventually reaches over the state's monomorphic operators and `s.bodyPctx allBody`, under a
    fresh, allowed name, and that the context accepts, is a step of `genDeclStep` at every large
    enough uniform bound. -/
theorem extendFunction_eventually {nm : String} {func : Function} {s' : GenState}
    (hfunc : Eventually fun d => func ∈ SPMF.support (genFunction (G := SPMF) [] s.octx d
      (s.bodyPctx allBody) (fun _ => false) s.dtCons (maxPolyArity := cap)))
    (hname : func.name = ⟨nm, ()⟩) (hnonrec : func.isRecursive = false)
    (hmeasure : func.measure = none)
    (hnm : nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) s.reserved))
    (hnmAllowed : isAllowedName nm = true)
    (hreg : s.registerFuncs [func] = some s') :
    Eventually fun N => ([.func func .empty], { s' with reserved := nm :: s.reserved }) ∈
      SPMF.support (genDeclStep (G := SPMF) s (Bounds.uniform N fam allBody cap)) :=
  hfunc.mono fun _ h => genDeclStep_complete_of_mem (.inr (.inr (.inr (.inr (.inr (.inl
    (genDeclFunction_complete h hname hnonrec hmeasure hnm hnmAllowed hreg)))))))

/-- A nonempty block of recursive functions without `inline` attributes, under fresh names, whose
    signatures `genFuncSig` eventually reaches and whose parts `genFuncParts` at the arity cap `cap`
    eventually reaches over the monomorphic operators of the state that registers the signatures,
    the schemes of the polymorphic signatures and `s.bodyPctx allBody`, is a step of `genDeclStep`
    at every large enough uniform bound when the context accepts the signatures and the
    functions. -/
theorem extendRecFuncBlock_eventually {names : List String} {funcs : List Function}
    {sStub s₁ : GenState}
    (hlen : 1 ≤ names.length)
    (hnames : DeclNamesReach s.reserved names)
    (hfnames : funcs.map (fun f => f.name.name) = names)
    (hsigs : ∀ f ∈ funcs, Eventually fun d => funcStub f ∈ SPMF.support (genFuncSig (G := SPMF)
      f.name.name d
      (fun _ => false)
      s.dtCons))
    (hstub : s.registerFuncs (funcs.map funcStub) = some sStub)
    (hparts : ∀ f ∈ funcs, Eventually fun d => f ∈ SPMF.support (genFuncParts (G := SPMF)
      (pure true) [] sStub.octx d
      ((funcs.map funcStub).filterMap funcPolyOpEntry ++ s.bodyPctx allBody)
      s.dtCons (funcStub f) (maxPolyArity := cap)))
    (hnoInline : ∀ f ∈ funcs, ∀ a ∈ f.attr, a ≠ .inline)
    (hreg : s.registerFuncs funcs = some s₁) :
    Eventually fun N =>
      ([.recFuncBlock funcs .empty], { s₁ with reserved := names ++ s.reserved }) ∈
        SPMF.support (genDeclStep (G := SPMF) s (Bounds.uniform N fam allBody cap)) :=
  ((le_eventually names.length).and ((Eventually.forall_mem funcs hsigs).and
    (Eventually.forall_mem funcs hparts))).mono fun _ ⟨h₁, h₂, h₃⟩ =>
    genDeclStep_complete_of_mem (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (genDeclRecFuncBlock_complete hlen (le_max_of_le_right h₁) hnames hfnames h₂ hstub h₃
        hnoInline hreg))))))))

end steps

-- ── Traces and whole programs ───────────────────────────────────────────────

/-- The state at the end of a trace of declaration steps from `s`. -/
def traceFinal : GenState → List (List Decl × GenState) → GenState
  | s, [] => s
  | _, (_, s') :: rest => traceFinal s' rest

/-- Each step of the trace, from the state the previous step leaves, is reachable by
    `genDeclStep` at every large enough uniform bound with the families `fam`, the body flag
    `allBody` and the arity cap `cap`. -/
def TraceReach (fam : DerivedOpFamilies) (allBody : Bool) (cap : Nat) :
    GenState → List (List Decl × GenState) → Prop
  | _, [] => True
  | s, (ds, s') :: rest =>
      (Eventually fun N =>
        (ds, s') ∈ SPMF.support (genDeclStep (G := SPMF) s (Bounds.uniform N fam allBody cap))) ∧
      TraceReach fam allBody cap s' rest

/-- **The fold, at every large enough uniform bound.** A trace whose steps are each eventually
    reachable is, as a whole, eventually reachable by `genDeclsFold`. -/
theorem genDeclsFold_complete_eventually (fam : DerivedOpFamilies) (allBody : Bool) (cap : Nat) :
    ∀ (steps : List (List Decl × GenState)) (s : GenState), TraceReach fam allBody cap s steps →
      Eventually fun N => ((steps.map Prod.fst).flatten, traceFinal s steps) ∈
        SPMF.support (genDeclsFold (G := SPMF) s (Bounds.uniform N fam allBody cap) steps.length)
  | [], s, _ => .of_forall fun _ => by
    simp [traceFinal, genDeclsFold]
  | (ds, s') :: rest, s, ⟨h, hrest⟩ =>
    (h.and (genDeclsFold_complete_eventually fam allBody cap rest s' hrest)).mono
      fun _ ⟨h₁, h₂⟩ => by
        simpa [traceFinal] using genDeclsFold_cons_complete h₁ h₂

/-- **Whole-program completeness, for some `Bounds`.** If each declaration step of a trace
    from `initState` is reachable at every large enough uniform bound with the families `fam`, the
    body flag `allBody` and the arity cap `cap`, then `genProgram` reaches the program of the
    trace's declarations at some `b : Bounds` with those families, that flag and that cap. -/
theorem genProgram_complete_eventually (fam : DerivedOpFamilies) (allBody : Bool) (cap : Nat)
    (steps : List (List Decl × GenState)) (h : TraceReach fam allBody cap initState steps) :
    ∃ b : Bounds, b.derivedFamilies = fam ∧ b.allBodyPolyOps = allBody ∧ b.maxPolyArity = cap ∧
      ({ decls := (steps.map Prod.fst).flatten } : Program) ∈
        SPMF.support (genProgram (G := SPMF) steps.length b) := by
  obtain ⟨N, hN⟩ := genDeclsFold_complete_eventually fam allBody cap steps initState h
  exact ⟨Bounds.uniform N fam allBody cap, rfl, rfl, rfl,
    genProgram_complete_of_fold (hN N (Nat.le_refl N))⟩

end ProgramGen
