import StrataGenerators.FunctionHasTypeAGen

open Lambda LExpr RandomChoice Core Imperative TypeSpec ArbString
open StrataGenerators.Dedup

/-! # The completeness of `genFunction` -/

namespace StrataGenerators.Function

variable {maxPolyArity : Nat}

/-- `genRareFlag` reaches both values. -/
theorem mem_support_genRareFlag (b : Bool) :
    b ∈ SPMF.support (genRareFlag (G := SPMF)) := by
  rw [SPMF.mem_support_iff_may, genRareFlag]; walk
  cases b <;> simp

/-- `genFuncAttr depth` reaches every attribute whose parameter index, if any, is at most
    `depth` and whose base name, if it is a monomorphization copy, `genIdentName` can produce. -/
theorem genFuncAttr_complete (depth : Nat) (a : Strata.DL.Util.FuncAttr)
    (h : ∀ i ∈ attrParamIdx a, i ≤ depth)
    (hBase : ∀ b, a = .monoCopyOf b → b ∈ SPMF.support (genIdentName (G := SPMF))) :
    a ∈ SPMF.support (genFuncAttr (G := SPMF) depth) := by
  have hzero : 0 ∈ List.range (depth + 1) := List.mem_range.mpr (by omega)
  have hidx : ∀ i, attrParamIdx a = some i → i ∈ List.range (depth + 1) :=
    fun i hi => List.mem_range.mpr (by have hle := h i hi; omega)
  rw [genFuncAttr, mem_support_frequency_iff]
  by_cases hmono : ∃ b, a = .monoCopyOf b
  · obtain ⟨b, rfl⟩ := hmono
    exact ⟨1, fun () => .monoCopyOf <$> genIdentName, by simp, by omega,
      mem_support_map_iff.mpr ⟨b, hBase b rfl, rfl⟩⟩
  by_cases harray : ∃ op, a = .smtArrayOp op
  · obtain ⟨op, rfl⟩ := harray
    have hop : op ∈ SPMF.support (elements (G := SPMF)
        [.select, .store, .storeBool false, .storeBool true] (by simp)) := by
      rw [mem_support_elements_iff]
      rcases op with _ | _ | b
      · simp
      · simp
      · cases b <;> simp
    exact ⟨1, fun () => .smtArrayOp <$> elements
        [.select, .store, .storeBool false, .storeBool true] (by simp), by simp, by omega,
      mem_support_map_iff.mpr ⟨op, hop, rfl⟩⟩
  · refine ⟨6, _, List.mem_cons_self, by omega, ?_⟩
    rw [SPMF.mem_support_iff_may]; walk
    cases a with
    | inline => exact ⟨0, hzero, by simp⟩
    | inlineIfConstr i => exact ⟨i, hidx i rfl, by simp⟩
    | evalIfConstr i => exact ⟨i, hidx i rfl, by simp⟩
    | evalIfValue i => exact ⟨i, hidx i rfl, by simp⟩
    | inlineIfAllValues => exact ⟨0, hzero, by simp⟩
    | shortCircuit => exact ⟨0, hzero, by simp⟩
    | unverified => exact ⟨0, hzero, by simp⟩
    | monoCopyOf b => exact absurd ⟨b, rfl⟩ hmono
    | smtArrayOp op => exact absurd ⟨op, rfl⟩ harray

/-- **Completeness of `genFuncSig`.** It reaches the signature of each function whose type
    arguments are distinct reachable names that all occur in the signature, whose formals have
    distinct reachable names that `avoid` does not flag, whose input types `genInputTy dts`
    reaches and whose output type `genLMonoTy` reaches over the type arguments. -/
theorem genFuncSig_complete (depth : Nat) (avoid : String → Bool) (dts : List (String × Nat))
    (func : Function)
    (hTyArgsNodup : func.typeArgs.Nodup) (hInputsNodup : func.inputs.keys.Nodup)
    (hTyArgsInSig : ∀ ta ∈ func.typeArgs,
      ta ∈ LMonoTy.freeVars (LMonoTy.mkArrow' func.output func.inputs.values))
    (hTyArgsLen : func.typeArgs.length ≤ depth)
    (hTyArgsReach : ∀ s ∈ func.typeArgs, s ∈ SPMF.support (genIdentName (G := SPMF)))
    (hInputNamesLen : (func.inputs.keys.map (·.name)).length ≤ depth)
    (hInputNamesReach : ∀ s ∈ func.inputs.keys.map (·.name),
      s ∈ SPMF.support (genIdentName (G := SPMF)))
    (hInputTyReach : ∀ ty ∈ func.inputs.values,
      ty ∈ SPMF.support (genInputTy (G := SPMF) dts func.typeArgs depth))
    (hOutputReach : func.output ∈ SPMF.support (genLMonoTy (G := SPMF) func.typeArgs depth))
    (hAvoidInputs : ∀ x ∈ func.inputs.keys, avoid x.name = false) :
    funcStub func ∈
      SPMF.support (genFuncSig (G := SPMF) func.name.name depth avoid dts) := by
  -- Each filter of the generator leaves the parts of `func` unchanged.
  have hInputsEq : func.inputs.filter (fun p => !avoid p.1.name) = func.inputs := by
    refine List.filter_eq_self.mpr ?_
    intro p hp
    have hkey : p.1 ∈ func.inputs.keys := by
      rw [ListMap.keys_eq_map_fst]
      exact List.mem_map_of_mem hp
    simp only [hAvoidInputs p.1 hkey, Bool.not_false]
  have hSigEq : func.typeArgs.filter
      (fun a => (LMonoTy.freeVars (LMonoTy.mkArrow' func.output (ListMap.values func.inputs))).contains a)
      = func.typeArgs := by
    refine List.filter_eq_self.mpr ?_
    intro a ha
    exact List.contains_iff_mem.mpr (hTyArgsInSig a ha)
  simp only [genFuncSig, mem_support_bind_iff, mem_support_pure_iff]
  refine ⟨func.typeArgs, ?_, func.inputs, ?_, func.output, hOutputReach, ?_⟩
  · -- `genTypeArgs` reaches the type arguments. They hold no duplicate, so `List.uniq` leaves
    -- them unchanged.
    exact genTypeArgs_complete depth func.typeArgs hTyArgsNodup
      (mem_support_genNameList_iff depth func.typeArgs |>.mpr ⟨hTyArgsLen, hTyArgsReach⟩)
  · exact genInputs_complete _ depth func.inputs hInputsNodup
      (mem_support_genNameList_iff depth _ |>.mpr ⟨hInputNamesLen, hInputNamesReach⟩)
      hInputTyReach
  · rw [hInputsEq, hSigEq]
    rfl

/-- `genMeasure` reaches every optional measure that is an `int` expression `genLExpr` reaches whose
    bare variable, if it is one, is a formal, or a formal of `datatypeFormals dts inputs` annotated
    with its type. -/
theorem genMeasure_complete (dts : List (String × Nat)) (fctx : FVarCtx) (octx : OpCtx)
    (tvars : List TyIdentifier) (depth : Nat) (pctx : PolyOpCtx)
    (inputs : ListMap (Identifier Unit) LMonoTy) (o : Option LExpr')
    (ho : ∀ m, o = some m →
      (measureOnFormal inputs m = true ∧
        m ∈ SPMF.support (genLExpr (G := SPMF) (maxPolyArity := maxPolyArity) fctx octx pctx tvars
            [] depth .int)) ∨
      ∃ p ∈ datatypeFormals dts inputs, m = .read genLoc p.1 (some p.2)) :
    o ∈ SPMF.support (genMeasure (G := SPMF) (maxPolyArity := maxPolyArity) dts fctx octx tvars
        depth pctx inputs) := by
  have hint : (∀ m, o = some m → measureOnFormal inputs m = true ∧
      m ∈ SPMF.support (genLExpr (G := SPMF) (maxPolyArity := maxPolyArity) fctx octx pctx tvars []
          depth .int)) →
      o ∈ SPMF.support (genIntMeasure (G := SPMF) (maxPolyArity := maxPolyArity) fctx octx tvars
          depth pctx inputs) := by
    intro h
    rw [genIntMeasure, mem_support_map_iff]
    refine ⟨o, genOptExpr_complete _ _ _ _ _ o (fun m hm => (h m hm).2), ?_⟩
    cases o with
    | none => rfl
    | some m => simp only [Option.filter_some, (h m rfl).1, ite_true]
  unfold genMeasure
  split
  · rename_i hne
    rw [mem_support_frequency_iff]
    cases o with
    | none =>
      exact ⟨3, fun () => genIntMeasure fctx octx tvars depth pctx inputs maxPolyArity, by simp,
          by omega,
        hint (fun _ hm => absurd hm (by simp))⟩
    | some m =>
      rcases ho m rfl with hl | ⟨p, hp, rfl⟩
      · exact ⟨3, fun () => genIntMeasure fctx octx tvars depth pctx inputs maxPolyArity, by simp,
          by omega,
          hint (fun m' hm' => Option.some.inj hm' ▸ hl)⟩
      · refine ⟨1, fun () => (fun p => some (.read genLoc p.1 (some p.2))) <$>
          elements (datatypeFormals dts inputs) hne, by simp, by omega, ?_⟩
        rw [mem_support_map_iff]
        exact ⟨p, (mem_support_elements_iff hne).mpr hp, rfl⟩
  · rename_i hnil
    refine hint (fun m hm => ?_)
    rcases ho m hm with hl | ⟨p, hp, _⟩
    · exact hl
    · rw [not_not.mp hnil] at hp
      exact absurd hp List.not_mem_nil

/-- **Completeness of `genFuncParts`.** From the signature of a well-typed function, it reaches
    the function when the flag generator reaches its recursion flag and the smaller generators
    reach its parts over the formals, the unshadowed ambient variables of `fctx` whose types are
    over the type arguments (`funcFctx`), the operators of `opsOver func.typeArgs octx` and the
    schemes of `pctx`. -/
theorem genFuncParts_complete (genRecursive : SPMF Bool) (fctx : FVarCtx) (octx : OpCtx)
    (depth : Nat) (pctx : PolyOpCtx) (dts : List (String × Nat)) (C : LContext CoreLParams)
    (ts : TypeScopes)
    (func : Function) (hwt : FuncWellTyped C ts func)
    (hRec : func.isRecursive ∈ SPMF.support genRecursive)
    (hBodyReach : ∀ b, func.body = some b →
      b ∈ SPMF.support (genLExpr (G := SPMF) (maxPolyArity := maxPolyArity)
          (funcFctx fctx func.inputs func.typeArgs)
        (opsOver func.typeArgs octx) pctx func.typeArgs [] depth func.output))
    (hPreLen : func.preconditions.length ≤ maxFuncClauses depth)
    (hPreReach : ∀ p ∈ func.preconditions, p.expr ∈ SPMF.support
      (genLExpr (G := SPMF) (maxPolyArity := maxPolyArity) (funcFctx fctx func.inputs func.typeArgs)
        (opsOver func.typeArgs octx) pctx func.typeArgs [] depth .bool))
    (hPreMd : ∀ p ∈ func.preconditions, p.md = genLoc)
    (hAxiomsLen : func.axioms.length ≤ maxFuncClauses depth)
    (hAxiomsReach : ∀ ax ∈ func.axioms, ax ∈ SPMF.support
      (genLExpr (G := SPMF) (maxPolyArity := maxPolyArity) (funcFctx fctx func.inputs func.typeArgs)
        (opsOver func.typeArgs octx) pctx func.typeArgs [] depth .bool))
    (hMeasureReach : ∀ m, func.measure = some m → m ∈ SPMF.support
      (genLExpr (G := SPMF) (maxPolyArity := maxPolyArity) (funcFctx fctx func.inputs func.typeArgs)
        (opsOver func.typeArgs octx) pctx func.typeArgs [] depth .int) ∨
      ∃ p ∈ datatypeFormals dts func.inputs, m = .read genLoc p.1 (some p.2))
    (hAttrLen : func.attr.size ≤ depth)
    (hAttrIdx : ∀ a ∈ func.attr.toList, ∀ i ∈ attrParamIdx a, i ≤ depth)
    (hAttrBase : ∀ a ∈ func.attr.toList, ∀ b, a = .monoCopyOf b →
      b ∈ SPMF.support (genIdentName (G := SPMF)))
    (hLemmasLen : func.lemmas.length ≤ depth)
    (hLemmasReach : ∀ s ∈ func.lemmas, s ∈ SPMF.support (genIdentName (G := SPMF))) :
    func ∈ SPMF.support (genFuncParts (G := SPMF) (maxPolyArity := maxPolyArity) genRecursive fctx
        octx depth pctx dts
      (funcStub func)) := by
  -- A bare-variable measure is a formal.
  have hon : ∀ m, func.measure = some m → measureOnFormal func.inputs m = true := by
    intro m hm
    have hty := hwt.measureTyped m hm
    unfold measureOnFormal
    split
    · obtain ⟨ty, hfind, _⟩ := hty
      exact keys_contains_iff_find?.mpr ⟨ty, hfind⟩
    · rfl
  simp only [genFuncParts, mem_support_bind_iff, mem_support_pure_iff]
  -- The witnesses are the parts of the function itself.
  refine ⟨func.body, ?_,
          func.preconditions, ?_,
          func.axioms, ?_,
          func.isRecursive, hRec,
          func.measure, ?_,
          func.attr.toList, ?_,
          func.lemmas, mem_support_genNameList_iff depth _ |>.mpr ⟨hLemmasLen, hLemmasReach⟩, ?_⟩
  · exact genOptExpr_complete _ _ func.typeArgs depth func.output func.body hBodyReach
  · exact genPreconditions_complete _ func.inputs func.typeArgs depth _
      func.preconditions hPreLen hPreReach hPreMd
  · rw [mem_support_listOfMaxLength_iff]
    exact ⟨hAxiomsLen, hAxiomsReach⟩
  · cases hr : func.isRecursive
    · rw [ite_eq_right (by simp), hwt.measureOnlyRecursive hr, mem_support_pure_iff]
    · rw [ite_eq_left rfl]
      refine genMeasure_complete dts _ _ func.typeArgs depth pctx func.inputs func.measure ?_
      intro m hm
      rcases hMeasureReach m hm with hreach | hdt
      · exact Or.inl ⟨hon m hm, hreach⟩
      · exact Or.inr hdt
  · rw [mem_support_listOfMaxLength_iff]
    refine ⟨by rw [Array.length_toList]; exact hAttrLen, fun a ha => ?_⟩
    exact genFuncAttr_complete depth a (hAttrIdx a ha) (hAttrBase a ha)
  · -- The generator marks no function as a constructor; `FuncWellTyped` rules one out.
    have hconstr := hwt.notConstr
    revert hconstr
    cases func
    rintro rfl
    rfl

/-- **Completeness of `genFunction`.** The support of `genFunction` holds each well-typed
    function whose formals `avoid` does not flag and whose parts the smaller generators reach.

    Every expression is reached over the formals and the ambient variables of `fctx` that no
    formal shadows and whose types are over the type arguments (`funcFctx`), with the operators of
    `opsOver func.typeArgs octx`. -/
theorem genFunction_complete (fctx : FVarCtx) (octx : OpCtx) (depth : Nat) (pctx : PolyOpCtx)
    (avoid : String → Bool) (dts : List (String × Nat))
    (C : LContext CoreLParams) (ts : TypeScopes)
    (func : Function)
    (hwt : FuncWellTyped C ts func)
    (hNameReach : func.name.name ∈ SPMF.support (genIdentName (G := SPMF)))
    (hTyArgsLen : func.typeArgs.length ≤ depth)
    (hTyArgsReach : ∀ s ∈ func.typeArgs, s ∈ SPMF.support (genIdentName (G := SPMF)))
    (hInputNamesLen : (func.inputs.keys.map (·.name)).length ≤ depth)
    (hInputNamesReach : ∀ s ∈ func.inputs.keys.map (·.name),
      s ∈ SPMF.support (genIdentName (G := SPMF)))
    (hInputTyReach : ∀ ty ∈ func.inputs.values,
      ty ∈ SPMF.support (genInputTy (G := SPMF) dts func.typeArgs depth))
    (hOutputReach : func.output ∈ SPMF.support (genLMonoTy (G := SPMF) func.typeArgs depth))
    (hBodyReach : ∀ b, func.body = some b →
      b ∈ SPMF.support (genLExpr (G := SPMF) (maxPolyArity := maxPolyArity)
          (funcFctx fctx func.inputs func.typeArgs)
        (opsOver func.typeArgs octx) pctx func.typeArgs [] depth func.output))
    (hPreLen : func.preconditions.length ≤ maxFuncClauses depth)
    (hPreReach : ∀ p ∈ func.preconditions, p.expr ∈ SPMF.support
      (genLExpr (G := SPMF) (maxPolyArity := maxPolyArity) (funcFctx fctx func.inputs func.typeArgs)
        (opsOver func.typeArgs octx) pctx func.typeArgs [] depth .bool))
    (hPreMd : ∀ p ∈ func.preconditions, p.md = genLoc)
    (hAxiomsLen : func.axioms.length ≤ maxFuncClauses depth)
    (hAxiomsReach : ∀ ax ∈ func.axioms, ax ∈ SPMF.support
      (genLExpr (G := SPMF) (maxPolyArity := maxPolyArity) (funcFctx fctx func.inputs func.typeArgs)
        (opsOver func.typeArgs octx) pctx func.typeArgs [] depth .bool))
    (hMeasureReach : ∀ m, func.measure = some m → m ∈ SPMF.support
      (genLExpr (G := SPMF) (maxPolyArity := maxPolyArity) (funcFctx fctx func.inputs func.typeArgs)
        (opsOver func.typeArgs octx) pctx func.typeArgs [] depth .int) ∨
      ∃ p ∈ datatypeFormals dts func.inputs, m = .read genLoc p.1 (some p.2))
    (hAttrLen : func.attr.size ≤ depth)
    (hAttrIdx : ∀ a ∈ func.attr.toList, ∀ i ∈ attrParamIdx a, i ≤ depth)
    (hAttrBase : ∀ a ∈ func.attr.toList, ∀ b, a = .monoCopyOf b →
      b ∈ SPMF.support (genIdentName (G := SPMF)))
    (hLemmasLen : func.lemmas.length ≤ depth)
    (hLemmasReach : ∀ s ∈ func.lemmas, s ∈ SPMF.support (genIdentName (G := SPMF)))
    (hAvoidInputs : ∀ x ∈ func.inputs.keys, avoid x.name = false) :
    func ∈ SPMF.support (genFunction (G := SPMF) (maxPolyArity := maxPolyArity) fctx octx depth
        pctx avoid dts) := by
  simp only [genFunction, mem_support_bind_iff]
  exact ⟨func.name.name, hNameReach, _,
    genFuncSig_complete depth avoid dts func hwt.typeArgsNodup hwt.inputsNodup
      hwt.typeArgsInSignature
      hTyArgsLen hTyArgsReach hInputNamesLen hInputNamesReach hInputTyReach hOutputReach
      hAvoidInputs,
    genFuncParts_complete genRareFlag fctx octx depth pctx dts C ts func hwt
      (mem_support_genRareFlag _) hBodyReach hPreLen hPreReach hPreMd hAxiomsLen hAxiomsReach
      hMeasureReach hAttrLen hAttrIdx hAttrBase hLemmasLen hLemmasReach⟩

end StrataGenerators.Function
