import Strata.Languages.Core.Typing.Spec.TypingSpec
import Strata.Languages.Core.Typing.Props.FactoryRegistrationProps
import Strata.Languages.Core.Typing.Props.TypingSpecProps
import StrataGenerators.Typing.FactoryLookup

/-!
# Typing in lookup-equivalent contexts

Two typing contexts that find the same function under every name, and agree on every other field,
type the same declarations. The typing rules fix the context after a function declaration only up
to its lookups, not up to the order of the factory's array, so a context built by another route
(the generator's) is equivalent to the typing's context, not equal to it.

These facts mention only the typing relations and `LContext`.
-/

namespace Core
namespace TypeSpec

open Lambda Imperative

/-- The contexts `C` and `D` find the same function under every name, and every other field is
    equal. The factory's array order, which no lookup observes, may differ. -/
structure LookupEquiv (C D : LContext CoreLParams) : Prop where
  functions : ∀ nm : String, C.functions[nm]? = D.functions[nm]?
  datatypes : C.datatypes = D.datatypes
  knownTypes : C.knownTypes = D.knownTypes

/-- A context is lookup-equivalent to itself. -/
theorem LookupEquiv.refl (C : LContext CoreLParams) : LookupEquiv C C :=
  ⟨fun _ => rfl, rfl, rfl⟩

/-- Lookup equivalence is symmetric. -/
theorem LookupEquiv.symm {C D : LContext CoreLParams} (h : LookupEquiv C D) : LookupEquiv D C :=
  ⟨fun nm => (h.functions nm).symm, h.datatypes.symm, h.knownTypes.symm⟩

/-- Lookup equivalence is transitive. -/
theorem LookupEquiv.trans {C D E : LContext CoreLParams} (h₁ : LookupEquiv C D)
    (h₂ : LookupEquiv D E) : LookupEquiv C E :=
  ⟨fun nm => (h₁.functions nm).trans (h₂.functions nm), h₁.datatypes.trans h₂.datatypes,
    h₁.knownTypes.trans h₂.knownTypes⟩

/-- A name is in a factory exactly when it has an entry. -/
theorem mem_factory_iff_lookup {F : Lambda.Factory CoreLParams} {nm : String} :
    nm ∈ F ↔ ∃ g, F[nm]? = some g :=
  ⟨fun hmem => ⟨_, Lambda.Factory.getElem?_of_mem hmem⟩,
    fun ⟨_, hg⟩ => Lambda.Factory.getElem?_some_implies_mem hg⟩

/-- Lookup-equivalent contexts hold the same function names. -/
theorem LookupEquiv.mem_functions {C D : LContext CoreLParams} (h : LookupEquiv C D)
    (nm : String) : nm ∈ C.functions ↔ nm ∈ D.functions := by
  rw [mem_factory_iff_lookup, mem_factory_iff_lookup]
  simp only [h.functions nm]

/-- Extending two lookup-equivalent contexts by the same functions gives lookup-equivalent
    contexts. -/
theorem LookupEquiv.of_extended {C C' D D' : LContext CoreLParams}
    {fs : List (LFunc CoreLParams)} (h : LookupEquiv C D)
    (hC : FactoryExtendedBy (fun f g => g = f) C C' fs)
    (hD : FactoryExtendedBy (fun f g => g = f) D D' fs) : LookupEquiv C' D' := by
  refine ⟨?_, ?_, ?_⟩
  · intro nm
    by_cases hnew : nm ∈ fs.map (·.name.name)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hnew
      obtain ⟨g, hg, hgf⟩ := hC.contains_new f hf
      obtain ⟨g', hg', hgf'⟩ := hD.contains_new f hf
      rw [hg, hg', hgf, hgf']
    · have hold : ∀ {E E' : LContext CoreLParams},
          FactoryExtendedBy (fun f g => g = f) E E' fs → ∀ g,
          E'.functions[nm]? = some g → E.functions[nm]? = some g := by
        intro E E' hE g hg
        have hmem : nm ∈ E.functions :=
          (hE.no_other nm (Lambda.Factory.getElem?_some_implies_mem hg)).resolve_right hnew
        obtain ⟨g₀, hg₀⟩ := mem_factory_iff_lookup.mp hmem
        have hg₀' := hE.preserves_old nm g₀ hg₀
        rw [hg] at hg₀'
        rw [← Option.some.inj hg₀'] at hg₀
        exact hg₀
      cases hc : C'.functions[nm]? with
      | some g =>
        have hCg := hold hC g hc
        have hDg := hD.preserves_old nm g (by rw [← h.functions nm]; exact hCg)
        rw [hDg]
      | none =>
        cases hd : D'.functions[nm]? with
        | none => rfl
        | some g =>
          have hDg := hold hD g hd
          have hCg := hC.preserves_old nm g (by rw [h.functions nm]; exact hDg)
          rw [hc] at hCg
          exact absurd hCg (by simp only [reduceCtorEq, not_false_eq_true])
  · rw [hC.datatypes_eq, hD.datatypes_eq, h.datatypes]
  · rw [hC.knownTypes_eq, hD.knownTypes_eq, h.knownTypes]

/-- A known type that registers in a context also registers in every lookup-equivalent context,
    and the resulting contexts are lookup-equivalent. -/
theorem LookupEquiv.addKnownTypeWithError {C D D' : LContext CoreLParams} {k : KnownType}
    {msg : Strata.Message} (hCD : LookupEquiv C D) (h : D.addKnownTypeWithError k msg = .ok D') :
    ∃ C', C.addKnownTypeWithError k msg = .ok C' ∧ LookupEquiv C' D' := by
  simp only [LContext.addKnownTypeWithError, bind, Except.bind] at h ⊢
  rw [hCD.knownTypes]
  cases hk : D.knownTypes.addWithError k msg with
  | error e => rw [hk] at h; simp only [reduceCtorEq] at h
  | ok ks =>
    rw [hk] at h
    simp only [Except.ok.injEq] at h
    subst h
    exact ⟨_, rfl, hCD.functions, hCD.datatypes, rfl⟩

/-- A datatype block that registers in a context also registers in every lookup-equivalent
    context, and the resulting contexts are lookup-equivalent. -/
theorem LookupEquiv.addMutualBlock {C D D' : LContext CoreLParams} {block : MutualDatatype Unit}
    (hCD : LookupEquiv C D) (h : D.addMutualBlock block = .ok D') :
    ∃ C', C.addMutualBlock block = .ok C' ∧ LookupEquiv C' D' := by
  obtain ⟨hfresh, ds, fgen, fs, ks, hds, hfgen, hfs, hks, rfl⟩ :=
    LContext.addMutualBlock_ok_eq D D' block h
  obtain ⟨fsC, hfsC, hlookup⟩ := Lambda.Factory.addFactory_congr hCD.functions hfs
  refine ⟨{ C with datatypes := ds, functions := fsC, knownTypes := ks }, ?_,
    hlookup, rfl, rfl⟩
  simp only [LContext.addMutualBlock, bind, Except.bind] at h ⊢
  rw [hCD.knownTypes, hCD.datatypes]
  split at h
  · simp only [reduceCtorEq] at h
  · simp only [hds, hfgen, hfsC, hks]

/-- A type is well kinded in lookup-equivalent contexts alike. -/
theorem LookupEquiv.wellKindedTy {C D : LContext CoreLParams} (h : LookupEquiv C D)
    {ty : LMonoTy} (hty : C.WellKindedTy ty) : D.WellKindedTy ty := by
  simp only [LContext.WellKindedTy, ← h.knownTypes]
  exact hty

/-- The annotations of an expression agree with the function table of a context and the scopes
    when they agree with another context that finds the same functions. -/
theorem ScopesAnnotAgree.of_functions {C D : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} (h : ∀ nm : String, C.functions[nm]? = D.functions[nm]?)
    (hagree : ScopesAnnotAgree C ts e) : ScopesAnnotAgree D ts e := by
  refine ⟨hagree.fvarsDeclared, ?_, ?_⟩
  · intro o ty hmem
    simp only [← h]
    exact hagree.opsInstantiate o ty hmem
  · intro o hmem
    simp only [← h]
    exact hagree.opsKnown o hmem

/-- A well-typed expression stays well typed in a lookup-equivalent context. -/
theorem ExprWellTyped.transport {C D : LContext CoreLParams} {ts : TypeScopes}
    {e : Expression.Expr} {mty : LMonoTy} (h : LookupEquiv C D)
    (he : ExprWellTyped C ts e mty) : ExprWellTyped D ts e mty := by
  obtain ⟨hty, hbinder, hagree⟩ := he
  refine ⟨hty, ?_, ScopesAnnotAgree.of_functions h.functions hagree⟩
  simp only [BinderAnnotsKnown, ← h.knownTypes]
  exact hbinder

/-- A well-typed imperative command stays well typed in a lookup-equivalent context. -/
theorem CmdWellTyped.transport {C D : LContext CoreLParams} {ts ts' : TypeScopes}
    {c : Cmd Expression} (h : LookupEquiv C D) (hc : CmdWellTyped C ts c ts') :
    CmdWellTyped D ts c ts' := by
  cases hc
  · rename_i hfind hfree hxty hwk he heq
    exact .init_det _ _ _ _ _ _ _ hfind hfree hxty (h.wellKindedTy hwk)
      (ExprWellTyped.transport h he) heq
  · rename_i hfind hxty hwk heq
    exact .init_nondet _ _ _ _ _ _ hfind hxty (h.wellKindedTy hwk) heq
  · rename_i hfind he heq
    exact .set_det _ _ _ _ _ _ hfind (ExprWellTyped.transport h he) heq
  · rename_i hfind heq
    exact .set_nondet _ _ _ _ _ hfind heq
  · rename_i he heq
    exact .assert _ _ _ _ _ (ExprWellTyped.transport h he) heq
  · rename_i he heq
    exact .assume _ _ _ _ _ (ExprWellTyped.transport h he) heq
  · rename_i he heq
    exact .cover _ _ _ _ _ (ExprWellTyped.transport h he) heq

/-- A well-typed extended command stays well typed in a lookup-equivalent context. -/
theorem CmdExtWellTyped.transport {P : Program} {C D : LContext CoreLParams}
    {ts ts' : TypeScopes} {c : Command} (h : LookupEquiv C D)
    (hc : CmdExtWellTyped C P ts c ts') : CmdExtWellTyped D P ts c ts' := by
  cases hc
  · rename_i hcmd
    exact .cmd _ _ _ (CmdWellTyped.transport h hcmd)
  · rename_i hfind hwf hlhs hins houts htyArgs hwk heq
    refine .call _ _ _ _ _ _ _ _ hfind hwf hlhs ?_ houts htyArgs ?_ heq
    · intro i hi hj
      have hin := hins i hi hj
      revert hin
      split
      · exact id
      · exact ExprWellTyped.transport h
    · intro tys htys ty hty
      exact h.wellKindedTy (hwk tys htys ty hty)

/-- A type that is well formed under the resolved judgment in a context is well formed in every
    lookup-equivalent context. -/
theorem LookupEquiv.resolvedTyWF {C D : LContext CoreLParams} (h : LookupEquiv C D)
    {admissible : TyVarAdmissibility} {ty : LMonoTy} (hty : ResolvedTyWF C admissible ty) :
    ResolvedTyWF D admissible ty := by
  have hk : ∀ k, C.knownTypes.contains k = true → D.knownTypes.contains k = true := by
    intro k hc
    rw [← h.knownTypes]
    exact hc
  exact ResolvedTyWF.of_knownTypes_contains hk hty

mutual

/-- A well-typed statement stays well typed in a lookup-equivalent context, and the contexts
    after it are lookup-equivalent. -/
theorem StatementWellTyped.transport {P : Program} :
    ∀ {C C' D : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String} {s : Statement},
      LookupEquiv C D → StatementWellTyped P C ts L s C' ts' →
      ∃ D', LookupEquiv C' D' ∧ StatementWellTyped P D ts L s D' ts'
  | _, _, _, _, _, _, _, h, .cmd _ _ _ _ _ hc =>
    ⟨_, h, .cmd _ _ _ _ _ (CmdExtWellTyped.transport h hc)⟩
  | _, _, _, _, _, _, _, h, .block _ _ _ _ _ _ _ _ _ hlabel hbody heq => by
    obtain ⟨_, -, hbodyD⟩ := StatementsWellTyped.transport h hbody
    exact ⟨_, h, .block _ _ _ _ _ _ _ _ _ hlabel hbodyD heq⟩
  | _, _, _, _, _, _, _, h, .ite_det _ _ _ _ _ _ _ _ _ _ _ _ hcond hthen helse heq => by
    obtain ⟨_, -, hthenD⟩ := StatementsWellTyped.transport h hthen
    obtain ⟨_, -, helseD⟩ := StatementsWellTyped.transport h helse
    exact ⟨_, h, .ite_det _ _ _ _ _ _ _ _ _ _ _ _ (ExprWellTyped.transport h hcond) hthenD
      helseD heq⟩
  | _, _, _, _, _, _, _, h, .ite_nondet _ _ _ _ _ _ _ _ _ _ _ hthen helse heq => by
    obtain ⟨_, -, hthenD⟩ := StatementsWellTyped.transport h hthen
    obtain ⟨_, -, helseD⟩ := StatementsWellTyped.transport h helse
    exact ⟨_, h, .ite_nondet _ _ _ _ _ _ _ _ _ _ _ hthenD helseD heq⟩
  | _, _, _, _, _, _, _, h, .loop _ _ _ _ _ _ _ _ _ _ _ hguard hmeasure hinv hbody heq => by
    obtain ⟨_, -, hbodyD⟩ := StatementsWellTyped.transport h hbody
    exact ⟨_, h,
      .loop _ _ _ _ _ _ _ _ _ _ _
        (fun g hg => ExprWellTyped.transport h (hguard g hg))
        (fun m hm => ExprWellTyped.transport h (hmeasure m hm))
        (fun p hp => ExprWellTyped.transport h (hinv p hp)) hbodyD heq⟩
  | _, _, _, _, _, _, _, h, .exit _ _ _ _ _ _ hlabel heq => ⟨_, h, .exit _ _ _ _ _ _ hlabel heq⟩
  | _, _, _, _, _, _, _, h, .typeDecl _ _ _ _ _ _ _ hnames hadd heq => by
    obtain ⟨_, hDadd, hD'⟩ := LookupEquiv.addKnownTypeWithError h.symm hadd
    exact ⟨_, hD'.symm, .typeDecl _ _ _ _ _ _ _ hnames hDadd heq⟩

/-- A well-typed statement list stays well typed in a lookup-equivalent context, and the
    contexts after it are lookup-equivalent. -/
theorem StatementsWellTyped.transport {P : Program} :
    ∀ {C C' D : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String}
      {ss : List Statement}, LookupEquiv C D → StatementsWellTyped P C ts L ss C' ts' →
      ∃ D', LookupEquiv C' D' ∧ StatementsWellTyped P D ts L ss D' ts'
  | _, _, _, _, _, _, _, h, .nil _ _ _ _ heq => ⟨_, h, .nil _ _ _ _ heq⟩
  | _, _, _, _, _, _, _, h, .cons _ _ _ _ _ _ _ _ _ hfirst hrest => by
    obtain ⟨_, hD₁, hfirstD⟩ := StatementWellTyped.transport h hfirst
    obtain ⟨_, hD₂, hrestD⟩ := StatementsWellTyped.transport hD₁ hrest
    exact ⟨_, hD₂, .cons _ _ _ _ _ _ _ _ _ hfirstD hrestD⟩

end

/-- A well-typed procedure body stays well typed in a lookup-equivalent context. -/
theorem ProcBodyWellTyped.transport {P : Program} {C D : LContext CoreLParams} {ts : TypeScopes}
    {body : Procedure.Body} (h : LookupEquiv C D) (hb : ProcBodyWellTyped P C ts body) :
    ProcBodyWellTyped P D ts body := by
  cases hb
  · rename_i hss
    obtain ⟨D', -, hssD⟩ := StatementsWellTyped.transport h hss
    exact .structured _ _ _ _ hssD
  · rename_i hcfg
    exact .cfg _ _ _ _ (hcfg.map (fun _ _ _ _ _ _ _ hc => CmdExtWellTyped.transport h hc)
      (fun _ _ he => ExprWellTyped.transport h he))
  · exact .abstract

/-- A procedure that is well typed in a context is well typed in every lookup-equivalent
    context, with the same variable scopes. -/
theorem ProcWellTyped.transport {P : Program} {C D : LContext CoreLParams} {ts : TypeScopes}
    {proc : Procedure} (h : LookupEquiv C D) (hp : ProcWellTyped P C ts proc) :
    ProcWellTyped P D ts proc where
  inputsNodup := hp.inputsNodup
  outputsNodup := hp.outputsNodup
  oldNamesFresh := hp.oldNamesFresh
  typeArgsNodup := hp.typeArgsNodup
  noUndeclaredVars := hp.noUndeclaredVars
  annotTyVarsBound := hp.annotTyVarsBound
  signatureWellKinded := fun ty hty => h.wellKindedTy (hp.signatureWellKinded ty hty)
  modRights := hp.modRights
  inoutTypesEqual := hp.inoutTypesEqual
  preconditionsTyped := fun c hc => ExprWellTyped.transport h (hp.preconditionsTyped c hc)
  postconditionsTyped := fun c hc => ExprWellTyped.transport h (hp.postconditionsTyped c hc)
  bodyTyped := ProcBodyWellTyped.transport h hp.bodyTyped

/-- A function that is well typed in a context is well typed in every lookup-equivalent
    context, with the same variable scopes. -/
theorem FuncWellTyped.transport {C D : LContext CoreLParams} {ts : TypeScopes}
    {func : Function} (h : LookupEquiv C D) (hf : FuncWellTyped C ts func) :
    FuncWellTyped D ts func where
  inputsNodup := hf.inputsNodup
  typeArgsNodup := hf.typeArgsNodup
  noUndeclaredVars := hf.noUndeclaredVars
  typeArgsInSignature := hf.typeArgsInSignature
  signatureWellKinded := fun ty hty => h.wellKindedTy (hf.signatureWellKinded ty hty)
  bodyTyped := fun body hb => ExprWellTyped.transport h (hf.bodyTyped body hb)
  measureOnlyRecursive := hf.measureOnlyRecursive
  measureTyped := by
    intro m hm
    have hmeasure := hf.measureTyped m hm
    revert hmeasure
    split
    · rintro ⟨ty, hfind, hor⟩
      refine ⟨ty, hfind, ?_⟩
      rcases hor with hint | ⟨n, args, hty, hget, hexpr⟩
      · exact Or.inl (ExprWellTyped.transport h hint)
      · refine Or.inr ⟨n, args, hty, ?_, ExprWellTyped.transport h hexpr⟩
        rw [← h.datatypes]
        exact hget
    · exact ExprWellTyped.transport h
  preconditionsTyped := fun p hp => ExprWellTyped.transport h (hf.preconditionsTyped p hp)
  axiomsTyped := fun ax hax => ExprWellTyped.transport h (hf.axiomsTyped ax hax)
  annotsScoped := hf.annotsScoped
  constrNoBody := hf.constrNoBody

/-- Extending a context by some functions can be done in every lookup-equivalent context, and
    the two extended contexts are lookup-equivalent. -/
theorem LookupEquiv.exists_extended {C C' D : LContext CoreLParams}
    {fs : List (LFunc CoreLParams)} (h : LookupEquiv C D)
    (hC : FactoryExtendedBy (fun f g => g = f) C C' fs) :
    ∃ D', FactoryExtendedBy (fun f g => g = f) D D' fs ∧ LookupEquiv C' D' := by
  let D' : LContext CoreLParams :=
    { D with functions := fs.foldl Lambda.Factory.pushIfNew D.functions }
  have hlookup : ∀ n : String, D'.functions[n]? = (D.functions[n]?).or
      (fs.find? (fun f => f.name.name == n)) :=
    fun n => Lambda.Factory.getElem?_foldl_pushIfNew_eq fs D.functions n
  have hext : FactoryExtendedBy (fun f g => g = f) D D' fs := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro nm g hg
      rw [hlookup nm, hg]
      rfl
    · intro f hf
      obtain ⟨g, hg, hgf⟩ := hC.contains_new f hf
      refine ⟨f, ?_, rfl⟩
      rw [hlookup]
      cases hD : D.functions[f.name.name]? with
      | some g₀ =>
        have hCg₀ : C.functions[f.name.name]? = some g₀ := by rw [h.functions, hD]
        have hg₀ := hC.preserves_old _ _ hCg₀
        rw [hg] at hg₀
        rw [← hgf, Option.some.inj hg₀]
        rfl
      | none =>
        cases hfind : fs.find? (fun f' => f'.name.name == f.name.name) with
        | none =>
          have hnone := List.find?_eq_none.mp hfind f hf
          simp only [beq_self_eq_true, not_true_eq_false] at hnone
        | some f' =>
          have hf'mem := List.mem_of_find?_eq_some hfind
          have hf'name : f'.name.name = f.name.name := by
            have hbeq := List.find?_some hfind
            simpa only [beq_iff_eq] using hbeq
          obtain ⟨g', hg', hgf'⟩ := hC.contains_new f' hf'mem
          rw [hf'name, hg] at hg'
          rw [← Option.some.inj hg', hgf] at hgf'
          simp only [Option.none_or, hgf']
    · intro nm hnm
      obtain ⟨g, hg⟩ := mem_factory_iff_lookup.mp hnm
      rw [hlookup nm] at hg
      cases hD : D.functions[nm]? with
      | some g₀ => exact Or.inl (mem_factory_iff_lookup.mpr ⟨g₀, hD⟩)
      | none =>
        rw [hD] at hg
        have hfind : (fs.find? (fun f => f.name.name == nm)).isSome := by
          cases hf : fs.find? (fun f => f.name.name == nm) with
          | none => rw [hf] at hg; simp only [Option.none_or, reduceCtorEq] at hg
          | some f' => rfl
        obtain ⟨f', hf'⟩ := Option.isSome_iff_exists.mp hfind
        have hname : f'.name.name = nm := by
          have hbeq := List.find?_some hf'
          simpa only [beq_iff_eq] using hbeq
        exact Or.inr (List.mem_map.mpr ⟨f', List.mem_of_find?_eq_some hf', hname⟩)
  exact ⟨D', hext, h.of_extended hC hext⟩

/-- A declaration that is well typed in a context is well typed in every lookup-equivalent
    context, and the contexts after it are lookup-equivalent. -/
theorem DeclWellTyped.transport {P : Program} {C C' D : LContext CoreLParams} {ts : TypeScopes}
    {d : Decl} (h : LookupEquiv C D) (hd : DeclWellTyped P C ts d C') :
    ∃ D', LookupEquiv C' D' ∧ DeclWellTyped P D ts d D' := by
  cases hd
  · rename_i hadd
    obtain ⟨_, hDadd, hD'⟩ := LookupEquiv.addKnownTypeWithError h.symm hadd
    exact ⟨_, hD'.symm, .type_con _ _ _ _ _ hDadd⟩
  · rename_i hwf hnew hres
    refine ⟨D, h, .type_syn _ _ _ _ hwf ?_ (h.resolvedTyWF hres)⟩
    simp only [← h.knownTypes]
    exact hnew
  · rename_i hadd
    obtain ⟨_, hDadd, hD'⟩ := LookupEquiv.addMutualBlock h.symm hadd
    exact ⟨_, hD'.symm, .type_data _ _ _ _ _ hDadd⟩
  · exact ⟨D, h, .ax _ _ _ _ (ExprWellTyped.transport h (by assumption)) (by assumption)⟩
  · exact ⟨D, h, .lemma _ _ _ _ (ExprWellTyped.transport h (by assumption)) (by assumption)
      (by assumption)⟩
  · obtain ⟨mty, hmty⟩ := ‹∃ mty, ∀ e ∈ _, ExprWellTyped C ts e mty›
    exact ⟨D, h, .distinct _ _ _ _ _
      ⟨mty, fun e he => ExprWellTyped.transport h (hmty e he)⟩ (by assumption)⟩
  · rename_i hproc
    exact ⟨D, h, .proc _ _ _ _ (ProcWellTyped.transport h hproc)⟩
  · rename_i hrec hfresh hfunc hext
    obtain ⟨D', hDext, hD'⟩ := h.exists_extended hext
    refine ⟨D', hD', .func _ _ _ _ _ hrec ?_ (FuncWellTyped.transport h hfunc) hDext⟩
    rw [← h.mem_functions]
    exact hfresh
  · rename_i hne hfresh hinline hstubs hfull hextStub hrecs hfuncs hext
    obtain ⟨Dstub, hDstub, hstubEquiv⟩ := h.exists_extended hextStub
    obtain ⟨D', hDext, hD'⟩ := h.exists_extended hext
    refine ⟨D', hD', .recFuncBlock _ _ _ _ _ _ _ _ hne ?_ hinline hstubs hfull hDstub hDext
      ?_ hrecs⟩
    · intro f hf
      rw [← h.mem_functions]
      exact hfresh f hf
    · intro f hf
      exact FuncWellTyped.transport hstubEquiv (hfuncs f hf)

/-- A list of declarations that is well typed in a context is well typed in every
    lookup-equivalent context, and the contexts after it are lookup-equivalent. -/
theorem DeclsWellTyped.transport {P : Program} {ts : TypeScopes} :
    ∀ {ds : List Decl} {C C' D : LContext CoreLParams}, LookupEquiv C D →
      DeclsWellTyped P C ts ds C' → ∃ D', LookupEquiv C' D' ∧ DeclsWellTyped P D ts ds D'
  | [], _, _, _, h, .nil _ _ => ⟨_, h, .nil _ _⟩
  | _ :: _, _, _, _, h, .cons _ _ _ _ _ _ hd hrest => by
    obtain ⟨D₁, hD₁, hdD⟩ := DeclWellTyped.transport h hd
    obtain ⟨D₂, hD₂, hrestD⟩ := DeclsWellTyped.transport hD₁ hrest
    exact ⟨D₂, hD₂, .cons _ _ _ _ _ _ hdD hrestD⟩

end TypeSpec
end Core
