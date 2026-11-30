import Strata.Languages.Core.Typing.Props.NamesWFProps
import StrataGenerators.Typing.ContextEquiv

/-!
# Inversions of the typing of declarations

What a typing derivation for a list of declarations, or for one declaration of a given kind, says
about the declaration and the context after it, and how the typing and name rules join and split at
the concatenation of two lists.

These facts mention only the typing relations and `LContext`.
-/

namespace Core
namespace TypeSpec

open Lambda Imperative

/-- A typing derivation for two consecutive lists of declarations splits at the join, through
    the context after the first list. -/
theorem DeclsWellTyped.append_inv {P : Program} {ts : TypeScopes} :
    ∀ {xs ys : List Decl} {C C'' : LContext CoreLParams},
      DeclsWellTyped P C ts (xs ++ ys) C'' →
      ∃ C', DeclsWellTyped P C ts xs C' ∧ DeclsWellTyped P C' ts ys C''
  | [], _, _, _, h => ⟨_, .nil _ _, h⟩
  | _ :: xs, ys, _, _, .cons _ _ _ _ _ _ hd hrest => by
    obtain ⟨C₁, hxs, hys⟩ := DeclsWellTyped.append_inv (xs := xs) (ys := ys) hrest
    exact ⟨C₁, .cons _ _ _ _ _ _ hd hxs, hys⟩

/-- Typing derivations for two consecutive lists of declarations join. -/
theorem DeclsWellTyped.append {P : Program} {ts : TypeScopes} :
    ∀ {xs ys : List Decl} {C C₁ C₂ : LContext CoreLParams},
      DeclsWellTyped P C ts xs C₁ → DeclsWellTyped P C₁ ts ys C₂ →
      DeclsWellTyped P C ts (xs ++ ys) C₂
  | [], _, _, _, _, .nil _ _, h => h
  | _ :: _, _, _, _, _, .cons _ _ _ _ _ _ hd hrest, h =>
    .cons _ _ _ _ _ _ hd (DeclsWellTyped.append hrest h)

/-- The names of two consecutive lists of declarations are well formed when those of the first
    are, and those of the second are with the functions that the first introduces. -/
theorem declsNamesWF_append (P : Program) :
    ∀ (xs ys : List Decl) (fns : String → Prop),
      DeclsNamesWF P fns (xs ++ ys) ↔
        DeclsNamesWF P fns xs ∧ DeclsNamesWF P (xs.foldl (fun f d => d.extendScope f) fns) ys
  | [], ys, fns => by
    simp only [List.nil_append, DeclsNamesWF, List.foldl_nil, true_and]
  | d :: xs, ys, fns => by
    simp only [List.cons_append, DeclsNamesWF, List.foldl_cons, and_assoc]
    exact and_congr_right fun _ => declsNamesWF_append P xs ys (d.extendScope fns)

/-- A typing derivation for one procedure declaration gives the typing of the procedure and leaves
    the context unchanged. -/
theorem declsWellTyped_proc_inv {P : Program} {C C' : LContext CoreLParams} {p : Procedure}
    {md : MetaData Expression} (h : DeclsWellTyped P C [] [.proc p md] C') :
    ProcWellTyped P C [] p ∧ C' = C := by
  cases h with
  | cons _ _ _ _ _ _ hd hrest =>
    cases hd with
    | proc _ _ _ hp =>
      cases hrest with
      | nil => exact ⟨hp, rfl⟩

/-- The names of a statement list that are well formed with one predicate on function names are
    well formed with an equivalent predicate. -/
theorem statementsNamesWF_congr {P : Program} {fns fns' : String → Prop}
    (h : ∀ n, fns n ↔ fns' n) {ss : List Statement} (hss : StatementsNamesWF P fns ss) :
    StatementsNamesWF P fns' ss := by
  have heq : fns = fns' := funext fun n => propext (h n)
  rw [← heq]
  exact hss

/-- A typed statement leaves the function table of the context unchanged. -/
theorem statementWellTyped_functions {P : Program} {C C' : LContext CoreLParams}
    {ts ts' : TypeScopes} {L : List String} {st : Statement}
    (h : StatementWellTyped P C ts L st C' ts') : C'.functions = C.functions := by
  cases h with
  | typeDecl =>
    rename_i hadd _
    exact addKnownTypeWithError_functions_eq _ _ _ _ hadd
  | _ => rfl

/-- Extending a context by no function changes nothing. -/
theorem factoryExtendedBy_nil {agrees : LFunc CoreLParams → LFunc CoreLParams → Prop}
    (C : LContext CoreLParams) : FactoryExtendedBy agrees C C [] :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ hg => hg, fun _ hf => absurd hf List.not_mem_nil,
    fun _ hnm => Or.inl hnm⟩

/-- A typing derivation for one function declaration gives that the function is not recursive,
    is not named like a function of the context, is well typed there, and that the context after
    the declaration is the context extended by the function. -/
theorem declsWellTyped_func_inv {P : Program} {C C' : LContext CoreLParams} {f : Function}
    {md : MetaData Expression} (h : DeclsWellTyped P C [] [.func f md] C') :
    f.isRecursive = false ∧ f.name.name ∉ C.functions ∧ FuncWellTyped C [] f ∧
      FactoryExtendedBy (fun f g => g = f) C C' [f.toLFunc] := by
  cases h with
  | cons _ _ _ _ _ _ hd hrest =>
    cases hd with
    | func _ _ _ _ hrec hfresh hfw hext =>
      cases hrest with
      | nil =>
        have hnonrec : f.isRecursive = false := by
          simpa only [Bool.not_eq_true] using hrec
        exact ⟨hnonrec, hfresh, hfw, hext⟩

/-- The signature-only functions that the typing of a block of recursive functions adds to the
    context before it types the members. -/
def recStubs (fs : List Function) : List (LFunc CoreLParams) :=
  fs.map fun f =>
    { name := f.name, typeArgs := f.typeArgs, inputs := f.inputs, output := f.output }

/-- A typing derivation for one block of recursive functions gives a context that holds the
    signatures of the members, in which each member is well typed and recursive, that the block
    is not empty, its names are fresh and none of its members carries an `inline` attribute, and
    that the context after the block is the context extended by the members. -/
theorem declsWellTyped_recFuncBlock_inv {P : Program} {C C' : LContext CoreLParams}
    {fs : List Function} {md : MetaData Expression}
    (h : DeclsWellTyped P C [] [.recFuncBlock fs md] C') :
    ∃ Cstub : LContext CoreLParams, fs ≠ [] ∧ (∀ f ∈ fs, f.name.name ∉ C.functions) ∧
      (∀ f ∈ fs, ∀ a ∈ f.attr, a ≠ .inline) ∧
      FactoryExtendedBy (fun f g => g = f) C Cstub (recStubs fs) ∧
      FactoryExtendedBy (fun f g => g = f) C C' (fs.map (·.toLFunc)) ∧
      (∀ f ∈ fs, FuncWellTyped Cstub [] f) ∧ (∀ f ∈ fs, f.isRecursive = true) := by
  cases h with
  | cons _ _ _ _ _ _ hd hrest =>
    cases hd with
    | recFuncBlock Cstub _ _ _ _ stubs fullFuncs hne hfresh hnoinl hstubs hfull hextS hextF hfw
        hrec =>
      cases hrest with
      | nil =>
        subst hstubs
        subst hfull
        exact ⟨Cstub, hne, hfresh, hnoinl, hextS, hextF, hfw, hrec⟩

/-- A typing derivation for a list of function declarations gives that the context after them
    is the context extended by the functions in order, and that none has a name in the context
    before them. -/
theorem declsWellTyped_funcs_inv {P : Program} :
    ∀ {fs : List Function} {C C' : LContext CoreLParams},
      DeclsWellTyped P C [] (fs.map fun f => Decl.func f .empty) C' →
        FactoryExtendedBy (fun f g => g = f) C C' (fs.map (·.toLFunc)) ∧
          ∀ f ∈ fs, f.name.name ∉ C.functions
  | [], _, _, h => by
    cases h
    exact ⟨factoryExtendedBy_nil _, fun _ hf => absurd hf List.not_mem_nil⟩
  | f :: fs, _, _, h => by
    cases h with
    | cons _ _ _ _ _ _ hd hrest =>
      cases hd with
      | func _ _ _ _ _ hfresh _ hext =>
        obtain ⟨hext', hfresh'⟩ := declsWellTyped_funcs_inv hrest
        refine ⟨factoryExtendedBy_append hext hext', fun g hg hmem => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hfresh hmem
        · exact hfresh' g hg (hext.mem_old hmem)

/-- A typing derivation for one `distinct` declaration leaves the context unchanged. -/
theorem declsWellTyped_distinct_inv {P : Program} {C C' : LContext CoreLParams}
    {n : Expression.Ident} {es : List Expression.Expr} {md : MetaData Expression}
    (h : DeclsWellTyped P C [] [.distinct n es md] C') : C' = C := by
  cases h with
  | cons _ _ _ _ _ _ hd hrest =>
    cases hd
    cases hrest
    rfl

/-- A typing derivation for one `distinct` declaration gives that it has at least two elements. -/
theorem declsWellTyped_distinct_len {P : Program} {C C' : LContext CoreLParams}
    {n : Expression.Ident} {es : List Expression.Expr} {md : MetaData Expression}
    (h : DeclsWellTyped P C [] [.distinct n es md] C') : 2 ≤ es.length := by
  cases h with
  | cons _ _ _ _ _ _ hd hrest =>
    cases hd
    assumption

/-- A typing derivation for one axiom declaration gives the typing of its expression as a boolean
    without annotation type variables, and leaves the context unchanged. -/
theorem declsWellTyped_ax_inv {P : Program} {C C' : LContext CoreLParams} {a : Axiom}
    {md : MetaData Expression} (h : DeclsWellTyped P C [] [.ax a md] C') :
    ExprWellTyped C [] a.e .bool ∧ annotTyVars a.e = [] ∧ C' = C := by
  cases h with
  | cons _ _ _ _ _ _ hd hrest =>
    cases hd with
    | ax _ _ _ _ _ =>
      cases hrest with
      | nil => exact ⟨by assumption, by assumption, rfl⟩

/-- A typing derivation for one type alias declaration leaves the context unchanged. -/
theorem declsWellTyped_syn_inv {P : Program} {C C' : LContext CoreLParams} {ts : TypeSynonym}
    {md : MetaData Expression} (h : DeclsWellTyped P C [] [.type (.syn ts) md] C') : C' = C := by
  cases h with
  | cons _ _ _ _ _ _ hd hrest =>
    cases hd
    cases hrest
    rfl

/-- A typing derivation for one type alias declaration gives that the alias is well formed and
    that its body is a resolved type. -/
theorem declsWellTyped_syn_wf {P : Program} {C C' : LContext CoreLParams} {ts : TypeSynonym}
    {md : MetaData Expression} (h : DeclsWellTyped P C [] [.type (.syn ts) md] C') :
    TypeAlias.WF { name := ts.name, typeArgs := ts.typeArgs, type := ts.type } ∧
      ResolvedTyWF C TyVarAdmissibility.all ts.type := by
  cases h with
  | cons _ _ _ _ _ _ hd hrest =>
    cases hd
    rename_i hwf _ hres
    exact ⟨hwf, hres⟩

/-- A typing derivation for one abstract type declaration registers the type as a known type. -/
theorem declsWellTyped_con_inv {P : Program} {C C' : LContext CoreLParams} {tc : TypeConstructor}
    {md : MetaData Expression} (h : DeclsWellTyped P C [] [.type (.con tc) md] C') :
    C.addKnownTypeWithError { name := tc.name, metadata := tc.numargs } default = .ok C' := by
  cases h with
  | cons _ _ _ _ _ _ hd hrest =>
    cases hd
    cases hrest
    assumption

/-- A typing derivation for one datatype block declaration registers the block in the context. -/
theorem declsWellTyped_data_inv {P : Program} {C C' : LContext CoreLParams}
    {block : MutualDatatype Unit} {md : MetaData Expression}
    (h : DeclsWellTyped P C [] [.type (.data block) md] C') : C.addMutualBlock block = .ok C' := by
  cases h with
  | cons _ _ _ _ _ _ hd hrest =>
    cases hrest
    cases hd
    assumption

end TypeSpec
end Core
