module
public import Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.Identifiers
import all Strata.DL.Lambda.IdentifiersProps
import Std.Data.HashMap.Lemmas

/-!
# Lookups in the known-types table when types are registered

Facts about `Lambda.Identifiers` that its own module keeps private: after a successful
registration, a name has an arity in the table only if it had it before or it is the new name.
-/

namespace Lambda

/-- After a successful registration, a name found in the map with a value was found with that value
    before, or is the new name with its value. -/
public theorem Identifiers.addWithError_getElem?_inv {IDMeta : Type} {m m' : Identifiers IDMeta}
    {x : Identifier IDMeta} {f : Strata.Message} (h : m.addWithError x f = .ok m')
    {ref : String} {v : IDMeta} (hv : m'[ref]? = some v) :
    m[ref]? = some v ∨ (x.name = ref ∧ x.metadata = v) := by
  simp only [Identifiers.addWithError_ok_eq h, Std.HashMap.getElem?_insertIfNew] at hv
  split at hv
  · rename_i hcond
    simp only [beq_iff_eq, Option.some.injEq] at hcond hv
    exact Or.inr ⟨hcond.1, hv⟩
  · exact Or.inl hv

/-- After registering the datatypes of a block one by one, a name found in the table with an arity
    was found with it before, or is a datatype of the block with that many type parameters. -/
public theorem KnownTypes.foldlM_add_getElem?_inv {IDMeta : Type} :
    ∀ (block : List (LDatatype IDMeta)) {ks ks' : KnownTypes},
      block.foldlM (fun ks (d : LDatatype IDMeta) => ks.add d.toKnownType) ks = .ok ks' →
      ∀ {k : String} {n : Nat}, ks'[k]? = some n →
        ks[k]? = some n ∨ ∃ d ∈ block, d.name = k ∧ d.typeArgs.length = n
  | [], ks, ks', h, k, n, hk => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact Or.inl hk
  | d :: rest, ks, ks', h, k, n, hk => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · simp only [reduceCtorEq] at h
    · rename_i ks1 hks1
      rcases KnownTypes.foldlM_add_getElem?_inv rest h hk with hk1 | ⟨d', hmem, hdn⟩
      · rcases Identifiers.addWithError_getElem?_inv hks1 hk1 with hk0 | ⟨hname, hmeta⟩
        · exact Or.inl hk0
        · exact Or.inr ⟨d, List.mem_cons_self, hname, hmeta⟩
      · exact Or.inr ⟨d', List.mem_cons_of_mem _ hmem, hdn⟩

end Lambda
