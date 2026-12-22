import StrataGenerators.ProgramGen.CompleteEventually
import StrataGenerators.ProgramGen.ProcSigThread
import StrataGenerators.ProgramGen.Sound
import StrataGenerators.DatatypeGenProofs
import StrataGenerators.DatatypeGenVocab
import StrataGenerators.HasTypeAGen
import StrataGenerators.HasTypeAGenOpsConsistent
import StrataGenerators.FunctionHasTypeAGen
import StrataGenerators.FunctionHasTypeAGen.Complete
import StrataGenerators.ProcedureHasTypeAGen
import StrataGenerators.Typing.ContextEquiv
import StrataGenerators.Typing.FactoryLookup
import StrataGenerators.Typing.AddMutualBlock
import StrataGenerators.Typing.AddKnownType
import StrataGenerators.Typing.DeclKnownTypes
import StrataGenerators.Typing.DeclFunctions
import StrataGenerators.Typing.DeclInversions
import Strata.Languages.Core.Typing.Props.TypingSpecProps

/-!
# End-to-end completeness of the whole-program generator

`genProgram_complete` says that every well-typed program with well-formed declared names, inside
the generator's scope with `Bounds.allBodyPolyOps` on (`InGeneratorScopeAt true`), is reachable by
`genProgram` for some number of declarations and some bounds, at every arity cap from
`polyArityBound P` (the most arguments of a polymorphic function the program uses) on.
`genProgram_complete_default` says the same at the default flags of `Bounds`, for a program in
`InGeneratorScope` (the scope with `allBodyPolyOps` off) that calls no eliminator.
`InGeneratorScopeAt` gathers the limits of the generator, one field for the program as a whole and
one per kind of declaration or term. A limit can be relaxed by extending the generator and its
completeness lemmas.

Properties that follow from the typing (`ProgramWellTyped`, `ProgramNamesWF`) are not fields. The
proof derives them.
-/

open Lambda RandomChoice Core Core.TypeSpec Imperative
open StrataGenerators StrataGenerators.Procedure
open StrataGenerators.Stmt.SpecComplete
  (InGenShape InGenShapeList WritesOkList AlphabetOkEList ExprOkEList)
open DatatypeGen


namespace ProgramGen

variable {elim allBody : Bool} {maxPolyArity : Nat}

/-! ## Helper predicates -/

/-- A name the generator can draw: a legal identifier, not a keyword, with no reserved prefix. -/
def NameInAlphabet (n : String) : Prop :=
  n ∈ SPMF.support (genIdentName (G := SPMF)) ∧ isAllowedName n = true

/-- A monotype that `genLMonoTy` draws over the type variables `tvars`: a base type, a type
    variable of `tvars`, or an arrow, map or sequence of such types. -/
def SimpleTy (tvars : List TyIdentifier) (ty : LMonoTy) : Prop :=
  ∃ m, ty ∈ SPMF.support (genLMonoTy (G := SPMF) tvars m)

/-- The type of a function formal: a simple type, or a datatype from `dts` (name and arity)
    applied to as many simple types as its arity. -/
def FormalTy (dts : List (String × Nat)) (tvars : List TyIdentifier) (ty : LMonoTy) : Prop :=
  SimpleTy tvars ty ∨
    ∃ n args, ty = .tcons n args ∧ (n, args.length) ∈ dts ∧ ∀ a ∈ args, SimpleTy tvars a

/-- A generated expression over the type variables `tvars`: binders are unnamed, annotations are
    simple, and every node carries the generator's metadata. -/
def ExprShaped (tvars : List TyIdentifier) (e : Expression.Expr) : Prop :=
  emptyNames e ∧ ∃ n, AllTypesSimple tvars n [] e

/-- No type constructor named `bitvec` is applied to an argument. -/
def NoBitvecApplied (ty : LMonoTy) : Prop :=
  ∀ k ∈ getTypeConsArities ty, k.1 = "bitvec" → k.2 = 0

/-- The type annotations of an expression: those of operators, free variables and binders. -/
def exprAnnots : Expression.Expr → List LMonoTy
  | .const _ _ => []
  | .bvar _ _ => []
  | .op _ _ ty => ty.toList
  | .read _ _ ty => ty.toList
  | .abs _ _ ty e => ty.toList ++ exprAnnots e
  | .quant _ _ _ ty tr e => ty.toList ++ exprAnnots tr ++ exprAnnots e
  | .app _ f a => exprAnnots f ++ exprAnnots a
  | .ite _ c t e => exprAnnots c ++ exprAnnots t ++ exprAnnots e
  | .eq _ a b => exprAnnots a ++ exprAnnots b

/-- The head operator and the number of arguments of an application spine. -/
def exprSpine : Expression.Expr → Option String × Nat
  | .app _ f _ => ((exprSpine f).1, (exprSpine f).2 + 1)
  | .op _ o _ => (some o.name, 0)
  | _ => (none, 0)

/-- The type annotation of the head operator of an application spine, when the head is an
    operator. -/
def exprSpineAnnot : Expression.Expr → Option LMonoTy
  | .app _ f _ => exprSpineAnnot f
  | .op _ _ ty => ty
  | _ => none

/-- The predicate `p` holds of every subexpression of `e`, including `e`. -/
def exprAllSub (p : Expression.Expr → Prop) : Expression.Expr → Prop
  | e@(.const _ _) => p e
  | e@(.bvar _ _) => p e
  | e@(.op _ _ _) => p e
  | e@(.read _ _ _) => p e
  | e@(.abs _ _ _ b) => p e ∧ exprAllSub p b
  | e@(.quant _ _ _ _ tr b) => p e ∧ exprAllSub p tr ∧ exprAllSub p b
  | e@(.app _ f a) => p e ∧ exprAllSub p f ∧ exprAllSub p a
  | e@(.ite _ c t f) => p e ∧ exprAllSub p c ∧ exprAllSub p t ∧ exprAllSub p f
  | e@(.eq _ a b) => p e ∧ exprAllSub p a ∧ exprAllSub p b

/-- A predicate that follows from another at every subexpression holds of every subexpression. -/
theorem exprAllSub_mono {p q : Expression.Expr → Prop} (h : ∀ s, p s → q s) :
    ∀ e, exprAllSub p e → exprAllSub q e
  | .const _ _, hp => h _ hp
  | .bvar _ _, hp => h _ hp
  | .op _ _ _, hp => h _ hp
  | .read _ _ _, hp => h _ hp
  | .abs _ _ _ b, ⟨hp, hb⟩ => ⟨h _ hp, exprAllSub_mono h b hb⟩
  | .quant _ _ _ _ tr b, ⟨hp, htr, hb⟩ =>
    ⟨h _ hp, exprAllSub_mono h tr htr, exprAllSub_mono h b hb⟩
  | .app _ f a, ⟨hp, hf, ha⟩ => ⟨h _ hp, exprAllSub_mono h f hf, exprAllSub_mono h a ha⟩
  | .ite _ c t f, ⟨hp, hc, ht, hf⟩ =>
    ⟨h _ hp, exprAllSub_mono h c hc, exprAllSub_mono h t ht, exprAllSub_mono h f hf⟩
  | .eq _ a b, ⟨hp, ha, hb⟩ => ⟨h _ hp, exprAllSub_mono h a ha, exprAllSub_mono h b hb⟩

/-- A predicate that holds of every expression holds of every subexpression. -/
theorem exprAllSub_of_forall {p : Expression.Expr → Prop} (h : ∀ s, p s) :
    ∀ e, exprAllSub p e
  | .const _ _ => h _
  | .bvar _ _ => h _
  | .op _ _ _ => h _
  | .read _ _ _ => h _
  | .abs _ _ _ b => ⟨h _, exprAllSub_of_forall h b⟩
  | .quant _ _ _ _ tr b => ⟨h _, exprAllSub_of_forall h tr, exprAllSub_of_forall h b⟩
  | .app _ f a => ⟨h _, exprAllSub_of_forall h f, exprAllSub_of_forall h a⟩
  | .ite _ c t f =>
    ⟨h _, exprAllSub_of_forall h c, exprAllSub_of_forall h t, exprAllSub_of_forall h f⟩
  | .eq _ a b => ⟨h _, exprAllSub_of_forall h a, exprAllSub_of_forall h b⟩

/-- The expressions that sit directly in a statement, not in a nested statement. -/
def stmtExprs : Statement → List Expression.Expr
  | .cmd (.cmd (.init _ _ (.det e) _)) => [e]
  | .cmd (.cmd (.set _ (.det e) _)) => [e]
  | .cmd (.cmd (.assert _ e _)) => [e]
  | .cmd (.cmd (.assume _ e _)) => [e]
  | .cmd (.cmd (.cover _ e _)) => [e]
  | .cmd (.call _ _ args _) => CallArg.getInputExprs args
  | .ite (.det c) _ _ _ => [c]
  | .loop g m invs _ _ =>
    (match g with | .det e => [e] | .nondet => []) ++ m.toList ++ invs.map Prod.snd
  | _ => []

/-- The expressions that a statement draws by value: those of `stmtExprs`, except that a call
    contributes only its by-value input arguments, not the variables of its in-out arguments. -/
def stmtValueExprs : Statement → List Expression.Expr
  | .cmd (.call _ _ args _) => args.filterMap fun | .inArg e => some e | _ => none
  | s => stmtExprs s

/-- An expression that a statement draws by value is one of its expressions. -/
theorem mem_stmtExprs_of_value {s : Statement} {e : Expression.Expr}
    (h : e ∈ stmtValueExprs s) : e ∈ stmtExprs s := by
  cases s with
  | cmd c =>
    cases c with
    | cmd c' => exact h
    | call nm tys args md =>
      simp only [stmtValueExprs, List.mem_filterMap] at h
      obtain ⟨a, ha, hae⟩ := h
      simp only [stmtExprs, Imperative.Calls.getInputExprs, List.mem_filterMap]
      cases a with
      | inArg e' =>
        simp only [Option.some.injEq] at hae
        exact ⟨.inArg e', ha, by rw [hae]⟩
      | inoutArg _ => exact absurd hae (by simp)
      | outArg _ => exact absurd hae (by simp)
  | _ => exact h

mutual
/-- The predicate `p` holds of a statement and of every statement nested in it. -/
def Statement.AllSub (p : Statement → Prop) : Statement → Prop
  | s@(.cmd _) => p s
  | s@(.block _ b _) => p s ∧ Statements.AllSub p b
  | s@(.ite _ t e _) => p s ∧ Statements.AllSub p t ∧ Statements.AllSub p e
  | s@(.loop _ _ _ b _) => p s ∧ Statements.AllSub p b
  | s@(.exit _ _) => p s
/-- The predicate `p` holds of every statement of a list and of every statement nested in them. -/
def Statements.AllSub (p : Statement → Prop) : List Statement → Prop
  | [] => True
  | s :: ss => Statement.AllSub p s ∧ Statements.AllSub p ss
end

mutual
/-- If `p` implies `q` on every statement, then `p` holding of a statement and its nested
    statements gives `q` holding of them. -/
theorem Statement.AllSub.mono {p q : Statement → Prop} (h : ∀ s, p s → q s) :
    ∀ s : Statement, Statement.AllSub p s → Statement.AllSub q s
  | .cmd _, hs => h _ hs
  | .block _ b _, hs => ⟨h _ hs.1, Statements.AllSub.mono h b hs.2⟩
  | .ite _ t e _, hs => ⟨h _ hs.1, Statements.AllSub.mono h t hs.2.1,
      Statements.AllSub.mono h e hs.2.2⟩
  | .loop _ _ _ b _, hs => ⟨h _ hs.1, Statements.AllSub.mono h b hs.2⟩
  | .exit _ _, hs => h _ hs
/-- If `p` implies `q` on every statement, then `p` holding of a list of statements and their
    nested statements gives `q` holding of them. -/
theorem Statements.AllSub.mono {p q : Statement → Prop} (h : ∀ s, p s → q s) :
    ∀ ss : List Statement, Statements.AllSub p ss → Statements.AllSub q ss
  | [], hs => hs
  | s :: ss, hs => ⟨Statement.AllSub.mono h s hs.1, Statements.AllSub.mono h ss hs.2⟩
end

mutual
/-- If `p` and `q` hold of every statement and nested statement, so does `p ∧ q`. -/
theorem Statement.AllSub.and {p q : Statement → Prop} :
    ∀ s : Statement, Statement.AllSub p s → Statement.AllSub q s →
      Statement.AllSub (fun t => p t ∧ q t) s
  | .cmd _, hp, hq => ⟨hp, hq⟩
  | .block _ b _, hp, hq => ⟨⟨hp.1, hq.1⟩, Statements.AllSub.and b hp.2 hq.2⟩
  | .ite _ t e _, hp, hq =>
    ⟨⟨hp.1, hq.1⟩, Statements.AllSub.and t hp.2.1 hq.2.1, Statements.AllSub.and e hp.2.2 hq.2.2⟩
  | .loop _ _ _ b _, hp, hq => ⟨⟨hp.1, hq.1⟩, Statements.AllSub.and b hp.2 hq.2⟩
  | .exit _ _, hp, hq => ⟨hp, hq⟩

/-- If `p` and `q` hold of every statement of a list and of the statements nested in them, so
    does `p ∧ q`. -/
theorem Statements.AllSub.and {p q : Statement → Prop} :
    ∀ ss : List Statement, Statements.AllSub p ss → Statements.AllSub q ss →
      Statements.AllSub (fun t => p t ∧ q t) ss
  | [], _, _ => trivial
  | s :: ss, hp, hq =>
    ⟨Statement.AllSub.and s hp.1 hq.1, Statements.AllSub.and ss hp.2 hq.2⟩
end

mutual
/-- A predicate that holds of every statement holds of a statement and every statement nested in
    it. -/
theorem Statement.AllSub.of_forall {p : Statement → Prop} (h : ∀ s, p s) :
    ∀ s : Statement, Statement.AllSub p s
  | .cmd _ => h _
  | .block _ b _ => ⟨h _, Statements.AllSub.of_forall h b⟩
  | .ite _ t e _ => ⟨h _, Statements.AllSub.of_forall h t, Statements.AllSub.of_forall h e⟩
  | .loop _ _ _ b _ => ⟨h _, Statements.AllSub.of_forall h b⟩
  | .exit _ _ => h _

/-- A predicate that holds of every statement holds of every statement of a list and of the
    statements nested in them. -/
theorem Statements.AllSub.of_forall {p : Statement → Prop} (h : ∀ s, p s) :
    ∀ ss : List Statement, Statements.AllSub p ss
  | [] => trivial
  | s :: ss => ⟨Statement.AllSub.of_forall h s, Statements.AllSub.of_forall h ss⟩
end

/-- A predicate that holds of a statement and every statement nested in it holds of the
    statement. -/
theorem Statement.AllSub.head {p : Statement → Prop} (st : Statement) (h : Statement.AllSub p st) :
    p st := by
  cases st <;> first | exact h | exact h.1

mutual
/-- A property of the variables that a statement modifies, when it holds of the variables that the
    whole statement modifies, holds of those of every statement nested in it. -/
theorem allSub_modifiedVars {R : Expression.Ident → Prop} : ∀ st : Statement,
    (∀ v ∈ Stmt.modifiedVars st, R v) →
    Statement.AllSub (fun t => ∀ v ∈ Stmt.modifiedVars t, R v) st
  | .cmd _, h => h
  | .block _ b _, h => ⟨h, allSubList_modifiedVars b h⟩
  | .ite _ t e _, h =>
    ⟨h, allSubList_modifiedVars t (fun v hv => h v (List.mem_append_left _ hv)),
      allSubList_modifiedVars e (fun v hv => h v (List.mem_append_right _ hv))⟩
  | .loop _ _ _ b _, h => ⟨h, allSubList_modifiedVars b h⟩
  | .exit _ _, h => h

/-- The statement-list form of `allSub_modifiedVars`. -/
theorem allSubList_modifiedVars {R : Expression.Ident → Prop} : ∀ ss : List Statement,
    (∀ v ∈ Block.modifiedVars ss, R v) →
    Statements.AllSub (fun t => ∀ v ∈ Stmt.modifiedVars t, R v) ss
  | [], _ => trivial
  | st :: ss, h =>
    ⟨allSub_modifiedVars st (fun v hv => h v (List.mem_append_left _ hv)),
      allSubList_modifiedVars ss (fun v hv => h v (List.mem_append_right _ hv))⟩
end


mutual
/-- A property of the commands of a statement, when it holds of every command in the statement,
    holds of the command of every statement nested in it. -/
theorem allSub_cmds {R : Command → Prop} : ∀ st : Statement,
    (∀ c ∈ stmtCmds st, R c) → Statement.AllSub (fun t => ∀ c, t = .cmd c → R c) st
  | .cmd c, h => fun c' hc' => by
    cases hc'
    exact h _ (List.mem_singleton_self _)
  | .block _ b _, h => ⟨(fun _ hc => nomatch hc), allSubList_cmds b h⟩
  | .ite _ t e _, h =>
    ⟨(fun _ hc => nomatch hc), allSubList_cmds t (fun c hc => h c (List.mem_append_left _ hc)),
      allSubList_cmds e (fun c hc => h c (List.mem_append_right _ hc))⟩
  | .loop _ _ _ b _, h => ⟨(fun _ hc => nomatch hc), allSubList_cmds b h⟩
  | .exit _ _, _ => fun _ hc => nomatch hc

/-- The statement-list form of `allSub_cmds`. -/
theorem allSubList_cmds {R : Command → Prop} : ∀ ss : List Statement,
    (∀ c ∈ stmtsCmds ss, R c) → Statements.AllSub (fun t => ∀ c, t = .cmd c → R c) ss
  | [], _ => trivial
  | st :: ss, h =>
    ⟨allSub_cmds st (fun c hc => h c (List.mem_append_left _ hc)),
      allSubList_cmds ss (fun c hc => h c (List.mem_append_right _ hc))⟩
end

/-- The names a statement introduces or labels directly: variables and labels. -/
def stmtNames : Statement → List String
  | .cmd (.cmd (.init x _ _ _)) => [x.name]
  | .cmd (.cmd (.assert l _ _)) => [l]
  | .cmd (.cmd (.assume l _ _)) => [l]
  | .cmd (.cmd (.cover l _ _)) => [l]
  | .block l _ _ => [l]
  | .loop _ _ invs _ _ => invs.map Prod.fst
  | _ => []

/-- The type that an `init` statement declares. -/
def stmtInitTy : Statement → Option LMonoTy
  | .cmd (.cmd (.init _ (.forAll _ ty) _ _)) => some ty
  | _ => none

/-- The type arguments of a call statement. -/
def stmtCallTys : Statement → List LMonoTy
  | .cmd (.call _ (some tys) _ _) =>
    tys.filterMap fun t => match t with | .forAll [] m => some m | _ => none
  | _ => []

/-- The functions that a function declaration or a recursive block gives. -/
def declFuncs : Decl → List Function
  | .func f _ => [f]
  | .recFuncBlock fs _ => fs
  | _ => []

/-- The datatypes that a declaration gives, with their arities. -/
def declDatatypeArities : Decl → List (String × Nat)
  | .type (.data block) _ => block.map fun d => (d.name, d.typeArgs.length)
  | _ => []

/-- The names inside a declaration that are not declaration names: the type parameters of an alias
    or datatype, and the constructor and field names. -/
def declInnerNames : Decl → List String
  | .type (.syn ts) _ => ts.typeArgs
  | .type (.data block) _ => block.flatMap fun d => d.typeArgs ++ ctorsNames d.constrs
  | _ => []

/-- The types that a declaration states in its signature: an alias body, constructor fields,
    function and procedure signatures. -/
def declSignatureTys : Decl → List LMonoTy
  | .type (.syn ts) _ => [ts.type]
  | .type (.data block) _ => block.flatMap fun d => d.constrs.flatMap fun c => c.args.map Prod.snd
  | .func f _ => f.output :: f.inputs.values
  | .recFuncBlock fs _ => fs.flatMap fun f => f.output :: f.inputs.values
  | .proc p _ => p.header.inputs.values ++ p.header.outputs.values
  | _ => []

/-- The statements of a procedure body, and none for a body that is not structured. -/
def procStmts (p : Procedure) : List Statement :=
  match p.body with
  | .structured ss _ => ss
  | .cfg _ _ => []
  | .abstract => []

/-- The contract expressions of a procedure. -/
def procContractExprs (p : Procedure) : List Expression.Expr :=
  (p.spec.preconditions.values ++ p.spec.postconditions.values).map (·.expr)

/-- The predicate `q` holds, with the type variables in scope, of every expression of a function,
    of a procedure contract and, of the expressions `se s` of each statement `s`, of a procedure
    body. -/
def BodyExprsBy (se : Statement → List Expression.Expr) (P : Program)
    (q : List TyIdentifier → Expression.Expr → Prop) : Prop :=
  (∀ d ∈ P.decls, ∀ f ∈ declFuncs d, ∀ e ∈ f.toLFunc.exprs, q f.typeArgs e) ∧
  (∀ p md, Decl.proc p md ∈ P.decls →
    (∀ e ∈ procContractExprs p, q p.header.typeArgs e) ∧
    Statements.AllSub (fun s => ∀ e ∈ se s, q p.header.typeArgs e) (procStmts p))

/-- The predicate `q` holds, with the type variables in scope, of every expression of a function,
    of a procedure contract and of a procedure body. -/
def BodyExprs (P : Program) (q : List TyIdentifier → Expression.Expr → Prop) : Prop :=
  BodyExprsBy stmtExprs P q

/-- The predicate `q` holds of every expression of an axiom and of a `distinct` group. -/
def TopExprs (P : Program) (q : Expression.Expr → Prop) : Prop :=
  ∀ d ∈ P.decls, (∀ a md, d = .ax a md → q a.e) ∧
    (∀ n es md, d = .distinct n es md → ∀ e ∈ es, q e)

/-- The names of the functions with type parameters: those of the factory, those the program
    declares, and the derived functions of a datatype block that has a type parameter. -/
def polyFuncNames (P : Program) : List String :=
  (Core.Factory.toArray.toList.filter (·.typeArgs ≠ [])).map (·.name.name) ++
  P.decls.flatMap (fun d => ((declFuncs d).filter (·.typeArgs ≠ [])).map (·.name.name)) ++
  P.decls.flatMap (fun d => match d with
    | .type (.data block) _ =>
      if block.any (·.typeArgs ≠ []) then d.funcNames.map (·.name) else []
    | _ => [])

/-- The names of the derived functions (constructors, testers, accessors) of every datatype. -/
def derivedFuncNames (P : Program) : List String :=
  P.decls.flatMap fun d => match d with
    | .type (.data _) _ => d.funcNames.map (·.name)
    | _ => []

/-- The names of the eliminators of the datatypes that the declarations `ds` declare. -/
def elimFuncNames (ds : List Decl) : List String :=
  ds.flatMap fun d => match d with
    | .type (.data block) _ => block.map fun dt => (Lambda.elimFuncName dt).name
    | _ => []

/-- No operator of `e` is an eliminator of a datatype of the program. -/
def CallsNoElim (P : Program) (e : Expression.Expr) : Prop :=
  exprAllSub (fun s => ∀ o, exprSpine s = (some o, 0) → o ∉ elimFuncNames P.decls) e

/-- No expression of a function, a procedure contract or body, an axiom or a `distinct` group calls
    an eliminator of a datatype of the program. -/
def NoElimCalls (P : Program) : Prop :=
  BodyExprs P (fun _ e => CallsNoElim P e) ∧ TopExprs P (CallsNoElim P)

/-- Every family of derived operators of a datatype, with the eliminators only when `elim`
    holds. -/
def famOf (elim : Bool) : DerivedOpFamilies := { elim := elim }

/-- Every family of derived operators of a datatype, eliminators included. -/
def allFamilies : DerivedOpFamilies := famOf true

/-- The type schemes of the polymorphic functions of the program: those of the factory, the derived
    functions of its datatypes and the functions it declares. -/
def polyOpSchemes (P : Program) : PolyOpCtx :=
  corePolyOps ++
  P.decls.flatMap (fun d => match d with
    | .type (.data block) _ => adtDerivedPolyOps block allFamilies
    | _ => []) ++
  (P.decls.flatMap declFuncs).filterMap funcPolyOpEntry

/-- The number of arguments in the type scheme of a polymorphic function: the arrows of its body. -/
def schemeArity (body : LMonoTy) : Nat := (decomposeArrow body).1.length

/-- Every scheme in `pctx` of a polymorphic function that `e` names, as the head of an
    application or bare, has at most `k` arguments. -/
def PolyOpArityOk (pctx : PolyOpCtx) (k : Nat) (e : Expression.Expr) : Prop :=
  exprAllSub (fun s => ∀ o, exprSpine s = (some o, 0) →
    ∀ xs body, (o, LTy.forAll xs body) ∈ pctx → schemeArity body ≤ k) e

/-- Every expression of the program satisfies `PolyOpArityOk (polyOpSchemes P) k`: at the arity
    cap `k` the generator can draw each polymorphic function that the program uses. -/
def PolyArityOk (P : Program) (k : Nat) : Prop :=
  BodyExprs P (fun _ e => PolyOpArityOk (polyOpSchemes P) k e) ∧
    TopExprs P (PolyOpArityOk (polyOpSchemes P) k)

/-- `PolyArityOk` holds at every cap above one where it holds. -/
private theorem PolyArityOk.mono {P : Program} {k k' : Nat} (h : PolyArityOk P k)
    (hle : k ≤ k') : PolyArityOk P k' := by
  have hexpr : ∀ e, PolyOpArityOk (polyOpSchemes P) k e →
      PolyOpArityOk (polyOpSchemes P) k' e := fun e he =>
    exprAllSub_mono (fun _ hs o ho xs body hm => le_trans (hs o ho xs body hm) hle) e he
  obtain ⟨⟨hfun, hproc⟩, htop⟩ := h
  refine ⟨⟨fun d hd f hf e he => hexpr e (hfun d hd f hf e he), fun p md hmem => ?_⟩,
    fun d hd => ?_⟩
  · obtain ⟨hcon, hbody⟩ := hproc p md hmem
    exact ⟨fun e he => hexpr e (hcon e he),
      Statements.AllSub.mono (fun _ ht e he => hexpr e (ht e he)) _ hbody⟩
  · obtain ⟨hax, hdist⟩ := htop d hd
    exact ⟨fun a md hda => hexpr _ (hax a md hda),
      fun n es md hdd e he => hexpr e (hdist n es md hdd e he)⟩

/-- Some arity cap satisfies `PolyArityOk`: the most arguments in any scheme of the program. -/
private theorem exists_polyArityOk (P : Program) : ∃ k, PolyArityOk P k := by
  let k := ((polyOpSchemes P).map fun p => match p.2 with
    | .forAll _ body => schemeArity body).max?.getD 0
  have hexpr : ∀ e, PolyOpArityOk (polyOpSchemes P) k e := exprAllSub_of_forall fun _ _ _ _ _ hm =>
    List.le_max?_getD_of_mem (List.mem_map.mpr ⟨_, hm, rfl⟩)
  exact ⟨k, ⟨fun _ _ _ _ e _ => hexpr e, fun _ _ _ => ⟨fun e _ => hexpr e,
    Statements.AllSub.of_forall (fun _ e _ => hexpr e) _⟩⟩,
    fun _ _ => ⟨fun a _ _ => hexpr a.e, fun _ _ _ _ e _ => hexpr e⟩⟩

/-- The least arity cap at which the generator can draw every polymorphic function the program
    uses: the most arguments in a scheme of such a function, or 0. A declared polymorphic
    function that no expression uses does not count. -/
noncomputable def polyArityBound (P : Program) : Nat := sInf {k | PolyArityOk P k}

/-- `PolyArityOk` holds at `polyArityBound P`. -/
theorem polyArityOk_polyArityBound (P : Program) : PolyArityOk P (polyArityBound P) :=
  Nat.sInf_mem (exists_polyArityOk P)

/-- `polyArityBound P` is at most every arity cap that satisfies `PolyArityOk`, so it is the
    least such cap. -/
theorem polyArityBound_le {P : Program} {k : Nat} (h : PolyArityOk P k) :
    polyArityBound P ≤ k :=
  Nat.sInf_le h

/-- `PolyOpArityOk` passes to a smaller scheme context: when every scheme of `pctx'` is in `pctx`,
    an expression whose schemes in `pctx` have at most `k` arguments has the same bound in
    `pctx'`. -/
private theorem PolyOpArityOk.of_subset {pctx pctx' : PolyOpCtx} {k : Nat}
    (hsub : ∀ p ∈ pctx', p ∈ pctx) {e : Expression.Expr} (he : PolyOpArityOk pctx k e) :
    PolyOpArityOk pctx' k e :=
  exprAllSub_mono (fun _ hs' o ho xs body hm => hs' o ho xs body (hsub _ hm)) e he

/-- The signature of `p` has the generator's three blocks: the shared in-out block `M`, the
    input-only block `I` and the output-only block `O`. -/
def SignatureBlocksOf (p : Procedure) (M I O : ListMap (Identifier Unit) LMonoTy) : Prop :=
  p.header.inputs = M ++ I ∧ p.header.outputs = M ++ O ∧
    (∀ k ∈ ListMap.keys I, k ∉ ListMap.keys M) ∧
    (∀ k ∈ ListMap.keys O, k ∉ ListMap.keys (M ++ I))

/-- The metadata of a statement is the default one. -/
def StmtMetadataDefault : Statement → Prop
  | .cmd (.cmd (.init _ _ _ m)) => m = default
  | .cmd (.cmd (.set _ _ m)) => m = default
  | .cmd (.cmd (.assert _ _ m)) => m = default
  | .cmd (.cmd (.assume _ _ m)) => m = default
  | .cmd (.cmd (.cover _ _ m)) => m = default
  | .cmd (.call _ _ _ m) => m = default
  | .block _ _ m => m = default
  | .ite _ _ _ m => m = default
  | .loop _ _ _ _ m => m = default
  | .exit _ m => m = default

/-- No type constructor of `ty` is a datatype of the program. -/
def NoDatatypeRefs (P : Program) (ty : LMonoTy) : Prop :=
  ∀ n ∈ getTypeRefs ty, n ∉ (P.decls.flatMap declDatatypeArities).map Prod.fst

/-- Every function with type parameters that `e` uses is a derived function of a datatype or
    satisfies `blk`. -/
def PolyOpsDerivedOr (P : Program) (blk : String → Prop) (e : Expression.Expr) : Prop :=
  exprAllSub (fun s => ∀ o, exprSpine s = (some o, 0) →
    o ∈ polyFuncNames P → o ∈ derivedFuncNames P ∨ blk o) e

/-- Every application in `e` of a function with type parameters is instantiated at simple types:
    the annotation of the head operator is `a₁ → … → aₙ → r` for the `n` arguments, with `r` simple
    over `tvars`. -/
def PolyInstSimpleOver (P : Program) (tvars : List TyIdentifier) (e : Expression.Expr) : Prop :=
  exprAllSub (fun s => ∀ h annot, (exprSpine s).1 = some h →
    h ∈ polyFuncNames P → exprSpineAnnot s = some annot →
    ∃ (argTys : List LMonoTy) (r : LMonoTy), argTys.length = (exprSpine s).2 ∧
      annot = argTys.foldr (fun a acc => LMonoTy.arrow a acc) r ∧ SimpleTy tvars r) e

/-- The polymorphic functions of the recursive block that the declaration `d` is, by name. -/
def recBlockPoly (d : Decl) (o : String) : Prop :=
  ∃ fs md, d = .recFuncBlock fs md ∧ ∃ g ∈ fs, g.typeArgs ≠ [] ∧ g.name.name = o

/-! ## Scope of the declaration kinds -/

/-- Limits of the generator on the program as a whole. -/
structure ProgramScope (P : Program) : Prop where
  /-- The program has no `lemma` declaration. For example `lemma l : true;` is well typed, and the
      generator has no step that emits a lemma. -/
  noLemmas : ∀ l md, Decl.lemma l md ∉ P.decls
  /-- Every declaration has empty metadata. For example an axiom carrying source-location
      metadata is well typed, and the generator always emits `.empty`. -/
  declMetadataEmpty : ∀ d ∈ P.decls, d.metadata = .empty
  /-- Every name the program declares or binds is a name the generator can draw: declaration
      names, type parameters, constructor and field names, formals, statement variables and
      labels, contract labels, lemma names and the base names of function attributes. For example
      a variable `x|y`, which Core prints between pipes, is well typed and outside the generator's
      alphabet, as is the base name of the attribute `monoCopyOf "x|y"` on a function, and a name
      starting with `$__` has a reserved prefix. -/
  namesInAlphabet :
    (∀ d ∈ P.decls, ∀ n ∈ d.names, NameInAlphabet n.name) ∧
    (∀ d ∈ P.decls, ∀ n ∈ declInnerNames d, NameInAlphabet n) ∧
    (∀ d ∈ P.decls, ∀ f ∈ declFuncs d, (∀ n ∈ f.typeArgs, NameInAlphabet n) ∧
      (∀ x ∈ f.inputs.keys, NameInAlphabet x.name) ∧ (∀ n ∈ f.lemmas, NameInAlphabet n) ∧
      (∀ a ∈ f.attr.toList, ∀ b, a = .monoCopyOf b → NameInAlphabet b)) ∧
    (∀ p md, Decl.proc p md ∈ P.decls →
      (∀ n ∈ p.header.typeArgs, NameInAlphabet n) ∧
      (∀ x ∈ p.header.inputs.keys ++ p.header.outputs.keys, NameInAlphabet x.name) ∧
      (∀ n ∈ p.header.lemmas, NameInAlphabet n) ∧
      (∀ l ∈ p.spec.preconditions.keys ++ p.spec.postconditions.keys, NameInAlphabet l) ∧
      Statements.AllSub (fun s => ∀ n ∈ stmtNames s, NameInAlphabet n) (procStmts p))
  /-- No declared name other than a type name is one of the generator's reserved names (the Core
      type names, `arrow` and the keywords). For example `function arrow () : int;` is well typed,
      and the generator reserves `arrow`. -/
  nonTypeNamesNotReserved : ∀ d ∈ P.decls, d.kind ≠ .type →
    ∀ n ∈ d.names, n.name ∉ initState.reserved
  /-- The type parameters of an alias or datatype, and the constructor and field names of a
      datatype, differ from every name declared by an earlier declaration, from the declaration's
      own names, and from the reserved names. For example `type T := int; type A (T) := T`
      reuses the earlier name `T` as a parameter and is never produced. -/
  innerNamesFresh : ∀ (i : Nat) d, P.decls[i]? = some d → ∀ n ∈ declInnerNames d,
    n ∉ initState.reserved ∧ n ∉ ((P.decls.take i).flatMap Decl.names).map (·.name) ∧
    n ∉ d.names.map (·.name)
  /-- No type in the program applies `bitvec` to a type argument. The sampler draws a bitvector
      only as a width, and Strata accepts `bitvec int` through the arity of the known type. -/
  noBitvecApplied :
    (∀ d ∈ P.decls, ∀ ty ∈ declSignatureTys d, NoBitvecApplied ty) ∧
    BodyExprs P (fun _ e => ∀ ty ∈ exprAnnots e, NoBitvecApplied ty) ∧
    TopExprs P (fun e => ∀ ty ∈ exprAnnots e, NoBitvecApplied ty) ∧
    (∀ p md, Decl.proc p md ∈ P.decls →
      Statements.AllSub (fun s => (∀ ty, stmtInitTy s = some ty → NoBitvecApplied ty) ∧
        ∀ ty ∈ stmtCallTys s, NoBitvecApplied ty) (procStmts p))
  /-- The identifier-prefix cache of the program is unset. The generator never fills it, so a
      program with a filled cache is never produced. -/
  prefixesUnset : P.usedIdentPrefixes = none

/-- Limits of the generator on type declarations. -/
structure TypeScope (P : Program) : Prop where
  /-- An abstract type has parameters named `_` and the default bound. For example a type
      constructor with a named parameter, `type T (a)`, is well typed and never produced. -/
  abstractTypeShape : ∀ tc md, Decl.type (.con tc) md ∈ P.decls →
    Decl.type (.con tc) md = mkAbstractTypeDecl tc.name tc.numargs
  /-- The type parameters of an alias are the free variables of its body, once each, in order of
      first occurrence. For example `type A b a := Map a b` lists `b` before `a` and is never
      produced. -/
  aliasTypeArgsFirstOccurrence : ∀ ts md, Decl.type (.syn ts) md ∈ P.decls →
    ts.typeArgs = (LMonoTy.freeVars ts.type).uniq
  /-- The body of an alias mentions no datatype. For example `type A := List int` over a declared
      datatype `List` is well typed, and the generator draws alias bodies over the abstract and
      primitive types only. -/
  aliasBodyNoDatatype : ∀ ts md, Decl.type (.syn ts) md ∈ P.decls → NoDatatypeRefs P ts.type
  /-- The element type of a `distinct` group mentions no datatype. For example a group over
      constants of type `List int` for a declared datatype `List` is well typed, and the generator
      draws the element type over the abstract and primitive types only. -/
  distinctTypeNoDatatype : ∀ name es md, Decl.distinct name es md ∈ P.decls →
    ∀ e ∈ es, ∀ ty ∈ exprAnnots e, NoDatatypeRefs P ty
  /-- A `distinct` group ranges over constants of one type, declared directly before it, and names
      them by annotated operators. For example an axiom between the constants and the group, or a
      group over constants declared much earlier, is never produced. -/
  distinctOverFreshConstants : ∀ (i : Nat) name es md, P.decls[i]? = some (.distinct name es md) →
    ∃ τ cs, (P.decls.drop (i - cs.length)).take (cs.length + 1) =
      cs.map (mkConstantDecl · τ) ++ [mkDistinctDecl name.name (distinctElems τ cs)]
  /-- Every constructor of a datatype has the tester name `is` followed by its own name. For
      example a constructor `Nil` with tester name `testNil` is well typed and never produced. -/
  testerNamesDefault : ∀ block md, Decl.type (.data block) md ∈ P.decls →
    ∀ d ∈ block, ∀ c ∈ d.constrs, hasDefaultTesterName c

/-- Limits of the generator on function and recursive-block declarations. -/
structure FunctionScope (P : Program) : Prop where
  /-- The output type of a function is simple. For example `function f () : List int` over a
      declared datatype is well typed, and the generator draws outputs with `genLMonoTy`. -/
  outputSimple : ∀ d ∈ P.decls, ∀ f ∈ declFuncs d, SimpleTy f.typeArgs f.output
  /-- A formal has a simple type, or a datatype applied to simple types. For example a formal of
      an abstract type `T` applied to an argument, `Foo int`, is well typed and never produced. -/
  formalsSimpleOrDatatype : ∀ d ∈ P.decls, ∀ f ∈ declFuncs d, ∀ ty ∈ f.inputs.values,
    FormalTy (P.decls.flatMap declDatatypeArities) f.typeArgs ty
  /-- A precondition of a function carries the generator's source location. For example a
      precondition with any other location metadata is never produced. -/
  preconditionMetadata : ∀ d ∈ P.decls, ∀ f ∈ declFuncs d, ∀ p ∈ f.preconditions, p.md = genLoc

/-- Limits of the generator on procedure declarations. -/
structure ProcedureScope (P : Program) : Prop where
  /-- Every body is structured: not a control-flow graph, and not abstract (no body). The
      generator has no form for either. -/
  structuredBodies : ∀ p md, Decl.proc p md ∈ P.decls → ∃ ss opq, p.body = .structured ss opq
  /-- The signature has the generator's three blocks: a shared in-out block leading both the
      inputs and the outputs, then the input-only formals, then the output-only formals, with no
      name repeated across blocks. For example inputs `[a, x]` with outputs `[x]` put an input-only
      formal before the in-out `x`, and is never produced. -/
  signatureBlocks : ∀ p md, Decl.proc p md ∈ P.decls →
    ∃ M I O, SignatureBlocksOf p M I O
  /-- Every formal type is simple over the procedure's own type parameters. For example a formal
      of a declared abstract type `T` is well typed and never produced. -/
  signatureTypesSimple : ∀ p md, Decl.proc p md ∈ P.decls →
    ∀ ty ∈ p.header.inputs.values ++ p.header.outputs.values, SimpleTy p.header.typeArgs ty
  /-- Contract clauses have the default attribute and default metadata. For example a `free
      requires` clause is well typed and never produced. -/
  clausesDefault : ∀ p md, Decl.proc p md ∈ P.decls →
    ∀ c ∈ p.spec.preconditions.values ++ p.spec.postconditions.values,
      c.attr = .Default ∧ c.md = #[]
  /-- A call names a procedure declared earlier in the program. For example a call to the
      enclosing procedure, or to a later one, is well typed and never produced. -/
  callsEarlierOnly : ∀ (i : Nat) p md, P.decls[i]? = some (Decl.proc p md) →
    Statements.AllSub (fun s => ∀ q tys args md', s = .cmd (.call q tys args md') →
      ∃ j < i, ∃ p' md'', P.decls[j]? = some (Decl.proc p' md'') ∧
        p'.header.name.name = q) (procStmts p)
  /-- The in-out arguments of a call have the names of the callee's in-out parameters, in order.
      The call rule asks only that each in-out argument be the matching result variable; the
      names are the generator's choice. For example `call q(inout h)` for a callee
      `q(inout g : int)` is well typed and never produced. -/
  inoutArgsNamedLikeCallee : ∀ p md, Decl.proc p md ∈ P.decls →
    Statements.AllSub (fun s => ∀ nm tys args md', s = .cmd (.call nm tys args md') →
      ∀ q md'', Decl.proc q md'' ∈ P.decls → q.header.name.name = nm →
        (CallArg.getInoutArgs args).map (·.name) =
          q.header.getInoutParams.keys.map (·.name)) (procStmts p)

/-- Limits of the generator on statements. -/
structure StatementScope (P : Program) : Prop where
  /-- Statements carry the default metadata. For example a statement with source-location
      metadata is well typed and never produced. -/
  metadataDefault : ∀ p md, Decl.proc p md ∈ P.decls →
    Statements.AllSub StmtMetadataDefault (procStmts p)
  /-- The type that an `init` declares is simple over the procedure's type parameters. For example
      `var v : T := *` for a declared abstract type `T` is well typed and never produced. -/
  initTypesSimple : ∀ p md, Decl.proc p md ∈ P.decls →
    Statements.AllSub (fun s => ∀ ty, stmtInitTy s = some ty →
      SimpleTy p.header.typeArgs ty) (procStmts p)

/-- In every function and procedure, each polymorphic function used is a derived function of a
    datatype or, in a member of a block of recursive functions, a function of that block. For
    example a procedure body calling `Sequence.length`, or a function calling an earlier declared
    polymorphic function, does not satisfy this. -/
def BodyPolyOpsDerived (P : Program) : Prop :=
  (∀ d ∈ P.decls, ∀ f ∈ declFuncs d, ∀ e ∈ f.toLFunc.exprs,
    PolyOpsDerivedOr P (recBlockPoly d) e) ∧
  (∀ p md, Decl.proc p md ∈ P.decls →
    (∀ e ∈ procContractExprs p, PolyOpsDerivedOr P (fun _ => False) e) ∧
    Statements.AllSub (fun s => ∀ e ∈ stmtExprs s, PolyOpsDerivedOr P (fun _ => False) e)
      (procStmts p))

/-- Limits of the generator on expressions, at `Bounds.allBodyPolyOps = allBody`. -/
structure ExpressionScope (allBody : Bool) (P : Program) : Prop where
  /-- Every expression has the shape the generator draws: binders are unnamed, annotations are
      present and simple, metadata is the generator's, string literals use its alphabet, and the
      types of applications, equalities and quantifiers are simple. For example `x == Nil` at a
      datatype type, a named binder, an unannotated free variable, or a string with a character
      outside the alphabet is well typed and never produced. Of a call, only the by-value input
      arguments are expressions here; the in-out arguments are variables, named by
      `inoutArgsNamedLikeCallee`. -/
  generatedExprs :
    BodyExprsBy stmtValueExprs P (fun tvars e => ExprShaped tvars e) ∧
      TopExprs P (fun e => ExprShaped [] e)
  /-- With `allBody` off, bodies use only derived polymorphic functions of datatypes and those of
      their own recursive block. -/
  bodyPolyOpsDerived : allBody = false → BodyPolyOpsDerived P
  /-- An application of a function with type parameters, to `n` arguments, is instantiated at
      simple types: the annotation of the head operator is `a₁ → … → aₙ → r` with `r` simple over
      the type variables in scope. The argument types `aᵢ` are simple by `generatedExprs`. For
      example `Cons x xs`, or the bare `Nil`, annotated at `List T` for a declared abstract type
      `T`, is well typed and never produced, since the generator draws the instance of a
      polymorphic operator only from simple types. -/
  polyInstSimple :
    BodyExprs P (fun tvars e => PolyInstSimpleOver P tvars e) ∧
      TopExprs P (PolyInstSimpleOver P [])

/-- The well-typed programs that the generator can produce at `Bounds.allBodyPolyOps = allBody`:
    those that none of its limits excludes. Each field gathers the limits on one kind of
    declaration or term. -/
structure InGeneratorScopeAt (allBody : Bool) (P : Program) : Prop where
  /-- Limits on the program as a whole. -/
  program : ProgramScope P
  /-- Limits on type declarations. -/
  types : TypeScope P
  /-- Limits on function declarations. -/
  functions : FunctionScope P
  /-- Limits on procedure declarations. -/
  procedures : ProcedureScope P
  /-- Limits on statements. -/
  statements : StatementScope P
  /-- Limits on expressions. -/
  expressions : ExpressionScope allBody P

/-- The well-typed programs that the generator can produce with `Bounds.allBodyPolyOps` off. -/
abbrev InGeneratorScope (P : Program) : Prop := InGeneratorScopeAt false P

/-- Within the expression limits, either `allBody` holds or bodies use only derived polymorphic
    functions and those of their own recursive block. -/
theorem ExpressionScope.bodyPolyOps {P : Program} (h : ExpressionScope allBody P) :
    allBody = true ∨ BodyPolyOpsDerived P := by
  cases allBody with
  | true => exact Or.inl rfl
  | false => exact Or.inr (h.bodyPolyOpsDerived rfl)

/-! ## Tracing the declarations of a program

The proof walks the declarations of the program in generator steps. A step is one declaration, or
the constants of a `distinct` group together with the group. `StateAgrees` says that the generator
state after a list of steps matches the typing context after the declarations of those steps. Each
step kind has a lemma that one more step is reachable and keeps the invariant. -/

/-- The type aliases that the declarations `ds` give, the latest first, as the generator records
    them in its type scope. -/
def aliasesOf (ds : List Decl) : List TypeAlias :=
  (ds.filterMap fun d => match d with
    | .type (.syn ts) _ => some { typeArgs := ts.typeArgs, name := ts.name, type := ts.type }
    | _ => none).reverse

/-- The callable signature that the generator records for a procedure. -/
def generatedProcSig (p : Procedure) : StrataGenerators.Stmt.ProcSig :=
  let M := commonPrefix p.header.inputs p.header.outputs
  { pname := p.header.name.name, typeArgs := p.header.typeArgs, M := M,
    I := p.header.inputs.drop M.length, O := p.header.outputs.drop M.length }

/-- A group of declarations that is one generator step: a single declaration other than
    `distinct`, or constants of one type followed by a `distinct` group over them. -/
def StepGroup (g : List Decl) : Prop :=
  (∃ d, g = [d] ∧ ∀ n es md, d ≠ .distinct n es md) ∨
  ∃ τ cs nm, g = cs.map (mkConstantDecl · τ) ++ [mkDistinctDecl nm (distinctElems τ cs)]

/-- **The invariant of the trace.** The generator state `s` agrees with the typing context `C`
    reached after the steps `done`. The context of the state finds the same function under every
    name and equals `C` in every other field: the typing rules fix the functions that a context
    holds, not the order of its factory's array. The generator's reserved names
    are names of the initial reserved set or of declared names. The type scope, the pools of type
    constructors, the operator contexts and the procedure signatures hold what the declarations
    of `done` put in them, and the pools cover the known types of `C`. -/
structure StateAgrees (fam : DerivedOpFamilies) (done : List (List Decl))
    (C : LContext CoreLParams) (s : GenState) : Prop where
  /-- The context of the state is lookup-equivalent to the typing context. -/
  ctx : LookupEquiv s.C C
  /-- Every reserved name is initially reserved or declared. -/
  reserved : ∀ n ∈ s.reserved,
    n ∈ initState.reserved ∨ n ∈ (done.flatten.flatMap Decl.names).map (·.name)
  /-- The type scope holds the aliases of the declarations. -/
  aliases : s.Γ = { aliases := aliasesOf done.flatten }
  /-- The base types are the default ones and the abstract types without parameters. -/
  baseTypes : ∀ n, n ∈ s.baseTypes ↔ n ∈ defaultBaseTypes ∨
    ∃ tc md, Decl.type (.con tc) md ∈ done.flatten ∧ tc.name = n ∧ tc.numargs = 0
  /-- The applied type constructors are the default ones and the abstract types with parameters. -/
  tyCons : ∀ kc, kc ∈ s.tyCons ↔ kc ∈ defaultTyCons ∨
    ∃ tc md, Decl.type (.con tc) md ∈ done.flatten ∧ (tc.name, tc.numargs) = kc ∧ tc.numargs ≠ 0
  /-- The datatype pool holds the datatypes of the declarations, with their arities. -/
  dtCons : ∀ kc, kc ∈ s.dtCons ↔ ∃ block md, Decl.type (.data block) md ∈ done.flatten ∧
    ∃ d ∈ block, (d.name, d.typeArgs.length) = kc
  /-- Every known type of the context is a base type, an applied type constructor or a
      datatype of the pools, and the context knows `arrow` at arity two. -/
  vocab : (∀ k, C.knownTypes[k]? = some 0 → k ∈ s.baseTypes ∨ (k, 0) ∈ s.dtCons) ∧
    (∀ k n, C.knownTypes[k]? = some n → n ≠ 0 → k ≠ "arrow" → k ≠ "bitvec" →
      (k, n) ∈ s.tyCons ∨ (k, n) ∈ s.dtCons) ∧
    C.knownTypes["arrow"]? = some 2
  /-- The monomorphic operators are those of Core, the derived operators of the datatypes and the
      monomorphic functions that the declarations introduce, the constants of the `distinct` groups
      included. -/
  octx : ∀ p, p ∈ s.octx.ops ↔ p ∈ coreMonoOps.ops ∨
    (∃ block md, Decl.type (.data block) md ∈ done.flatten ∧ p ∈ adtDerivedOps block fam) ∨
    ∃ f ∈ done.flatten.flatMap declFuncs, funcOpEntry f = some p
  /-- The polymorphic operators are those of Core, the derived operators of the datatypes and the
      polymorphic functions that the declarations introduce. -/
  pctx : ∀ p, p ∈ s.pctx ↔ p ∈ corePolyOps ∨
    (∃ block md, Decl.type (.data block) md ∈ done.flatten ∧ p ∈ adtDerivedPolyOps block fam) ∨
    ∃ f ∈ done.flatten.flatMap declFuncs, funcPolyOpEntry f = some p
  /-- The derived polymorphic operators are those of the datatypes. -/
  derivedPctx : ∀ p, p ∈ s.derivedPctx ↔
    ∃ block md, Decl.type (.data block) md ∈ done.flatten ∧ p ∈ adtDerivedPolyOps block fam
  /-- The callable procedures are the procedures of the declarations. -/
  procs : ∀ sig, sig ∈ s.procs ↔
    ∃ p md, Decl.proc p md ∈ done.flatten ∧ sig = generatedProcSig p

/-- The group `g` is a step of `genDeclStep` from `s`, reachable at every large enough
    `Bounds.uniform N fam allBody maxPolyArity`, to a state that agrees with `C'` after
    `done ++ [g]`. -/
def StepFrom (fam : DerivedOpFamilies) (allBody : Bool) (maxPolyArity : Nat)
    (done : List (List Decl)) (g : List Decl) (C' : LContext CoreLParams) (s : GenState) : Prop :=
  ∃ s', (Eventually fun N => (g, s') ∈
      SPMF.support (genDeclStep (G := SPMF) s (Bounds.uniform N fam allBody maxPolyArity))) ∧
    StateAgrees fam (done ++ [g]) C' s'

/-- Everything a step lemma may use about the group `g` that follows the steps `done`: the state
    agrees with the typing context `C` before it, the declarations before and in the group are
    well typed (the group takes `C` to `C'`), the names of the group are well formed, the group
    sits right after the earlier steps in the program, and the typing, names, scope, eliminator
    and arity facts of the whole program. -/
structure StepSetup (elim allBody : Bool) (maxPolyArity : Nat) (P : Program)
    (done : List (List Decl)) (g : List Decl) (C C' : LContext CoreLParams) (s : GenState) :
    Prop where
  /-- The generator state agrees with the context `C` after the earlier steps. -/
  agrees : StateAgrees (famOf elim) done C s
  /-- The declarations of the earlier steps are well typed from the initial context. -/
  preTyped : DeclsWellTyped P programContext [] done.flatten C
  /-- The group is well typed from `C`, and leaves the context `C'`. -/
  typed : DeclsWellTyped P C [] g C'
  /-- The program is the earlier steps, the group, and the rest, and the rest is well typed from
      the context after the group. -/
  afterTyped : ∃ rest C'', P.decls = done.flatten ++ g ++ rest ∧ DeclsWellTyped P C' [] rest C''
  /-- The declared names of each kind are distinct. -/
  kindsNodup : ∀ k, (programNamesOfKind P k).Nodup
  /-- The declared names of the program are well formed. -/
  programNames : ProgramNamesWF programContext P
  /-- The program is inside the generator's scope. -/
  scope : InGeneratorScopeAt allBody P
  /-- Unless `elim` holds, the program calls no eliminator. -/
  elimOk : elim = true ∨ NoElimCalls P
  /-- The arity cap admits every polymorphic function that the program uses. -/
  arity : PolyArityOk P maxPolyArity

/-- The group sits right after the earlier steps in the program. -/
theorem StepSetup.position {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    ∃ rest, P.decls = done.flatten ++ g ++ rest := by
  obtain ⟨rest, -, hpos, -⟩ := hs.afterTyped
  exact ⟨rest, hpos⟩

/-- A declaration of an earlier step or of the group is a declaration of the program. -/
theorem StepSetup.mem_program {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {d : Decl} (hd : d ∈ done.flatten ++ g) : d ∈ P.decls := by
  obtain ⟨rest, hpos⟩ := hs.position
  rw [hpos]
  exact List.mem_append_left _ hd

/-! ### Plumbing on typing and names -/

/-- Appending one more step to the earlier steps appends its declarations to their flattening. -/
theorem flatten_append_singleton {α : Type _} (done : List (List α)) (g : List α) :
    (done ++ [g]).flatten = done.flatten ++ g := by
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- The generator state `initState` agrees with the typing context `programContext` before any
    step. -/
theorem stateAgrees_initial : StateAgrees (famOf elim) [] programContext initState := by
  have hvo : VocabOk coreContext defaultBaseTypes defaultTyCons := defaultVocabOk
  refine
    { ctx := LookupEquiv.refl _
      reserved := fun n hn => Or.inl hn
      aliases := rfl
      baseTypes := ?_
      tyCons := ?_
      dtCons := ?_
      vocab := ⟨?_, ?_, hvo.arrow⟩
      octx := ?_
      pctx := ?_
      derivedPctx := ?_
      procs := ?_ }
  · intro n
    simp only [initState, List.flatten_nil, List.not_mem_nil, false_and, exists_false, or_false]
  · intro kc
    simp only [initState, List.flatten_nil, List.not_mem_nil, false_and, exists_false, or_false]
  · intro kc
    simp only [initState, List.flatten_nil, List.not_mem_nil, false_and, exists_false]
  · intro k hk
    exact Or.inl (mem_defaultBaseTypes_iff.mpr hk)
  · intro k n hk hn harrow hbv
    exact Or.inl (hvo.tyCon k n hk hn harrow hbv)
  · intro q
    simp only [initState, List.flatten_nil, List.not_mem_nil, false_and, exists_false, or_false,
      List.flatMap_nil]
  · intro q
    simp only [initState, List.flatten_nil, List.not_mem_nil, false_and, exists_false, or_false,
      List.flatMap_nil]
  · intro q
    simp only [initState, List.flatten_nil, List.not_mem_nil, false_and, exists_false]
  · intro sig
    simp only [initState, List.flatten_nil, List.not_mem_nil, false_and, exists_false]

/-- The declarations of a program, with `distinct` groups ranging over the constants declared
    right before them, split into generator steps: each `distinct` group with its constants, and
    every other declaration alone. -/
theorem exists_stepGroups (P : Program) (h : TypeScope P) :
    ∃ gs : List (List Decl), gs.flatten = P.decls ∧ ∀ g ∈ gs, StepGroup g := by
  have hprefix : ∀ k, k ≤ P.decls.length → ∃ gs : List (List Decl),
      gs.flatten = P.decls.take k ∧ ∀ g ∈ gs, StepGroup g := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      cases k with
      | zero => exact ⟨[], rfl, fun g hg => absurd hg List.not_mem_nil⟩
      | succ k =>
        have hlt : k < P.decls.length := hk
        obtain ⟨d, hd⟩ : ∃ d, P.decls[k]? = some d := ⟨_, List.getElem?_eq_getElem hlt⟩
        have htake : P.decls.take (k + 1) = P.decls.take k ++ [d] := by
          rw [List.take_add_one, hd]
          rfl
        by_cases hdist : ∃ n es md, d = .distinct n es md
        · obtain ⟨n, es, md, rfl⟩ := hdist
          obtain ⟨τ, cs, htk⟩ := h.distinctOverFreshConstants k n es md hd
          have hle : cs.length ≤ k := by
            by_contra hlt
            have hk0 : k - cs.length = 0 := by omega
            rw [hk0, List.drop_zero] at htk
            have hget : (P.decls.take (cs.length + 1))[k]? = some (Decl.distinct n es md) := by
              rw [List.getElem?_take_of_lt (by omega)]
              exact hd
            have hklt : k < (cs.map (mkConstantDecl · τ)).length := by
              simp only [List.length_map]
              omega
            rw [htk, List.getElem?_append_left hklt, List.getElem?_map] at hget
            cases hck : cs[k]? with
            | none => simp only [hck, Option.map_none, reduceCtorEq] at hget
            | some c =>
              simp only [hck, Option.map_some, Option.some.injEq, mkConstantDecl,
                reduceCtorEq] at hget
          obtain ⟨gs, hflat, hgs⟩ := ih (k - cs.length) (by omega) (by omega)
          have hsplit : k + 1 = (k - cs.length) + (cs.length + 1) := by omega
          refine ⟨gs ++ [cs.map (mkConstantDecl · τ) ++
            [mkDistinctDecl n.name (distinctElems τ cs)]], ?_, ?_⟩
          · rw [hsplit, List.take_add, htk, ← hflat]
            simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
          · intro g hg
            rcases List.mem_append.mp hg with hg | hg
            · exact hgs g hg
            · rw [List.mem_singleton.mp hg]
              exact Or.inr ⟨τ, cs, n.name, rfl⟩
        · obtain ⟨gs, hflat, hgs⟩ := ih k (by omega) (by omega)
          refine ⟨gs ++ [[d]], ?_, ?_⟩
          · rw [htake, ← hflat]
            simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
          · intro g hg
            rcases List.mem_append.mp hg with hg | hg
            · exact hgs g hg
            · rw [List.mem_singleton.mp hg]
              exact Or.inl ⟨d, rfl, fun n es md hne => hdist ⟨n, es, md, hne⟩⟩
  obtain ⟨gs, hflat, hgs⟩ := hprefix P.decls.length le_rfl
  exact ⟨gs, by rw [hflat, List.take_length], hgs⟩

/-! ### The procedure step -/

/-- The scope facts of one expression: the generator's shape, polymorphic functions with at most
    `maxPolyArity` arguments, at simple instances, derived or satisfying `blk` unless `allBody`,
    and no eliminator unless `elim`. -/
def ExprInScopeWith (elim allBody : Bool) (maxPolyArity : Nat) (P : Program)
    (blk : String → Prop) (tvars : List TyIdentifier) (e : Expression.Expr) : Prop :=
  ExprShaped tvars e ∧ PolyOpArityOk (polyOpSchemes P) maxPolyArity e ∧
    (allBody = true ∨ PolyOpsDerivedOr P blk e) ∧
    PolyInstSimpleOver P tvars e ∧ (elim = true ∨ CallsNoElim P e)

/-- The scope facts of one expression outside a recursive block, where no function of a block
    is allowed in place of a derived one. -/
def ExprInScope (elim allBody : Bool) (maxPolyArity : Nat) (P : Program)
    (tvars : List TyIdentifier) (e : Expression.Expr) : Prop :=
  ExprInScopeWith elim allBody maxPolyArity P (fun _ => False) tvars e

/-- A weaker allowance for polymorphic operators keeps the scope facts of an expression. -/
theorem ExprInScopeWith.mono {P : Program} {blk blk' : String → Prop}
    (h : ∀ o, blk o → blk' o) {tvars : List TyIdentifier} {e : Expression.Expr}
    (he : ExprInScopeWith elim allBody maxPolyArity P blk tvars e) :
    ExprInScopeWith elim allBody maxPolyArity P blk' tvars e := by
  refine ⟨he.1, he.2.1, he.2.2.1.imp id fun hder => ?_, he.2.2.2⟩
  refine exprAllSub_mono (fun _ hs' o ho hp => ?_) e hder
  rcases hs' o ho hp with hd | hb
  · exact Or.inl hd
  · exact Or.inr (h o hb)

/-- If a flag holds or a property holds at every subexpression of `e`, then at every
    subexpression of `e` the flag or the property holds. -/
private theorem exprAllSub_flag_or {b : Bool} {p : Expression.Expr → Prop} {e : Expression.Expr}
    (h : b = true ∨ exprAllSub p e) : exprAllSub (fun s => b = true ∨ p s) e := by
  rcases h with htrue | hp
  · exact exprAllSub_of_forall (fun _ => Or.inl htrue) e
  · exact exprAllSub_mono (fun _ hs => Or.inr hs) e hp

/-- If `elim` holds or the expression calls no eliminator, then at each operator of the
    expression `elim` holds or the operator names no eliminator of a datatype of the program. -/
theorem exprAllSub_elimAllowed {P : Program} {e : Expression.Expr}
    (h : elim = true ∨ CallsNoElim P e) :
    exprAllSub (fun s => ∀ o, exprSpine s = (some o, 0) →
      elim = true ∨ o ∉ elimFuncNames P.decls) e :=
  exprAllSub_mono (fun _ hs o ho => hs.imp id fun hno => hno o ho) e (exprAllSub_flag_or h)

/-- A name that a declaration of the step introduces is not the name of any declaration of an
    earlier step, since the declared names of the program are distinct. -/
theorem StepSetup.names_notDone {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {d : Decl} (hd : d ∈ g) {n : Expression.Ident} (hn : n ∈ d.names) :
    n.name ∉ (done.flatten.flatMap Decl.names).map (·.name) := by
  intro hdone
  obtain ⟨rest, hpos⟩ := hs.position
  have hnodup : (done.flatten.flatMap Decl.names ++ g.flatMap Decl.names ++
      rest.flatMap Decl.names).Nodup := by
    have hall := hs.programNames.1
    simp only [Program.getNames, Program.getNames.go, hpos, List.flatMap_append] at hall
    exact hall
  obtain ⟨m, hm, hmn⟩ := List.mem_map.mp hdone
  have hmeq : m = n := by
    cases m
    cases n
    simp only at hmn
    simp only [hmn]
  have hdisj := (List.nodup_append.mp hnodup).1
  have hdisj2 := (List.nodup_append.mp hdisj).2.2 m hm n
    (List.mem_flatMap.mpr ⟨d, hd, hn⟩)
  exact hdisj2 hmeq

/-- No declaration of a kind other than `type` that a step introduces has a name that the state
    has reserved: the name is not initially reserved, and it differs from the name of each earlier
    declaration since the declared names of the program are distinct. -/
theorem StepSetup.names_notReserved {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {d : Decl} (hd : d ∈ g) (hk : d.kind ≠ .type) : ∀ n ∈ d.names, n.name ∉ s.reserved := by
  intro n hn hres
  rcases hs.agrees.reserved _ hres with hinit | hdone
  · have hmem : d ∈ P.decls := hs.mem_program (List.mem_append_right _ hd)
    exact hs.scope.program.nonTypeNamesNotReserved d hmem hk n hn hinit
  · exact hs.names_notDone hd hn hdone

/-- Each reserved name of the initial state is a reserved keyword or a known type of Core. -/
theorem initReserved_known {n : String} (h : n ∈ initState.reserved) :
    isReservedKeyword n = true ∨ (Core.KnownTypes[n]?).isSome = true := by
  simp only [initState, DatatypeGen.initialReserved, List.mem_cons, List.mem_append,
    List.mem_map] at h
  rcases h with rfl | ((hkw | hbase) | ⟨kc, hkc, rfl⟩) | hcore
  · right
    show (Core.KnownTypes["arrow"]?).isSome = true
    rw [Core.knownTypes_getElem?]
    rfl
  · left
    rw [isReservedKeyword_eq_list_contains, List.contains_iff_mem]
    exact hkw
  · right
    rw [mem_defaultBaseTypes_iff.mp hbase]
    rfl
  · right
    rw [(mem_coreAppliedTyCons_iff.mp (mem_defaultTyCons_iff.mp hkc).1).1]
    rfl
  · right
    have hmem : n ∈ Core.KnownTypes := Std.HashMap.mem_keys.mp hcore
    exact Std.HashMap.mem_iff_isSome_getElem?.mp hmem

/-- No declaration of kind `type` that a step introduces has a name that the state has reserved:
    the name is not initially reserved, since a type name is not a known type of the initial
    context and is not a keyword, and it differs from the name of each earlier declaration since
    the declared names of the program are distinct. -/
theorem StepSetup.typeNames_notReserved {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {d : Decl} (hd : d ∈ g) (hk : d.kind = .type) : ∀ n ∈ d.names, n.name ∉ s.reserved := by
  intro n hn hres
  rcases hs.agrees.reserved _ hres with hinit | hdone
  · have hmem : d ∈ P.decls := hs.mem_program (List.mem_append_right _ hd)
    have halpha := hs.scope.program.namesInAlphabet.1 d hmem n hn
    have hunknown := Core.TypeSpec.declsWellTyped_typeNames_fresh
      (DeclsWellTyped.append hs.preTyped hs.typed)
      d (List.mem_append_right _ hd) hk n hn
    rcases initReserved_known hinit with hkw | hknown
    · have hnot := StrataGenerators.Function.genIdentName_not_keyword _ halpha.1
      rw [hnot] at hkw
      exact Bool.false_ne_true hkw
    · have hknown' : programContext.knownTypes[n.name]?.isSome = true := hknown
      rw [hunknown] at hknown'
      exact Bool.false_ne_true hknown'
  · exact hs.names_notDone hd hn hdone

/-- A name that the single declaration of a step introduces is a name the generator can draw,
    and `genFreshName` can draw it, since the state has not reserved it. -/
theorem StepSetup.fresh_name {P : Program} {done : List (List Decl)} {d : Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done [d] C C' s)
    (hmem : d ∈ P.decls) {n : Expression.Ident} (hn : n ∈ d.names) :
    NameInAlphabet n.name ∧ n.name ∈ SPMF.support (genFreshName (G := SPMF) s.reserved) := by
  have halpha : NameInAlphabet n.name := hs.scope.program.namesInAlphabet.1 d hmem n hn
  have hnotRes : n.name ∉ s.reserved := by
    by_cases hk : d.kind = .type
    · exact hs.typeNames_notReserved (List.mem_singleton_self _) hk n hn
    · exact hs.names_notReserved (List.mem_singleton_self _) hk n hn
  exact ⟨halpha, genFreshName_complete s.reserved n.name halpha.1 hnotRes⟩

/-! ### Functions with type parameters in a typed context -/

/-- The type parameters of the scheme of a function are the type parameters of the function. -/
theorem lfunc_type_typeArgs {f : LFunc CoreLParams} {xs : List TyIdentifier} {body : LMonoTy}
    (h : f.type = .ok (.forAll xs body)) : xs = f.typeArgs := by
  simp only [LFuncG.type, LFuncDefined.type, bind, Except.bind] at h
  split at h
  · simp only [reduceCtorEq] at h
  · split at h
    · simp only [reduceCtorEq] at h
    · split at h
      · simp only [Except.ok.injEq, LTy.forAll.injEq] at h
        exact h.1.symm
      · simp only [Except.ok.injEq, LTy.forAll.injEq] at h
        exact h.1.symm

/-- Every function of the context that has type parameters is one that `polyFuncNames P` names or
    a derived function of a datatype of `P`. -/
def PolyFuncsNamed (P : Program) (C : LContext CoreLParams) : Prop :=
  ∀ (nm : String) (f : LFunc CoreLParams) (xs : List TyIdentifier) (body : LMonoTy),
    C.functions[nm]? = some f → f.type = .ok (.forAll xs body) → xs ≠ [] →
      nm ∈ polyFuncNames P ∨ nm ∈ derivedFuncNames P

/-- The initial context of the generator holds only the functions of the factory of Core, and
    `polyFuncNames P` names those of them that have type parameters. -/
theorem polyFuncsNamed_programContext (P : Program) : PolyFuncsNamed P programContext := by
  intro nm f xs body hf hty hxs
  have hf' : Core.Factory[nm]? = some f := hf
  obtain ⟨hmem, hname⟩ := Lambda.Factory.getElem?_eq_some_iff_mem_toArray.mp hf'
  left
  unfold polyFuncNames
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  refine List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hmem, ?_⟩, hname⟩
  have hxsf : xs = f.typeArgs := lfunc_type_typeArgs hty
  rw [← hxsf]
  exact decide_eq_true hxs

/-- Adding functions to a context keeps `PolyFuncsNamed` when each added function that has type
    parameters is named by `polyFuncNames P`. -/
theorem polyFuncsNamed_extended {P : Program} {C C' : LContext CoreLParams}
    {newFuncs : List (LFunc CoreLParams)} (hC : PolyFuncsNamed P C)
    (hext : FactoryExtendedBy (fun f g => g = f) C C' newFuncs)
    (hnew : ∀ nf ∈ newFuncs, nf.typeArgs ≠ [] → nf.name.name ∈ polyFuncNames P) :
    PolyFuncsNamed P C' := by
  intro nm f xs body hf hty hxs
  have hnmem : nm ∈ C'.functions := by
    rw [Lambda.Factory.mem_iff_getElem?_isSome_of_lookup, hf]
    rfl
  rcases hext.no_other nm hnmem with hold | hnewname
  · have hsome : (C.functions[nm]?).isSome = true :=
      (Lambda.Factory.mem_iff_getElem?_isSome_of_lookup C.functions nm).mp hold
    obtain ⟨g0, hg0⟩ := Option.isSome_iff_exists.mp hsome
    have hf0 : C'.functions[nm]? = some g0 := hext.preserves_old nm g0 hg0
    have hg0f : g0 = f := Option.some.inj (hf0.symm.trans hf)
    subst hg0f
    exact hC nm g0 xs body hg0 hty hxs
  · obtain ⟨nf, hnf, hnfname⟩ := List.mem_map.mp hnewname
    obtain ⟨g, hg, hagree⟩ := hext.contains_new nf hnf
    have hg' : C'.functions[nm]? = some g := by rw [← hnfname]; exact hg
    have hgf : g = f := Option.some.inj (hg'.symm.trans hf)
    have hfnf : f = nf := by rw [← hgf]; exact hagree
    have hxsf : xs = nf.typeArgs := by rw [← hfnf]; exact lfunc_type_typeArgs hty
    left
    rw [← hnfname]
    exact hnew nf hnf (by rw [← hxsf]; exact hxs)

/-- A typed declaration of `P` keeps `PolyFuncsNamed`. -/
theorem polyFuncsNamed_declWellTyped {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {d : Decl} (hd : d ∈ P.decls) (hty : DeclWellTyped P C ts d C')
    (hC : PolyFuncsNamed P C) : PolyFuncsNamed P C' := by
  cases hty with
  | type_con =>
    rename_i hadd
    intro nm f xs body hf hft hxs
    rw [addKnownTypeWithError_functions_eq _ _ _ _ hadd] at hf
    exact hC nm f xs body hf hft hxs
  | type_syn => exact hC
  | type_data =>
    rename_i block md hadd
    intro nm f xs body hf hft hxs
    obtain ⟨fgen, hfgen, hlist⟩ := LContext.addMutualBlock_functions_toList hadd
    obtain ⟨hmem, hname⟩ := Lambda.Factory.getElem?_eq_some_iff_mem_toArray.mp hf
    have hmemlist : f ∈ C'.functions.toArray.toList := Array.mem_toList_iff.mpr hmem
    rw [hlist] at hmemlist
    rcases List.mem_append.mp hmemlist with hold | hnew
    · have hf0 : C.functions[nm]? = some f :=
        Lambda.Factory.getElem?_eq_some_iff_mem_toArray.mpr ⟨Array.mem_toList_iff.mp hold, hname⟩
      exact hC nm f xs body hf0 hft hxs
    · right
      have hnm : nm ∈ fgen.toArray.toList.map (·.name.name) :=
        List.mem_map.mpr ⟨f, hnew, hname⟩
      rw [genBlockFactory_names hfgen] at hnm
      unfold derivedFuncNames
      refine List.mem_flatMap.mpr ⟨.type (.data block) md, hd, ?_⟩
      simp only [Decl.funcNames, List.mem_map]
      exact ⟨⟨nm, ()⟩, ⟨nm, hnm, rfl⟩, rfl⟩
  | ax => exact hC
  | «lemma» => exact hC
  | distinct => exact hC
  | proc => exact hC
  | func =>
    rename_i fn md _ _ _ hext
    refine polyFuncsNamed_extended hC hext (fun nf hnf hne => ?_)
    have hnfeq : nf = fn.toLFunc := List.mem_singleton.mp hnf
    subst hnfeq
    unfold polyFuncNames
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    refine List.mem_flatMap.mpr ⟨.func fn md, hd, List.mem_map.mpr ⟨fn, ?_, rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_singleton_self fn, decide_eq_true hne⟩
  | recFuncBlock =>
    rename_i _ fs md _ _ _ _ _ _ hfull _ _ _ hext
    subst hfull
    refine polyFuncsNamed_extended hC hext (fun nf hnf hne => ?_)
    obtain ⟨fn, hfn, hfneq⟩ := List.mem_map.mp hnf
    subst hfneq
    unfold polyFuncNames
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    refine List.mem_flatMap.mpr ⟨.recFuncBlock fs md, hd, List.mem_map.mpr ⟨fn, ?_, rfl⟩⟩
    exact List.mem_filter.mpr ⟨hfn, decide_eq_true hne⟩

/-- Typed declarations of `P` keep `PolyFuncsNamed`. -/
theorem polyFuncsNamed_declsWellTyped {P : Program} {ts : TypeScopes} :
    ∀ {ds : List Decl} {C C' : LContext CoreLParams},
      (∀ d ∈ ds, d ∈ P.decls) → DeclsWellTyped P C ts ds C' → PolyFuncsNamed P C →
        PolyFuncsNamed P C'
  | [], _, _, _, .nil _ _, hC => hC
  | _ :: _, _, _, hsub, .cons _ _ _ _ _ _ hd hrest, hC =>
    polyFuncsNamed_declsWellTyped (fun d hd' => hsub d (List.mem_cons_of_mem _ hd')) hrest
      (polyFuncsNamed_declWellTyped (hsub _ (List.mem_cons_self ..)) hd hC)

/-! ### Where the functions of a typed context come from -/

/-- A function whose type scheme is the arrow of its signature over its type parameters, and whose
    signature names no type variable outside its parameters. -/
def SigSane (f : LFunc CoreLParams) : Prop :=
  f.type = .ok (.forAll f.typeArgs (LMonoTy.mkArrow' f.output (f.inputs.map Prod.snd))) ∧
    ∀ v ∈ LMonoTy.freeVars (LMonoTy.mkArrow' f.output (f.inputs.map Prod.snd)), v ∈ f.typeArgs

/-- A well-formed function names no type variable outside its parameters in its signature. -/
theorem closed_of_lfuncWF {f : LFunc CoreLParams} (hwf : LFuncWF f) :
    ∀ v ∈ LMonoTy.freeVars (LMonoTy.mkArrow' f.output (f.inputs.map Prod.snd)),
      v ∈ f.typeArgs := by
  intro v hv
  rcases StrataGenerators.Function.freeVars_mkArrow' _ _ v hv with hout | ⟨t, ht, hvt⟩
  · exact hwf.output_typevars_in_typeArgs hout
  · exact hwf.inputs_typevars_in_typeArgs t (by rwa [ListMap.values_eq_map_snd]) hvt

/-- A function with the signature of a well-typed function, in a context that registers `arrow`,
    has a well-formed signature. -/
theorem sigSane_of_funcWellTyped {C : LContext CoreLParams} {ts : TypeScopes} {g : Function}
    (hfw : FuncWellTyped C ts g) (harrow : C.knownTypes["arrow"]? = some 2)
    {lf : LFunc CoreLParams} (hta : lf.typeArgs = g.typeArgs) (hin : lf.inputs = g.inputs)
    (hout : lf.output = g.output) : SigSane lf := by
  have hknown : LMonoTy.knownInstance lf.output C.knownTypes = true := by
    rw [hout]
    exact LMonoTy.wellKinded_knownInstance _ _
      (hfw.signatureWellKinded g.output List.mem_cons_self)
  refine ⟨StrataGenerators.AnnotFacts.type_eq_of_sigWF harrow
    (by rw [hin]; exact hfw.inputsNodup)
    (by rw [hta]; exact hfw.typeArgsNodup) hknown, ?_⟩
  intro v hv
  rw [hta]
  refine hfw.noUndeclaredVars v ?_
  rw [hin, hout] at hv
  rw [ListMap.values_eq_map_snd]
  exact hv

/-- The function `f` named `nm` is a function of `Core.Factory`, a derived function of a datatype
    block of `ds`, or a function that `ds` declares. -/
def OriginOf (ds : List Decl) (nm : String) (f : LFunc CoreLParams) : Prop :=
  Core.Factory[nm]? = some f ∨
    (∃ block md F, Decl.type (.data block) md ∈ ds ∧ blockDerivedFactory block = some F ∧
      F[nm]? = some f) ∨
    ∃ g ∈ ds.flatMap declFuncs, g.toLFunc = f

/-- Every function of the context has a well-formed signature and an origin among `ds`. -/
def FuncOrigin (ds : List Decl) (C : LContext CoreLParams) : Prop :=
  ∀ (nm : String) (f : LFunc CoreLParams), C.functions[nm]? = some f →
    SigSane f ∧ OriginOf ds nm f

/-- More declarations keep the origin of a function. -/
theorem OriginOf.mono {ds ds' : List Decl} {nm : String} {f : LFunc CoreLParams}
    (hsub : ∀ d ∈ ds, d ∈ ds') (h : OriginOf ds nm f) : OriginOf ds' nm f := by
  rcases h with hcore | ⟨block, md, F, hd, hF, hFf⟩ | ⟨g, hg, hgf⟩
  · exact Or.inl hcore
  · exact Or.inr (Or.inl ⟨block, md, F, hsub _ hd, hF, hFf⟩)
  · obtain ⟨d, hd, hgd⟩ := List.mem_flatMap.mp hg
    exact Or.inr (Or.inr ⟨g, List.mem_flatMap.mpr ⟨d, hsub d hd, hgd⟩, hgf⟩)

/-- The initial context holds only functions of `Core.Factory`. -/
theorem funcOrigin_programContext : FuncOrigin [] programContext := by
  intro nm f hf
  have hf' : Core.Factory[nm]? = some f := hf
  refine ⟨⟨exprCtxOk_programContext.sigs nm f hf, ?_⟩, Or.inl hf'⟩
  exact closed_of_lfuncWF (Core.Factory_wf.lfuncs_wf f
    (Lambda.Factory.memToArrayOfGetElem? hf'))

/-- The known types of `programContext` register `arrow` and `bool`, and its datatypes. -/
theorem programContext_tablesKnown : programContext.DatatypesKnown ∧
    programContext.knownTypes["arrow"]? = some 2 ∧
      programContext.knownTypes["bool"]? = some 0 := by
  refine ⟨?_, simpleTyArities_programContext.arrow, simpleTyArities_programContext.bool⟩
  intro d hd
  simp [programContext, DatatypeGen.coreContext, TypeFactory.allDatatypes] at hd

/-- A typed declaration, started in a context that registers `arrow`, `bool` and its datatypes,
    keeps the origins of the functions of the context and adds the origin of each function that it
    introduces. -/
theorem funcOrigin_declWellTyped {P : Program} {C C' : LContext CoreLParams} {ts : TypeScopes}
    {d : Decl} {ds : List Decl} (hty : DeclWellTyped P C ts d C') (hdk : C.DatatypesKnown)
    (harrow : C.knownTypes["arrow"]? = some 2) (hbool : C.knownTypes["bool"]? = some 0)
    (h : FuncOrigin ds C) : FuncOrigin (ds ++ [d]) C' := by
  have hsub : ∀ d' ∈ ds, d' ∈ ds ++ [d] := fun d' hd' => List.mem_append_left _ hd'
  intro nm f hf
  rcases hty.functions_cases hf with hold | ⟨block, md, rfl, hadd⟩ | ⟨g, md, rfl, rfl⟩ |
    ⟨fs, md, g, rfl, hg, rfl⟩
  · obtain ⟨hsig, hor⟩ := h nm f hold
    exact ⟨hsig, hor.mono hsub⟩
  · obtain ⟨F, hb⟩ := blockFunctionsAdded_of_addMutualBlock hadd hdk harrow hbool
    rcases hb.no_other nm f hf with hold | hnew
    · obtain ⟨hsig, hor⟩ := h nm f hold
      exact ⟨hsig, hor.mono hsub⟩
    · have hname : f.name.name = nm :=
        (Lambda.Factory.getElem?_eq_some_iff_mem_toArray.mp hf).2
      have hwf := hb.wf f hnew
      refine ⟨⟨StrataGenerators.AnnotFacts.type_eq_of_sigWF
        (declWellTyped_knownTypes_mono hty harrow)
        (inputs_keys_nodup_of_wf hwf) hwf.typeArgs_nodup
        (hb.sigsKnown f hnew _ List.mem_cons_self), closed_of_lfuncWF hwf⟩, ?_⟩
      exact Or.inr (Or.inl ⟨block, md, F, List.mem_append_right _ (List.mem_singleton_self _),
        hb.derived, Lambda.Factory.getElem?_eq_some_iff_mem_toArray.mpr ⟨hnew, hname⟩⟩)
  · cases hty with
    | func =>
      rename_i hnonrec hfresh hfw hext
      refine ⟨sigSane_of_funcWellTyped hfw harrow rfl rfl rfl, Or.inr (Or.inr ⟨g, ?_, rfl⟩)⟩
      exact List.mem_flatMap.mpr ⟨.func g md, List.mem_append_right _ (List.mem_singleton_self _),
        List.mem_singleton_self _⟩
  · cases hty with
    | recFuncBlock Cstub _ _ _ _ stubs fullFuncs hne hfresh hnoinl hstubs hfull hextS hextF hfw
        hrec =>
      have harrowS : Cstub.knownTypes["arrow"]? = some 2 := by
        rw [hextS.knownTypes_eq]
        exact harrow
      refine ⟨sigSane_of_funcWellTyped (hfw g hg) harrowS rfl rfl rfl,
        Or.inr (Or.inr ⟨g, ?_, rfl⟩)⟩
      exact List.mem_flatMap.mpr ⟨.recFuncBlock fs md,
        List.mem_append_right _ (List.mem_singleton_self _), hg⟩

/-- Every function that `ds` declares and every derived function of a datatype block of `ds` is a
    function of the context under its name. -/
def FuncContained (ds : List Decl) (C : LContext CoreLParams) : Prop :=
  (∀ g ∈ ds.flatMap declFuncs, C.functions[g.name.name]? = some g.toLFunc) ∧
    ∀ block md, Decl.type (.data block) md ∈ ds → ∃ F, blockDerivedFactory block = some F ∧
      ∀ (nm : String) (f : LFunc CoreLParams), F[nm]? = some f → C.functions[nm]? = some f

/-- A typed declaration, started in a context that registers `arrow`, `bool` and its datatypes,
    keeps the contained functions and contains the functions that it introduces. -/
theorem funcContained_declWellTyped {P : Program} {C C' : LContext CoreLParams} {ts : TypeScopes}
    {d : Decl} {ds : List Decl} (hty : DeclWellTyped P C ts d C') (hdk : C.DatatypesKnown)
    (harrow : C.knownTypes["arrow"]? = some 2) (hbool : C.knownTypes["bool"]? = some 0)
    (h : FuncContained ds C) : FuncContained (ds ++ [d]) C' := by
  have hpres : ∀ nm f, C.functions[nm]? = some f → C'.functions[nm]? = some f :=
    fun _ _ hf => hty.preserves_functions hf
  have hflat : ∀ g, g ∈ (ds ++ [d]).flatMap declFuncs ↔ g ∈ ds.flatMap declFuncs ∨
      g ∈ declFuncs d := by
    intro g
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append]
  have hold : ∀ g ∈ ds.flatMap declFuncs, C'.functions[g.name.name]? = some g.toLFunc :=
    fun g hg => hpres _ _ (h.1 g hg)
  have hblocks : ∀ block md, Decl.type (.data block) md ∈ ds → ∃ F,
      blockDerivedFactory block = some F ∧
        ∀ (nm : String) (f : LFunc CoreLParams), F[nm]? = some f → C'.functions[nm]? = some f := by
    intro block md hmem
    obtain ⟨F, hF, hFC⟩ := h.2 block md hmem
    exact ⟨F, hF, fun nm f hf => hpres _ _ (hFC nm f hf)⟩
  have hrest : (∀ g, g ∈ declFuncs d → False) →
      (∀ block md, Decl.type (.data block) md ≠ d) → FuncContained (ds ++ [d]) C' := by
    intro hnofun hnodata
    refine ⟨fun g hg => ?_, fun block' md' hmem => ?_⟩
    · rcases (hflat g).mp hg with hg | hg
      · exact hold g hg
      · exact (hnofun g hg).elim
    · rcases List.mem_append.mp hmem with hmem | hmem
      · exact hblocks block' md' hmem
      · exact (hnodata block' md' (List.mem_singleton.mp hmem)).elim
  cases hty
  case type_data =>
    rename_i block md hadd
    obtain ⟨F, hb⟩ := blockFunctionsAdded_of_addMutualBlock hadd hdk harrow hbool
    refine ⟨fun g hg => ?_, fun block' md' hmem => ?_⟩
    · rcases (hflat g).mp hg with hg | hg
      · exact hold g hg
      · simp only [declFuncs, List.not_mem_nil] at hg
    · rcases List.mem_append.mp hmem with hmem | hmem
      · exact hblocks block' md' hmem
      · simp only [List.mem_singleton, Decl.type.injEq, TypeDecl.data.injEq] at hmem
        obtain ⟨rfl, -⟩ := hmem
        exact ⟨F, hb.derived, fun nm f hf => hb.contains_new nm f hf⟩
  case func =>
    rename_i fn md _ _ _ hext
    refine ⟨fun g hg => ?_, fun block' md' hmem => ?_⟩
    · rcases (hflat g).mp hg with hg | hg
      · exact hold g hg
      · simp only [declFuncs, List.mem_singleton] at hg
        subst hg
        obtain ⟨g', hg', hagree⟩ := hext.contains_new _ (List.mem_singleton_self _)
        rw [hagree] at hg'
        exact hg'
    · rcases List.mem_append.mp hmem with hmem | hmem
      · exact hblocks block' md' hmem
      · simp only [List.mem_singleton, reduceCtorEq] at hmem
  case recFuncBlock =>
    rename_i _ funcs md _ fullFuncs _ _ _ _ hfull _ _ _ hextF
    refine ⟨fun g hg => ?_, fun block' md' hmem => ?_⟩
    · rcases (hflat g).mp hg with hg | hg
      · exact hold g hg
      · simp only [declFuncs] at hg
        subst hfull
        obtain ⟨g', hg', hagree⟩ := hextF.contains_new g.toLFunc (List.mem_map.mpr ⟨g, hg, rfl⟩)
        rw [hagree] at hg'
        exact hg'
    · rcases List.mem_append.mp hmem with hmem | hmem
      · exact hblocks block' md' hmem
      · simp only [List.mem_singleton, reduceCtorEq] at hmem
  all_goals
    exact hrest (fun g hg => by simp only [declFuncs, List.not_mem_nil] at hg)
      (fun block md h => by cases h)

/-- The initial context contains no declared function and no derived function. -/
theorem funcContained_nil (C : LContext CoreLParams) : FuncContained [] C :=
  ⟨fun _ hg => absurd hg (by simp only [List.flatMap_nil, List.not_mem_nil, not_false_eq_true]),
    fun _ _ hmem => absurd hmem List.not_mem_nil⟩

/-- A typed list of declarations, started in a context that registers `arrow`, `bool` and its
    datatypes, gives the functions of the context their origins and contains the functions that
    the list introduces. -/
theorem funcsOk_declsWellTyped {P : Program} {ts : TypeScopes} :
    ∀ {ds acc : List Decl} {C C' : LContext CoreLParams},
      DeclsWellTyped P C ts ds C' → C.DatatypesKnown → C.knownTypes["arrow"]? = some 2 →
        C.knownTypes["bool"]? = some 0 → FuncOrigin acc C → FuncContained acc C →
          FuncOrigin (acc ++ ds) C' ∧ FuncContained (acc ++ ds) C'
  | [], acc, _, _, .nil _ _, _, _, _, hor, hcon => by
    simp only [List.append_nil]
    exact ⟨hor, hcon⟩
  | d :: ds, acc, _, _, .cons _ _ _ _ _ _ hd hrest, hdk, harrow, hbool, hor, hcon => by
    have hnext := funcsOk_declsWellTyped hrest (declWellTyped_datatypesKnown hd hdk)
      (declWellTyped_knownTypes_mono hd harrow) (declWellTyped_knownTypes_mono hd hbool)
      (funcOrigin_declWellTyped hd hdk harrow hbool hor)
      (funcContained_declWellTyped hd hdk harrow hbool hcon)
    simp only [List.append_assoc, List.singleton_append] at hnext
    exact hnext

/-- The functions of the context before a step have origins among the declarations that precede
    the step, and those declarations' functions are in the context. -/
theorem StepSetup.funcsOk {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    FuncOrigin done.flatten C ∧ FuncContained done.flatten C := by
  obtain ⟨hdk, harrow, hbool⟩ := programContext_tablesKnown
  have h := funcsOk_declsWellTyped hs.preTyped hdk harrow hbool
    funcOrigin_programContext (funcContained_nil _)
  simpa only [List.nil_append] using h

/-! ### The operator entries of the functions of a typed context -/

/-- A function that a factory finds under a name has the curried operator entry of its signature
    in the operators of the factory. -/
theorem mem_factoryOps_of_lookup {F : Factory CoreLParams} {nm : String} {fn : LFunc CoreLParams}
    (h : F[nm]? = some fn) :
    (nm, LMonoTy.mkArrow' fn.output (fn.inputs.map Prod.snd)) ∈ (factoryOps F).ops := by
  have hmem := (Lambda.Factory.getElem?_eq_some_iff_mem_toArray.mp h)
  obtain ⟨hmem, hname⟩ := hmem
  unfold factoryOps
  simp only [OpCtx.ops_ofList, List.mem_filterMap]
  exact ⟨fn, Array.mem_toList_iff.mpr hmem, by rw [hname]⟩

/-- A function that a factory finds under a name has the scheme entry of its signature in the
    polymorphic operators of the factory. -/
theorem mem_factoryPolyOps_of_lookup {F : Factory CoreLParams} {nm : String}
    {fn : LFunc CoreLParams} (h : F[nm]? = some fn) :
    (nm, LTy.forAll fn.typeArgs (LMonoTy.mkArrow' fn.output (fn.inputs.map Prod.snd))) ∈
      factoryPolyOps F := by
  have hmem := (Lambda.Factory.getElem?_eq_some_iff_mem_toArray.mp h)
  obtain ⟨hmem, hname⟩ := hmem
  unfold factoryPolyOps
  simp only [List.mem_filterMap]
  exact ⟨fn, Array.mem_toList_iff.mpr hmem, by rw [hname]⟩

/-- The all-families selection admits every family of derived operators. -/
theorem allFamilies_admits (k : DerivedOpFamily) : allFamilies.admits k = true := by
  cases k <;> rfl

/-- A derived scheme of a block under the families `famOf elim` is one under all families too. -/
theorem mem_adtDerivedPolyOps_allFamilies {block : MutualDatatype Unit} {p : String × LTy}
    (h : p ∈ adtDerivedPolyOps block (famOf elim)) : p ∈ adtDerivedPolyOps block allFamilies := by
  unfold adtDerivedPolyOps at h ⊢
  cases hF : blockDerivedFactory block with
  | none => simp only [hF, List.not_mem_nil] at h
  | some F =>
    simp only [hF, List.mem_filter, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, allFamilies_admits _, h.2.2⟩

/-- An eliminator name of a datatype block that `ds` declares is an eliminator name of `ds`. -/
theorem mem_elimFuncNames {ds : List Decl} {block : MutualDatatype Unit} {md : MetaData Expression}
    (hd : Decl.type (.data block) md ∈ ds) {nm : String}
    (h : nm ∈ block.map fun dt => (Lambda.elimFuncName dt).name) : nm ∈ elimFuncNames ds :=
  List.mem_flatMap.mpr ⟨_, hd, h⟩

/-- The families `famOf elim` admit the derived function `nm` of `block` when `elim` holds or
    `nm` names no eliminator of the block. -/
theorem famOf_admits {block : MutualDatatype Unit} {nm : String}
    (hallow : elim = true ∨ nm ∉ block.map fun dt => (Lambda.elimFuncName dt).name) :
    (famOf elim).admits (classifyDerivedOp block nm) = true := by
  unfold classifyDerivedOp
  by_cases helim : block.any (fun d => (Lambda.elimFuncName (IDMeta := Unit) d).name == nm) = true
  · simp only [helim, ↓reduceIte]
    rcases hallow with htrue | hnot
    · exact htrue
    · obtain ⟨d, hd, hdn⟩ := List.any_eq_true.mp helim
      exact absurd (List.mem_map.mpr ⟨d, hd, beq_iff_eq.mp hdn⟩) hnot
  · simp only [helim, Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals rfl

/-- A derived function of a block that has type parameters has its scheme among the derived
    schemes of the block under the families `famOf elim`, unless it is an eliminator of the block
    and `elim` is false. -/
theorem mem_adtDerivedPolyOps_of_lookup {block : MutualDatatype Unit} {F : Factory CoreLParams}
    {nm : String} {f : LFunc CoreLParams} (hF : blockDerivedFactory block = some F)
    (hFf : F[nm]? = some f) (hxs : f.typeArgs ≠ [])
    (hallow : elim = true ∨ nm ∉ block.map fun dt => (Lambda.elimFuncName dt).name) :
    (nm, LTy.forAll f.typeArgs (LMonoTy.mkArrow' f.output (f.inputs.map Prod.snd))) ∈
      adtDerivedPolyOps block (famOf elim) := by
  unfold adtDerivedPolyOps
  rw [hF]
  refine List.mem_filter.mpr ⟨mem_factoryPolyOps_of_lookup hFf, ?_⟩
  have hnonempty : f.typeArgs.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr hxs
  simp only [famOf_admits hallow, polySchemeVars, hnonempty, Bool.not_false, Bool.and_self]

/-- A derived function of a datatype block that is named as an eliminator of the block has type
    parameters: an eliminator quantifies over one result type variable for each datatype of the
    block. -/
private theorem typeArgs_ne_nil_of_elim_lookup {block : MutualDatatype Unit}
    {F : Factory CoreLParams} {nm : String} {f : LFunc CoreLParams}
    (hF : blockDerivedFactory block = some F) (hFf : F[nm]? = some f)
    (hm : nm ∈ block.map fun dt => (Lambda.elimFuncName dt).name) : f.typeArgs ≠ [] := by
  obtain ⟨dt, hdt, hdtn⟩ := List.mem_map.mp hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hdt
  have hgen : @Lambda.genBlockFactory LExprParams' _ instInhabitedPUnit _ _ block = .ok F := by
    unfold blockDerivedFactory at hF
    cases hres : @Lambda.genBlockFactory LExprParams' _ instInhabitedPUnit _ _ block with
    | error _ =>
      rw [hres] at hF
      simp [Except.toOption] at hF
    | ok G =>
      rw [hres] at hF
      simp only [Except.toOption, Option.some.injEq] at hF
      rw [hF]
  have hlt : i < (Lambda.elimFuncs (T := LExprParams') block default).length := by
    simp only [Lambda.elimFuncs, List.length_mapIdx]
    exact (List.getElem?_eq_some_iff.1 hi).1
  have hfe := List.getElem?_eq_getElem hlt
  have hne : block.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hdt)
  simp only [Lambda.genBlockFactory, hne, Bool.false_eq_true, ↓reduceIte,
    Lambda.FactoryG.tryAddAll] at hgen
  rw [← Array.foldlM_toList] at hgen
  obtain ⟨-, hnew, -⟩ := foldlM_tryPush_lookup _ _ F hgen
  have hlook := hnew _ (Array.mem_toList_iff.mpr (List.mem_toArray.mpr (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.getElem_mem hlt)))))))
  obtain ⟨d, hd, hname, -⟩ := getElem?_elimFuncs hfe
  rw [hi] at hd
  cases hd
  rw [hname, hdtn, hFf, Option.some.injEq] at hlook
  rw [hlook]
  simp only [Lambda.elimFuncs, List.getElem_mapIdx]
  intro hnil
  have hlen := elimRetTyVars_length block
  rw [(List.append_eq_nil_iff.mp hnil).1, List.length_nil] at hlen
  exact List.ne_nil_of_mem hdt (List.eq_nil_of_length_eq_zero hlen.symm)

/-- A function without type parameters that has an origin among `ds` has its monomorphic operator
    entry among the entries of the factory of Core, the derived operators of a datatype block of
    `ds` under `famOf elim`, or the entries of the functions that `ds` declares. -/
theorem OriginOf.opEntry {ds : List Decl} {nm : String} {f : LFunc CoreLParams}
    (hor : OriginOf ds nm f) (hname : f.name.name = nm) (hxs : f.typeArgs = []) :
    (nm, LMonoTy.mkArrow' f.output (f.inputs.map Prod.snd)) ∈ coreMonoOps.ops ∨
    (∃ block md, Decl.type (.data block) md ∈ ds ∧
      (nm, LMonoTy.mkArrow' f.output (f.inputs.map Prod.snd)) ∈ adtDerivedOps block (famOf elim)) ∨
    ∃ g ∈ ds.flatMap declFuncs,
      funcOpEntry g = some (nm, LMonoTy.mkArrow' f.output (f.inputs.map Prod.snd)) := by
  rcases hor with hcore | ⟨block, md, F, hd, hF, hFf⟩ | ⟨g, hg, hgf⟩
  · exact Or.inl (mem_factoryOps_of_lookup hcore)
  · refine Or.inr (Or.inl ⟨block, md, hd, ?_⟩)
    unfold adtDerivedOps
    rw [hF]
    have hnotElim : nm ∉ block.map fun dt => (Lambda.elimFuncName dt).name :=
      fun hm => typeArgs_ne_nil_of_elim_lookup hF hFf hm hxs
    exact List.mem_filter.mpr ⟨mem_factoryOps_of_lookup hFf, famOf_admits (Or.inr hnotElim)⟩
  · refine Or.inr (Or.inr ⟨g, hg, ?_⟩)
    subst hgf
    have hxs' : g.typeArgs = [] := hxs
    have hname' : g.name.name = nm := hname
    simp only [funcOpEntry, funcCurriedTy, hxs', hname', List.isEmpty_nil, if_true]
    rfl

/-- A function with type parameters that has an origin among `ds`, and that is no eliminator of
    `ds` unless `elim` holds, has its polymorphic operator entry among the entries of the factory
    of Core, the derived schemes of a datatype block of `ds` under `famOf elim`, or the entries of
    the functions that `ds` declares. -/
theorem OriginOf.polyEntry {ds : List Decl} {nm : String} {f : LFunc CoreLParams}
    (hor : OriginOf ds nm f) (hname : f.name.name = nm) (hxs : f.typeArgs ≠ [])
    (hallow : elim = true ∨ nm ∉ elimFuncNames ds) :
    (nm, LTy.forAll f.typeArgs (LMonoTy.mkArrow' f.output (f.inputs.map Prod.snd))) ∈
      corePolyOps ∨
    (∃ block md, Decl.type (.data block) md ∈ ds ∧
      (nm, LTy.forAll f.typeArgs (LMonoTy.mkArrow' f.output (f.inputs.map Prod.snd))) ∈
        adtDerivedPolyOps block (famOf elim)) ∨
    ∃ g ∈ ds.flatMap declFuncs,
      funcPolyOpEntry g =
        some (nm, LTy.forAll f.typeArgs (LMonoTy.mkArrow' f.output (f.inputs.map Prod.snd))) := by
  rcases hor with hcore | ⟨block, md, F, hd, hF, hFf⟩ | ⟨g, hg, hgf⟩
  · refine Or.inl ?_
    obtain ⟨hmem, hname'⟩ := Lambda.Factory.getElem?_eq_some_iff_mem_toArray.mp hcore
    unfold corePolyOps
    simp only [List.mem_filterMap]
    refine ⟨f, Array.mem_toList_iff.mpr hmem, ?_⟩
    have hnonempty : f.typeArgs.isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr hxs
    simp only [hnonempty, Bool.false_eq_true, if_false, hname']
  · exact Or.inr (Or.inl ⟨block, md, hd, mem_adtDerivedPolyOps_of_lookup hF hFf hxs
      (hallow.imp id fun hnot hm => hnot (mem_elimFuncNames hd hm))⟩)
  · refine Or.inr (Or.inr ⟨g, hg, ?_⟩)
    subst hgf
    have hname' : g.name.name = nm := hname
    have hnonempty : g.typeArgs.isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr hxs
    simp only [funcPolyOpEntry, funcCurriedTy, hnonempty, hname', Bool.false_eq_true, if_false]
    rfl

/-! ### The generator contexts against the functions of a typed context -/

/-- A monomorphic function of the context is an operator of the state at its curried type, and
    that type names no type variable. -/
theorem StateAgrees.monoOps_of_origin {done : List (List Decl)} {C : LContext CoreLParams}
    {s : GenState} (hag : StateAgrees (famOf elim) done C s) (hfun : FuncOrigin done.flatten C)
    {nm : String} {f : LFunc CoreLParams} {body : LMonoTy} (S : Lambda.Subst)
    (hf : C.functions[nm]? = some f) (hty : f.type = .ok (.forAll [] body)) :
    (nm, LMonoTy.subst S body) ∈ s.octx.ops ∧ LMonoTy.freeVars body = [] := by
  obtain ⟨⟨hsig, hclosed⟩, hor⟩ := hfun nm f hf
  rw [hsig] at hty
  simp only [Except.ok.injEq, LTy.forAll.injEq] at hty
  obtain ⟨hxs, hbody⟩ := hty
  have hfree : body.freeVars = [] := by
    rw [← hbody]
    refine List.eq_nil_iff_forall_not_mem.mpr fun v hv => ?_
    have hv' := hclosed v hv
    rw [hxs] at hv'
    exact absurd hv' List.not_mem_nil
  have hname : f.name.name = nm := (Lambda.Factory.getElem?_eq_some_iff_mem_toArray.mp hf).2
  refine ⟨?_, hfree⟩
  rw [LMonoTy.subst_ground S body hfree, hag.octx, ← hbody]
  rcases hor.opEntry hname hxs with h | ⟨block, md, hd, h⟩ | ⟨g, hg, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨block, md, hd, h⟩)
  · exact Or.inr (Or.inr ⟨g, hg, h⟩)

/-- A function of the context with type parameters, which is no eliminator unless `elim` holds,
    has its scheme among the polymorphic operators of the state. -/
theorem StateAgrees.pctx_of_origin {done : List (List Decl)} {C : LContext CoreLParams}
    {s : GenState} (hag : StateAgrees (famOf elim) done C s) (hfun : FuncOrigin done.flatten C)
    {nm : String} {f : LFunc CoreLParams} {xs : List TyIdentifier} {body : LMonoTy}
    (hf : C.functions[nm]? = some f) (hty : f.type = .ok (.forAll xs body)) (hxs : xs ≠ [])
    (hallow : elim = true ∨ nm ∉ elimFuncNames done.flatten) :
    (nm, LTy.forAll xs body) ∈ s.pctx := by
  obtain ⟨⟨hsig, -⟩, hor⟩ := hfun nm f hf
  rw [hsig] at hty
  simp only [Except.ok.injEq] at hty
  rw [← hty]
  rw [← (LTy.forAll.inj hty).1] at hxs
  have hname : f.name.name = nm := (Lambda.Factory.getElem?_eq_some_iff_mem_toArray.mp hf).2
  rw [hag.pctx]
  rcases hor.polyEntry hname hxs hallow with h | ⟨block, md, hd, h⟩ | ⟨g, hg, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨block, md, hd, h⟩)
  · exact Or.inr (Or.inr ⟨g, hg, h⟩)

/-- Every scheme of the polymorphic operators of the state names no type variable outside its
    parameters, when the functions of the context have origins and contain those of the
    declarations. -/
theorem StateAgrees.pctx_closed {done : List (List Decl)} {C : LContext CoreLParams}
    {s : GenState} (hag : StateAgrees (famOf elim) done C s) (hfun : FuncOrigin done.flatten C)
    (hcon : FuncContained done.flatten C) (nm : String) (xs : List TyIdentifier)
    (body : LMonoTy) (hp : (nm, LTy.forAll xs body) ∈ s.pctx) : ∀ v ∈ body.freeVars, v ∈ xs := by
  rcases (hag.pctx _).mp hp with hcore | ⟨block, md, hd, hder⟩ | ⟨g, hg, hgp⟩
  · exact corePolyOps_closed _ hcore
  · obtain ⟨F, hF, hFC⟩ := hcon.2 block md hd
    have hfp := mem_adtDerivedPolyOps hF hder
    simp only [factoryPolyOps, List.mem_filterMap, Option.some.injEq, Prod.mk.injEq,
      LTy.forAll.injEq] at hfp
    obtain ⟨fn, hfn, rfl, rfl, rfl⟩ := hfp
    have hlook : F[fn.name.name]? = some fn :=
      Lambda.Factory.getElem?_eq_some_iff_mem_toArray.mpr ⟨Array.mem_toList_iff.mp hfn, rfl⟩
    exact (hfun _ fn (hFC _ fn hlook)).1.2
  · have hlook := hcon.1 g hg
    have hsane := (hfun _ _ hlook).1.2
    simp only [funcPolyOpEntry, funcCurriedTy] at hgp
    split at hgp
    · simp only [reduceCtorEq] at hgp
    · simp only [Option.some.injEq, Prod.mk.injEq, LTy.forAll.injEq] at hgp
      obtain ⟨-, rfl, rfl⟩ := hgp
      exact hsane

/-- A derived scheme of the state is a scheme of its polymorphic operators. -/
theorem StateAgrees.derivedPctx_sub {done : List (List Decl)} {C : LContext CoreLParams}
    {s : GenState} (hag : StateAgrees (famOf elim) done C s) {p : String × LTy}
    (hp : p ∈ s.derivedPctx) : p ∈ s.pctx := by
  obtain ⟨block, md, hd, h⟩ := (hag.derivedPctx p).mp hp
  exact (hag.pctx p).mpr (Or.inr (Or.inl ⟨block, md, hd, h⟩))

/-- The declarations of the program are typed from the initial context. -/
theorem StepSetup.progTyped {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    ∃ Cfin, DeclsWellTyped P programContext [] P.decls Cfin := by
  obtain ⟨rest, Cfin, hpos, hrest⟩ := hs.afterTyped
  refine ⟨Cfin, ?_⟩
  rw [hpos, List.append_assoc]
  exact DeclsWellTyped.append hs.preTyped (DeclsWellTyped.append hs.typed hrest)

/-- A name of a derived function of a datatype of the program is not a function of the factory of
    Core and not the name of a function that the program declares. -/
theorem StepSetup.derivedName_unclashed {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {nm : String}
    (hnm : nm ∈ derivedFuncNames P) :
    Core.Factory[nm]? = none ∧ ∀ f ∈ P.decls.flatMap declFuncs, f.name.name ≠ nm := by
  obtain ⟨Cfin, hprog⟩ := hs.progTyped
  unfold derivedFuncNames at hnm
  obtain ⟨d, hd, hmem⟩ := List.mem_flatMap.mp hnm
  have hdata : ∃ block md, d = Decl.type (.data block) md := by
    split at hmem
    · rename_i block md
      exact ⟨block, md, rfl⟩
    · exact absurd hmem List.not_mem_nil
  obtain ⟨block, md, rfl⟩ := hdata
  simp only [List.mem_map] at hmem
  obtain ⟨n, hn, rfl⟩ := hmem
  have hfresh := declsWellTyped_funcNames_fresh hprog _ hd n hn
  refine ⟨?_, fun f hf hfn => ?_⟩
  · cases hlook : Core.Factory[n.name]? with
    | none => rfl
    | some fn =>
      exact absurd (Lambda.FactoryG.getElem?_some_implies_mem hlook) hfresh
  · obtain ⟨d', hd', hfd⟩ := List.mem_flatMap.mp hf
    have hfnames : f.name ∈ d'.funcNames := by
      cases d' with
      | func f' md' =>
        simp only [declFuncs, List.mem_singleton] at hfd
        subst hfd
        exact List.mem_singleton_self _
      | recFuncBlock fs md' =>
        simp only [declFuncs] at hfd
        exact List.mem_map.mpr ⟨f, hfd, rfl⟩
      | _ => simp only [declFuncs, List.not_mem_nil] at hfd
    have hne : Decl.type (.data block) md ≠ d' := by
      intro heq
      subst heq
      simp only [declFuncs, List.not_mem_nil] at hfd
    have hfeq : f.name = n := by
      cases hf1 : f.name
      cases hn1 : n
      simp only [hf1, hn1] at hfn ⊢
      simp only [hfn]
    rw [hfeq] at hfnames
    exact declsWellTyped_funcNames_disjoint hprog _ hd d' hd' hne n hn hfnames

/-- A name that is no eliminator of a datatype of the program is no eliminator of a datatype of an
    earlier step. -/
theorem StepSetup.elimAllowed_done {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {nm : String}
    (hallow : elim = true ∨ nm ∉ elimFuncNames P.decls) :
    elim = true ∨ nm ∉ elimFuncNames done.flatten := by
  refine hallow.imp id fun hnot hm => hnot ?_
  obtain ⟨d, hd, hdm⟩ := List.mem_flatMap.mp hm
  exact List.mem_flatMap.mpr ⟨d, hs.mem_program (List.mem_append_left _ hd), hdm⟩

/-- A function of the context with type parameters, named as a derived function of the program and
    no eliminator unless `elim` holds, has its scheme among the derived schemes of the state. -/
theorem StepSetup.derivedPctx_of_lookup {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {nm : String}
    {f : LFunc CoreLParams} {xs : List TyIdentifier} {body : LMonoTy}
    (hf : C.functions[nm]? = some f) (hty : f.type = .ok (.forAll xs body)) (hxs : xs ≠ [])
    (hoff : nm ∈ derivedFuncNames P) (hallow : elim = true ∨ nm ∉ elimFuncNames P.decls) :
    (nm, LTy.forAll xs body) ∈ s.derivedPctx := by
  obtain ⟨hfun, -⟩ := hs.funcsOk
  obtain ⟨⟨hsig, -⟩, hor⟩ := hfun nm f hf
  obtain ⟨hcore, hdecl⟩ := hs.derivedName_unclashed hoff
  rw [hsig] at hty
  simp only [Except.ok.injEq] at hty
  rw [← hty]
  rw [← (LTy.forAll.inj hty).1] at hxs
  rw [hs.agrees.derivedPctx]
  rcases hor with hcl | ⟨block, md, F, hd, hF, hFf⟩ | ⟨g', hg', hgf⟩
  · rw [hcl] at hcore
    exact absurd hcore (by simp only [reduceCtorEq, not_false_eq_true])
  · exact ⟨block, md, hd, mem_adtDerivedPolyOps_of_lookup hF hFf hxs
      ((hs.elimAllowed_done hallow).imp id fun hnot hm => hnot (mem_elimFuncNames hd hm))⟩
  · exfalso
    obtain ⟨d, hd, hgd⟩ := List.mem_flatMap.mp hg'
    have hdP : d ∈ P.decls :=
      hs.mem_program (List.mem_append_left _ hd)
    refine hdecl g' (List.mem_flatMap.mpr ⟨d, hdP, hgd⟩) ?_
    have hname : f.name.name = nm := (Lambda.Factory.getElem?_eq_some_iff_mem_toArray.mp hf).2
    rw [← hgf] at hname
    exact hname

/-! ### The shared expression core -/

/-- The generator contexts `fctx`, `octx` and `pctx` offer what the typing context `C` and the
    variable scopes `ts` declare: every variable of `ts` at its type, every instance of a function
    of `C` without type parameters as a monomorphic operator, and every function of `C` with type
    parameters that `offered` and `allowed` admit as a polymorphic operator with its scheme. -/
structure GenCtxAgrees (C : LContext CoreLParams) (ts : TypeScopes) (fctx : FVarCtx)
    (octx : OpCtx) (pctx : PolyOpCtx) (offered allowed : String → Prop) : Prop where
  /-- A variable declared at a monotype is a variable of `fctx` at that type. -/
  fvars : ∀ (x : Expression.Ident) (ann : LMonoTy),
    ts.find? x = some (.forAll [] ann) → (x.name, ann) ∈ fctx
  /-- A function without type parameters is an operator of `octx` at its type. -/
  monoOps : ∀ (nm : String) (f : LFunc CoreLParams) (body : LMonoTy) (S : Lambda.Subst),
    C.functions[nm]? = some f → f.type = .ok (.forAll [] body) →
      (nm, LMonoTy.subst S body) ∈ octx.ops
  /-- A function with type parameters that both `offered` and `allowed` admit is an operator of
      `pctx` with its scheme. -/
  polyOps : ∀ (nm : String) (f : LFunc CoreLParams) (xs : List TyIdentifier) (body : LMonoTy),
    C.functions[nm]? = some f → f.type = .ok (.forAll xs body) → xs ≠ [] → offered nm →
      allowed nm → (nm, LTy.forAll xs body) ∈ pctx
  /-- Every scheme of `pctx` names no type variable outside its parameters. -/
  polyClosed : ∀ (nm : String) (xs : List TyIdentifier) (body : LMonoTy),
    (nm, LTy.forAll xs body) ∈ pctx → ∀ v ∈ body.freeVars, v ∈ xs
  /-- The operator context holds an operator, so the context has a generable type. -/
  opsNonempty : octx.ops ≠ []

/-- Each free variable and operator of an expression that names only allowed operators is
    drawable (`allVarsInCtxP maxPolyArity`) above the expression's depth, when the generator
    contexts agree with the typing context and `maxPolyArity` bounds the arity of each scheme of
    `pctx` that the expression names. -/
theorem allVarsInCtxP_of_scope {C : LContext CoreLParams} {ts : TypeScopes} {fctx : FVarCtx}
    {octx : OpCtx} {pctx : PolyOpCtx} {offered allowed : String → Prop}
    (hag : GenCtxAgrees C ts fctx octx pctx offered allowed) {tv : List TyIdentifier} {n : Nat}
    {bctx : BVarCtx} {e : Expression.Expr} (hats : AllTypesSimple tv n bctx e)
    (hfv : ∀ x ann, (x, some ann) ∈ LExpr.freeVars e → ts.find? x = some (.forAll [] ann))
    (hops : ∀ o ty, (o, ty) ∈ LExpr.opAnnots e →
      ∃ f xs body, C.functions[o.name]? = some f ∧ f.type = .ok (.forAll xs body) ∧
        ∃ S, ty = LMonoTy.subst S body)
    (hoff : exprAllSub (fun s => ∀ o, exprSpine s = (some o, 0) →
      (∃ f xs body, C.functions[o]? = some f ∧ f.type = .ok (.forAll xs body) ∧ xs ≠ []) →
        offered o) e)
    (hallow : exprAllSub (fun s => ∀ o, exprSpine s = (some o, 0) → allowed o) e)
    {maxPolyArity : Nat} (hpoly : PolyOpArityOk pctx maxPolyArity e) :
    ∀ d, termDepth bctx e + 1 ≤ d → allVarsInCtxP maxPolyArity fctx octx pctx d bctx e := by
  unfold PolyOpArityOk at hpoly
  revert hfv hops hoff hallow hpoly
  induction hats with
  | boolConst => intro _ _ _ _ _ d _; simp only [allVarsInCtxP]
  | intConst => intro _ _ _ _ _ d _; simp only [allVarsInCtxP]
  | strConst => intro _ _ _ _ _ d _; simp only [allVarsInCtxP]
  | strConstOf => intro _ _ _ _ _ d _; simp only [allVarsInCtxP]
  | rationalConst => intro _ _ _ _ _ d _; simp only [allVarsInCtxP]
  | bitvecConst => intro _ _ _ _ _ d _; simp only [allVarsInCtxP]
  | bvar => intro _ _ _ _ _ d _; simp only [allVarsInCtxP]
  | fvar =>
    intro hfv hops hoff hallow hpoly d hd
    rename_i x ann
    have hdecl : ts.find? x = some (.forAll [] ann) := by
      apply hfv x ann
      simp only [LExpr.freeVars_read_identifier, List.mem_singleton]
    exact hag.fvars x ann hdecl
  | op =>
    intro hfv hops hoff hallow hpoly d hd
    rename_i o ty
    simp only [termDepth] at hd
    obtain ⟨f, xs, body, hf, hft, S, hS⟩ : ∃ f xs body, C.functions[o.name]? = some f ∧
        f.type = .ok (.forAll xs body) ∧ ∃ S, ty = LMonoTy.subst S body := by
      apply hops o ty
      simp only [LExpr.opAnnots, Option.toList, List.map_cons, List.map_nil, List.mem_singleton]
    by_cases hxs : xs = []
    · subst hxs
      left
      rw [hS]
      exact hag.monoOps o.name f body S hf hft
    · right
      refine ⟨hd, ?_⟩
      have hoffo : offered o.name := hoff o.name rfl ⟨f, xs, body, hf, hft, hxs⟩
      have hmem := hag.polyOps o.name f xs body hf hft hxs hoffo (hallow o.name rfl)
      have harity : schemeArity body ≤ maxPolyArity := hpoly o.name rfl xs body hmem
      rw [hS]
      exact polyLeafAt_of_scheme fctx octx pctx _ o.name xs body S hmem
        (hag.polyClosed o.name xs body hmem) harity
        (generableTypesFromCtx_ne_nil _ fctx octx hag.opsNonempty)
  | abs hty hbody ih =>
    intro hfv hops hoff hallow hpoly d hd
    simp only [termDepth] at hd
    exact ih (fun x ann h => hfv x ann (by rwa [LExpr.freeVars_abs]))
      (fun o ty h => hops o ty (by rwa [LExpr.opAnnots_abs])) hoff.2 hallow.2 hpoly.2 (d - 1)
      (by omega)
  | ite hc ht he ih1 ih2 ih3 =>
    intro hfv hops hoff hallow hpoly d hd
    simp only [termDepth] at hd
    refine ⟨ih1 ?_ ?_ hoff.2.1 hallow.2.1 hpoly.2.1 (d - 1) (by omega),
      ih2 ?_ ?_ hoff.2.2.1 hallow.2.2.1 hpoly.2.2.1 (d - 1) (by omega),
      ih3 ?_ ?_ hoff.2.2.2 hallow.2.2.2 hpoly.2.2.2 (d - 1) (by omega)⟩
    · intro x ann h
      apply hfv x ann
      simp only [LExpr.freeVars, List.mem_append]
      exact Or.inl (Or.inl h)
    · intro o ty h
      apply hops o ty
      simp only [LExpr.opAnnots, List.mem_append]
      exact Or.inl (Or.inl h)
    · intro x ann h
      apply hfv x ann
      simp only [LExpr.freeVars, List.mem_append]
      exact Or.inl (Or.inr h)
    · intro o ty h
      apply hops o ty
      simp only [LExpr.opAnnots, List.mem_append]
      exact Or.inl (Or.inr h)
    · intro x ann h
      apply hfv x ann
      simp only [LExpr.freeVars, List.mem_append]
      exact Or.inr h
    · intro o ty h
      apply hops o ty
      simp only [LExpr.opAnnots, List.mem_append]
      exact Or.inr h
  | app τ' hwt hty hfn harg ih1 ih2 | eq τ' h1 h2 hty ha hb ih1 ih2
    | quant hty τtr hmemtr hwt htr hbody ih1 ih2 =>
    intro hfv hops hoff hallow hpoly d hd
    simp only [termDepth] at hd
    refine ⟨ih1 ?_ ?_ hoff.2.1 hallow.2.1 hpoly.2.1 (d - 1) (by omega),
      ih2 ?_ ?_ hoff.2.2 hallow.2.2 hpoly.2.2 (d - 1) (by omega)⟩
    · intro x ann h
      apply hfv x ann
      simp only [LExpr.freeVars, List.mem_append]
      exact Or.inl h
    · intro o ty h
      apply hops o ty
      simp only [LExpr.opAnnots, List.mem_append]
      exact Or.inl h
    · intro x ann h
      apply hfv x ann
      simp only [LExpr.freeVars, List.mem_append]
      exact Or.inr h
    · intro o ty h
      apply hops o ty
      simp only [LExpr.opAnnots, List.mem_append]
      exact Or.inr h

/-- **The shared expression core.** A well-typed expression of the generator's shape, at any type,
    that names only allowed, offered operators is reached by `genLExpr` at every large enough
    depth, at any arity cap `maxPolyArity` that bounds each scheme of `pctx` it names. -/
theorem eventually_genLExpr_of_scope {C : LContext CoreLParams} {ts : TypeScopes}
    {fctx : FVarCtx} {octx : OpCtx} {pctx : PolyOpCtx} {offered allowed : String → Prop}
    (hag : GenCtxAgrees C ts fctx octx pctx offered allowed) {tv : List TyIdentifier}
    {e : Expression.Expr} {τ : LMonoTy} (htype : LExpr.HasTypeA [] e τ)
    (hscopes : ScopesAnnotAgree C ts e) (hshape : ExprShaped tv e)
    (hoff : exprAllSub (fun s => ∀ o, exprSpine s = (some o, 0) →
      (∃ f xs body, C.functions[o]? = some f ∧ f.type = .ok (.forAll xs body) ∧ xs ≠ []) →
        offered o) e)
    (hallow : exprAllSub (fun s => ∀ o, exprSpine s = (some o, 0) → allowed o) e)
    {maxPolyArity : Nat} (hpoly : PolyOpArityOk pctx maxPolyArity e) :
    Eventually fun N => e ∈ SPMF.support
      (genLExpr (G := SPMF) (maxPolyArity := maxPolyArity) fctx octx pctx tv [] N τ) := by
  obtain ⟨hnames, m, hm⟩ := hshape
  have hvars := allVarsInCtxP_of_scope hag hm hscopes.fvarsDeclared hscopes.opsInstantiate hoff
    hallow hpoly
  refine ⟨max m (termDepth [] e + 1), fun N hN => ?_⟩
  have hN1 : m ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : termDepth [] e + 1 ≤ N := le_trans (le_max_right _ _) hN
  exact genLExprBase_mem_genLExpr fctx octx pctx tv [] N τ maxPolyArity e
    (genLExprBase_complete_poly fctx octx pctx tv [] N τ e htype hnames (hvars N hN2)
      (allTypesSimple_mono_le tv m N [] e hN1 hm) (by omega))

/-- The functions of the contexts before and after the group of a step that have type parameters
    are named by `polyFuncNames P` or are derived functions of datatypes. -/
theorem StepSetup.polyFuncsNamed {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    PolyFuncsNamed P C ∧ PolyFuncsNamed P C' := by
  have hpre : PolyFuncsNamed P C :=
    polyFuncsNamed_declsWellTyped (fun d hd => hs.mem_program (List.mem_append_left _ hd))
      hs.preTyped (polyFuncsNamed_programContext P)
  exact ⟨hpre, polyFuncsNamed_declsWellTyped
    (fun d hd => hs.mem_program (List.mem_append_right _ hd)) hs.typed hpre⟩

/-- An expression whose polymorphic functions are all derived or allowed by `blk`, over a context
    whose functions with type parameters are named or derived, uses only offered functions with
    type parameters when every derived function and every function allowed by `blk` is offered. -/
theorem exprAllSub_offered_of_derived {P : Program} {C : LContext CoreLParams}
    {offered blk : String → Prop} (hC : PolyFuncsNamed P C)
    (hoff : ∀ o, o ∈ derivedFuncNames P ∨ blk o → offered o) {e : Expression.Expr}
    (hder : PolyOpsDerivedOr P blk e) :
    exprAllSub (fun s => ∀ o, exprSpine s = (some o, 0) →
      (∃ f xs body, C.functions[o]? = some f ∧ f.type = .ok (.forAll xs body) ∧ xs ≠ []) →
        offered o) e := by
  refine exprAllSub_mono (fun s' hs' o ho hpoly => ?_) e hder
  obtain ⟨f, xs, body, hf, hft, hxs⟩ := hpoly
  rcases hC o f xs body hf hft hxs with hpn | hdv
  · exact hoff o (hs' o ho hpn)
  · exact hoff o (Or.inl hdv)

/-- Every function with type parameters that an expression names is offered, over a context whose
    functions with type parameters all belong to the program, when every derived function and
    every function satisfying `blk` is offered, every function is offered if `allBody` holds, and
    otherwise the expression uses only polymorphic functions that are derived or satisfy `blk`. -/
theorem exprAllSub_offered_of_body {P : Program} {C : LContext CoreLParams}
    {offered blk : String → Prop} (hC : PolyFuncsNamed P C)
    (hoff : ∀ o, (allBody = true ∨ o ∈ derivedFuncNames P) ∨ blk o → offered o)
    {e : Expression.Expr}
    (hder : allBody = true ∨ PolyOpsDerivedOr P blk e) :
    exprAllSub (fun s => ∀ o, exprSpine s = (some o, 0) →
      (∃ f xs body, C.functions[o]? = some f ∧ f.type = .ok (.forAll xs body) ∧ xs ≠ []) →
        offered o) e := by
  rcases hder with htrue | hder
  · exact exprAllSub_of_forall (fun _ o _ _ => hoff o (Or.inl (Or.inl htrue))) e
  · exact exprAllSub_offered_of_derived hC (fun o ho => hoff o (ho.imp_left Or.inr)) hder

/-- The polymorphic operators of the state's derived context are schemes of the program. -/
theorem StepSetup.derivedPctx_subset {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    ∀ p ∈ s.derivedPctx, p ∈ polyOpSchemes P := by
  intro p hp
  obtain ⟨block, md, hd, hpb⟩ := (hs.agrees.derivedPctx p).mp hp
  have hdP : Decl.type (.data block) md ∈ P.decls :=
    hs.mem_program (List.mem_append_left _ hd)
  unfold polyOpSchemes
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  exact List.mem_flatMap.mpr ⟨_, hdP, mem_adtDerivedPolyOps_allFamilies hpb⟩

/-- The polymorphic operators of the state are schemes of the program. -/
theorem StepSetup.pctx_subset {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    ∀ p ∈ s.pctx, p ∈ polyOpSchemes P := by
  intro p hp
  have hsub : ∀ d ∈ done.flatten, d ∈ P.decls := fun d hd =>
    hs.mem_program (List.mem_append_left _ hd)
  rcases (hs.agrees.pctx p).mp hp with hcore | ⟨block, md, hd, hpb⟩ | ⟨f, hf, hfe⟩
  · unfold polyOpSchemes
    exact List.mem_append_left _ (List.mem_append_left _ hcore)
  · exact hs.derivedPctx_subset p ((hs.agrees.derivedPctx p).mpr ⟨block, md, hd, hpb⟩)
  · obtain ⟨d, hd, hfd⟩ := List.mem_flatMap.mp hf
    unfold polyOpSchemes
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨f, ?_, hfe⟩)
    exact List.mem_flatMap.mpr ⟨d, hsub d hd, hfd⟩

/-- A variable that the typing scopes of a procedure's flat signature declare at a monotype is a
    variable of the signature's variable context at that type. -/
theorem sigFctx_of_scopes {ts : TypeScopes} {sig : @LMonoTySignature Unit}
    (hts : Strata.Util.HMaps.Equiv ts (procToTCtx sig).types) (x : Expression.Ident)
    (ann : LMonoTy) (hfind : ts.find? x = some (.forAll [] ann)) :
    (x.name, ann) ∈ sigFctx sig := by
  have hrev := StrataGenerators.Stmt.SpecComplete.procToTCtx_find_rev sig x ann
    ((hts.find? x).symm.trans hfind)
  exact List.mem_map.mpr ⟨(x, ann), Map.find?_mem _ x ann hrev, rfl⟩

/-- A variable that the typing scopes of the formals of a function declare at a monotype is a
    variable of the function's variable context at that type. -/
theorem funcFctx_of_scopes {f : Function} (hnd : f.inputs.keys.Nodup) (x : Expression.Ident)
    (ann : LMonoTy) (hfind : (funcScopes [] f).find? x = some (.forAll [] ann)) :
    (x.name, ann) ∈ funcFctx [] f.inputs f.typeArgs := by
  by_cases hx : x ∈ f.inputs.keys
  · obtain ⟨τ, hτ⟩ := mem_toList_of_mem_keys hx
    have hfound := StrataGenerators.Function.funcScopes_find?_formal [] f hnd hτ
    rw [hfound] at hfind
    simp only [Option.some.injEq, LTy.forAll.injEq, true_and] at hfind
    rw [← hfind]
    refine List.mem_append_left _ ?_
    exact List.mem_map.mpr ⟨(x, τ), hτ, rfl⟩
  · rw [StrataGenerators.Function.funcScopes_find?_ambient [] f hx] at hfind
    simp only [Strata.Util.HMaps.find?, reduceCtorEq] at hfind

/-- The operators of the state include one whose type names no type variable. -/
theorem StepSetup.closedOp {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    ∃ p ∈ s.octx.ops, LMonoTy.freeVars p.2 = [] := by
  have hmem := mem_factoryOps_of_lookup Core.coreFactory_intLt
  exact ⟨_, (hs.agrees.octx _).mpr (Or.inl hmem), rfl⟩

/-- An operator of the state whose type names no type variable is an operator over any type
    variables. -/
theorem mem_opsOver_of_closed {tvars : List TyIdentifier} {octx : OpCtx} {p : String × LMonoTy}
    (hp : p ∈ octx.ops) (hc : LMonoTy.freeVars p.2 = []) : p ∈ (opsOver tvars octx).ops :=
  mem_opsOver_iff.mpr ⟨hp, fun v hv => absurd hv (by rw [hc]; exact List.not_mem_nil)⟩

/-- The monomorphic functions of the context are operators of the state over any type variables. -/
theorem StepSetup.monoOps_over {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    (tvars : List TyIdentifier) {nm : String} {f : LFunc CoreLParams} {body : LMonoTy}
    (S : Lambda.Subst) (hf : C.functions[nm]? = some f) (hty : f.type = .ok (.forAll [] body)) :
    (nm, LMonoTy.subst S body) ∈ (opsOver tvars s.octx).ops := by
  obtain ⟨hfun, -⟩ := hs.funcsOk
  obtain ⟨hmem, hfree⟩ := hs.agrees.monoOps_of_origin hfun S hf hty
  refine mem_opsOver_of_closed hmem ?_
  rw [LMonoTy.subst_ground S body hfree]
  exact hfree

/-- Every derived polymorphic operator of the state is closed over its own type parameters. -/
theorem StepSetup.derivedPctx_closed {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    ∀ (nm : String) (xs : List TyIdentifier) (body : LMonoTy),
      (nm, LTy.forAll xs body) ∈ s.derivedPctx → ∀ v ∈ body.freeVars, v ∈ xs := by
  obtain ⟨hfun, hcon⟩ := hs.funcsOk
  exact fun nm xs body hp =>
    hs.agrees.pctx_closed hfun hcon nm xs body (hs.agrees.derivedPctx_sub hp)

/-- Every polymorphic operator that a body of the state draws from is closed over its own type
    parameters. -/
theorem StepSetup.bodyPctx_closed {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    ∀ (nm : String) (xs : List TyIdentifier) (body : LMonoTy),
      (nm, LTy.forAll xs body) ∈ s.bodyPctx allBody → ∀ v ∈ body.freeVars, v ∈ xs := by
  obtain ⟨hfun, hcon⟩ := hs.funcsOk
  intro nm xs body hp
  rcases List.mem_append.mp (GenState.mem_bodyPctx hp) with hp | hp
  · exact hs.agrees.pctx_closed hfun hcon nm xs body hp
  · exact hs.derivedPctx_closed nm xs body hp

/-- Every polymorphic operator that a body of the state draws from is a scheme of the program. -/
theorem StepSetup.bodyPctx_subset {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    ∀ p ∈ s.bodyPctx allBody, p ∈ polyOpSchemes P := fun p hp =>
  (List.mem_append.mp (GenState.mem_bodyPctx hp)).elim (hs.pctx_subset p) (hs.derivedPctx_subset p)

/-- A function of the context with type parameters has its scheme among the polymorphic operators
    that a body of the state draws from, when `allBody` holds or the function is a derived function
    of the program, and the function is no eliminator unless `elim` holds. -/
theorem StepSetup.bodyPctx_of_lookup {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {nm : String} {f : LFunc CoreLParams} {xs : List TyIdentifier} {body : LMonoTy}
    (hf : C.functions[nm]? = some f) (hty : f.type = .ok (.forAll xs body)) (hxs : xs ≠ [])
    (hoff : allBody = true ∨ nm ∈ derivedFuncNames P)
    (hallow : elim = true ∨ nm ∉ elimFuncNames P.decls) :
    (nm, LTy.forAll xs body) ∈ s.bodyPctx allBody := by
  obtain ⟨hfun, -⟩ := hs.funcsOk
  unfold GenState.bodyPctx
  cases allBody with
  | true => exact hs.agrees.pctx_of_origin hfun hf hty hxs (hs.elimAllowed_done hallow)
  | false =>
    exact hs.derivedPctx_of_lookup hf hty hxs (hoff.resolve_left Bool.false_ne_true) hallow

/-- The operators of the state over any type variables are not empty. -/
theorem StepSetup.opsOver_ne_nil {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    (tvars : List TyIdentifier) : (opsOver tvars s.octx).ops ≠ [] := by
  obtain ⟨p, hp, hc⟩ := hs.closedOp
  exact List.ne_nil_of_mem (mem_opsOver_of_closed hp hc)

/-- The expressions of a procedure of the step read the variables of its flat signature, the
    monomorphic operators of the state and the polymorphic operators that a body of the state
    draws from (`bodyPctx`). The state's operators are those of the functions in scope before the
    step. -/
theorem StepSetup.genCtxAgrees_proc {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {ts : TypeScopes} {sig : @LMonoTySignature Unit} (tvars : List TyIdentifier)
    (hts : Strata.Util.HMaps.Equiv ts (procToTCtx sig).types) :
    GenCtxAgrees C ts (sigFctx sig) (opsOver tvars s.octx) (s.bodyPctx allBody)
      (fun o => allBody = true ∨ o ∈ derivedFuncNames P)
      (fun o => elim = true ∨ o ∉ elimFuncNames P.decls) := by
  obtain ⟨hfun, -⟩ := hs.funcsOk
  exact
    { fvars := sigFctx_of_scopes hts
      monoOps := fun _ _ _ S hf hty => hs.monoOps_over tvars S hf hty
      polyOps := fun _ _ _ _ hf hty hxs hoff hal => hs.bodyPctx_of_lookup hf hty hxs hoff hal
      polyClosed := hs.bodyPctx_closed
      opsNonempty := hs.opsOver_ne_nil _ }

/-- The expressions of a function of the step read its formals, the monomorphic operators of the
    state over the function's type parameters and the polymorphic operators that a body of the
    state draws from (`bodyPctx`). -/
theorem StepSetup.genCtxAgrees_func {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {f : Function} (hfw : FuncWellTyped C [] f) :
    GenCtxAgrees C (funcScopes [] f) (funcFctx [] f.inputs f.typeArgs)
      (opsOver f.typeArgs s.octx) (s.bodyPctx allBody)
      (fun o => allBody = true ∨ o ∈ derivedFuncNames P)
      (fun o => elim = true ∨ o ∉ elimFuncNames P.decls) := by
  obtain ⟨hfun, -⟩ := hs.funcsOk
  exact
    { fvars := funcFctx_of_scopes hfw.inputsNodup
      monoOps := fun _ _ _ S hf hty => hs.monoOps_over f.typeArgs S hf hty
      polyOps := fun _ _ _ _ hf hty hxs hoff hal => hs.bodyPctx_of_lookup hf hty hxs hoff hal
      polyClosed := hs.bodyPctx_closed
      opsNonempty := hs.opsOver_ne_nil _ }

/-- The expression of an axiom reads no variable, the monomorphic operators of the state and every
    polymorphic operator of the state. -/
theorem StepSetup.genCtxAgrees_axiom {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    GenCtxAgrees C [] [] (opsOver [] s.octx) s.pctx (fun _ => True)
      (fun o => elim = true ∨ o ∉ elimFuncNames P.decls) := by
  obtain ⟨hfun, hcon⟩ := hs.funcsOk
  exact
    { fvars := fun x ann hfind => by
        simp only [Strata.Util.HMaps.find?, reduceCtorEq] at hfind
      monoOps := fun _ _ _ S hf hty => hs.monoOps_over [] S hf hty
      polyOps := fun _ _ _ _ hf hty hxs _ hal =>
        hs.agrees.pctx_of_origin hfun hf hty hxs (hs.elimAllowed_done hal)
      polyClosed := fun nm xs body hp => hs.agrees.pctx_closed hfun hcon nm xs body hp
      opsNonempty := hs.opsOver_ne_nil _ }

/-- A well-typed expression in the generator's scope, over the flat context `sig` that `ts` agrees
    with, is reached by `genLExpr` at every large enough depth over the state's operators and
    `bodyPctx`, at the arity cap `maxPolyArity`. -/
theorem eventually_genLExpr_of_inScope {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {ts : TypeScopes} {sig : @LMonoTySignature Unit} {tv : List TyIdentifier}
    {e : Expression.Expr} {τ : LMonoTy}
    (hts : Strata.Util.HMaps.Equiv ts (procToTCtx sig).types)
    (htype : LExpr.HasTypeA [] e τ) (hscopes : ScopesAnnotAgree C ts e)
    (he : ExprInScope elim allBody maxPolyArity P tv e) :
    Eventually fun N => e ∈ SPMF.support
      (genLExpr (G := SPMF) (sigFctx sig) (opsOver tv s.octx) (s.bodyPctx allBody) tv [] N τ
        (maxPolyArity := maxPolyArity)) :=
  eventually_genLExpr_of_scope (hs.genCtxAgrees_proc tv hts) htype hscopes he.1
    (exprAllSub_offered_of_body hs.polyFuncsNamed.1 (fun _ hd => hd.elim id False.elim)
      he.2.2.1)
    (exprAllSub_elimAllowed he.2.2.2.2)
    (he.2.1.of_subset hs.bodyPctx_subset)

/-- The declared type of a well-typed `init` is a monotype. -/
theorem initTy_mono {C : LContext CoreLParams} {ts ts' : TypeScopes}
    {x : Expression.Ident} {xty : LTy} {e : ExprOrNondet Expression}
    {md : MetaData Expression} (h : CmdWellTyped C ts (.init x xty e md) ts') :
    ∃ mty, xty = .forAll [] mty := by
  cases h <;> exact ⟨_, by assumption⟩

mutual
/-- A well-typed statement with default metadata has the generator's shape: default metadata, and
    a monomorphic annotation on each `init`. -/
theorem inGenShape_of_wt {P : Program} : ∀ (s : Statement) {C : LContext CoreLParams}
    {ts : TypeScopes} {L : List String} {ts' : TypeScopes},
    StatementWellTyped P C ts L s ts' → Statement.AllSub StmtMetadataDefault s →
    InGenShape s
  | .cmd (.cmd (.init x xty e md)), _, _, _, _, hwt, hmd => by
    cases hwt with
    | cmd _ _ _ _ hc =>
      cases hc
      rename_i hcc
      obtain ⟨mty, rfl⟩ := initTy_mono hcc
      exact hmd
  | .cmd (.cmd (.set _ _ _)), _, _, _, _, _, hmd
    | .cmd (.cmd (.assert _ _ _)), _, _, _, _, _, hmd
    | .cmd (.cmd (.assume _ _ _)), _, _, _, _, _, hmd
    | .cmd (.cmd (.cover _ _ _)), _, _, _, _, _, hmd
    | .cmd (.call _ _ _ _), _, _, _, _, _, hmd
    | .exit _ _, _, _, _, _, _, hmd => hmd
  | .block _ b _, _, _, _, _, hwt, hmd => by
    cases hwt with
    | block _ _ _ _ _ _ _ _ hb _ => exact ⟨hmd.1, inGenShapeList_of_wt b hb hmd.2⟩
  | .ite _ t e _, _, _, _, _, hwt, hmd => by
    cases hwt <;> rename_i ht he _ <;>
      exact ⟨hmd.1, inGenShapeList_of_wt t ht hmd.2.1, inGenShapeList_of_wt e he hmd.2.2⟩
  | .loop _ _ _ b _, _, _, _, _, hwt, hmd => by
    cases hwt with
    | loop _ _ _ _ _ _ _ _ _ _ _ _ hb _ => exact ⟨hmd.1, inGenShapeList_of_wt b hb hmd.2⟩

/-- A well-typed statement list with default metadata has the generator's shape. -/
theorem inGenShapeList_of_wt {P : Program} : ∀ (ss : List Statement) {C : LContext CoreLParams}
    {ts : TypeScopes} {L : List String} {ts' : TypeScopes},
    StatementsWellTyped P C ts L ss ts' → Statements.AllSub StmtMetadataDefault ss →
    InGenShapeList ss
  | [], _, _, _, _, _, _ => trivial
  | s :: ss, _, _, _, _, hwt, hmd => by
    cases hwt with
    | cons _ _ _ _ _ _ hs hrest =>
      exact ⟨inGenShape_of_wt s hs hmd.1, inGenShapeList_of_wt ss hrest hmd.2⟩
end

/-- Declaring a fresh variable `y` keeps every declared variable `x` declared, and `x` differs
    from `y`. -/
theorem declared_of_insert {ts ts' : TypeScopes} {x y : Expression.Ident} {ty : LTy}
    (hx : (ts.find? x).isSome = true) (hnone : ts.find? y = none)
    (hequiv : Strata.Util.HMaps.Equiv ts' (ts.insert y ty)) :
    (ts'.find? x).isSome = true ∧ x ≠ y := by
  have hne : x ≠ y := by
    intro hxy
    rw [hxy, hnone] at hx
    exact Bool.false_ne_true hx
  refine ⟨?_, hne⟩
  rw [Strata.Util.HMaps.Equiv.find? hequiv x, Strata.Util.HMaps.find?_insert_ne ts x y _ hne]
  exact hx

/-- A well-typed command keeps every declared variable declared, and defines none of them. -/
theorem cmd_declared {C : LContext CoreLParams} {ts ts' : TypeScopes} {c : Cmd Expression}
    (h : CmdWellTyped C ts c ts') (x : Expression.Ident) (hx : (ts.find? x).isSome = true) :
    (ts'.find? x).isSome = true ∧ x ∉ Cmd.definedVars c := by
  cases h
  all_goals first
    | (obtain ⟨hfind, hne⟩ := declared_of_insert hx ‹_› ‹_›
       exact ⟨hfind, by simpa only [Cmd.definedVars, List.mem_singleton] using hne⟩)
    | (rename_i hequiv
       exact ⟨by rw [Strata.Util.HMaps.Equiv.find? hequiv x]; exact hx,
         by simp only [Cmd.definedVars, List.not_mem_nil, not_false_eq_true]⟩)

mutual
/-- A well-typed statement keeps every declared variable declared, and defines none of them. -/
theorem stmt_declared {P : Program} : ∀ (st : Statement) {C : LContext CoreLParams}
    {ts : TypeScopes} {L : List String} {ts' : TypeScopes},
    StatementWellTyped P C ts L st ts' → ∀ x : Expression.Ident,
    (ts.find? x).isSome = true →
    (ts'.find? x).isSome = true ∧ x ∉ Stmt.definedVars st false
  | .cmd (.cmd c), _, _, _, _, hwt, x, hx => by
    cases hwt
    rename_i hc
    cases hc
    rename_i hcc
    exact cmd_declared hcc x hx
  | .cmd (.call _ _ _ _), _, _, _, _, hwt, x, hx => by
    cases hwt
    rename_i hc
    cases hc
    rename_i hequiv
    exact ⟨by rw [Strata.Util.HMaps.Equiv.find? hequiv x]; exact hx,
      by simp only [Stmt.definedVars, HasVarsImp.definedVars, CmdExt.definedVars,
        List.not_mem_nil, not_false_eq_true]⟩
  | .block _ b _, _, _, _, _, hwt, x, hx => by
    cases hwt
    rename_i hb hequiv
    exact ⟨by rw [Strata.Util.HMaps.Equiv.find? hequiv x]; exact hx,
      (stmts_declared b hb x hx).2⟩
  | .ite _ t e _, _, _, _, _, hwt, x, hx => by
    cases hwt <;>
    · rename_i ht he hequiv
      refine ⟨by rw [Strata.Util.HMaps.Equiv.find? hequiv x]; exact hx, ?_⟩
      simp only [Stmt.definedVars, Bool.false_eq_true, ↓reduceIte, List.mem_append, not_or]
      exact ⟨(stmts_declared t ht x hx).2, (stmts_declared e he x hx).2⟩
  | .loop _ _ _ b _, _, _, _, _, hwt, x, hx => by
    cases hwt
    rename_i hb hequiv
    exact ⟨by rw [Strata.Util.HMaps.Equiv.find? hequiv x]; exact hx,
      (stmts_declared b hb x hx).2⟩
  | .exit _ _, _, _, _, _, hwt, x, hx => by
    cases hwt
    rename_i hequiv
    exact ⟨by rw [Strata.Util.HMaps.Equiv.find? hequiv x]; exact hx,
      by simp only [Stmt.definedVars, List.not_mem_nil, not_false_eq_true]⟩

/-- A well-typed statement list keeps every declared variable declared, and defines none of
    them. -/
theorem stmts_declared {P : Program} : ∀ (ss : List Statement) {C : LContext CoreLParams}
    {ts : TypeScopes} {L : List String} {ts' : TypeScopes},
    StatementsWellTyped P C ts L ss ts' → ∀ x : Expression.Ident,
    (ts.find? x).isSome = true →
    (ts'.find? x).isSome = true ∧ x ∉ Block.definedVars ss false
  | [], _, _, _, _, hwt, x, hx => by
    cases hwt
    rename_i hequiv
    exact ⟨by rw [Strata.Util.HMaps.Equiv.find? hequiv x]; exact hx,
      by simp only [Block.definedVars, List.not_mem_nil, not_false_eq_true]⟩
  | st :: ss, _, _, _, _, hwt, x, hx => by
    cases hwt
    rename_i hs hrest
    obtain ⟨hx1, hd1⟩ := stmt_declared st hs x hx
    obtain ⟨hx2, hd2⟩ := stmts_declared ss hrest x hx1
    exact ⟨hx2, by simp only [Block.definedVars, List.mem_append, not_or]; exact ⟨hd1, hd2⟩⟩
end

mutual
/-- A statement whose modified variables all satisfy `Q`, where `Q` puts a variable outside
    `imm`, assigns no variable of `imm`. -/
theorem writesOk_of_modified {imm : List (Identifier Unit)}
    {Q : Expression.Ident → Prop} (hQ : ∀ x, Q x → x ∉ imm) :
    ∀ (st : Statement), (∀ v ∈ Stmt.modifiedVars st, Q v) →
    StrataGenerators.Stmt.SpecComplete.WritesOk imm st
  | .cmd (.cmd (.init _ _ _ _)), _ => trivial
  | .cmd (.cmd (.set x _ _)), hq => hQ x (hq x (List.mem_singleton_self _))
  | .cmd (.cmd (.assert _ _ _)), _ => trivial
  | .cmd (.cmd (.assume _ _ _)), _ => trivial
  | .cmd (.cmd (.cover _ _ _)), _ => trivial
  | .cmd (.call _ _ _ _), _ => trivial
  | .block _ b _, hq => writesOkList_of_modified hQ b hq
  | .ite _ t e _, hq =>
    ⟨writesOkList_of_modified hQ t (fun v hv => hq v (List.mem_append_left _ hv)),
      writesOkList_of_modified hQ e (fun v hv => hq v (List.mem_append_right _ hv))⟩
  | .loop _ _ _ b _, hq => writesOkList_of_modified hQ b hq
  | .exit _ _, _ => trivial

/-- A statement list whose modified variables all satisfy `Q` assigns no variable of `imm`. -/
theorem writesOkList_of_modified {imm : List (Identifier Unit)}
    {Q : Expression.Ident → Prop} (hQ : ∀ x, Q x → x ∉ imm) :
    ∀ (ss : List Statement), (∀ v ∈ Block.modifiedVars ss, Q v) →
    StrataGenerators.Stmt.SpecComplete.WritesOkList imm ss
  | [], _ => trivial
  | st :: ss, hq =>
    ⟨writesOk_of_modified hQ st (fun v hv => hq v (List.mem_append_left _ hv)),
      writesOkList_of_modified hQ ss (fun v hv => hq v (List.mem_append_right _ hv))⟩
end

/-- A variable that is an output of a procedure or defined in its body is not an immutable
    variable: it is not an input-only parameter and not a saved starting value of an in-out
    parameter. -/
theorem notImm_of_modifiable {P : Program} {C : LContext CoreLParams} {p : Procedure}
    {ss : List Statement} {opq : Bool} {M I O : ListMap (Identifier Unit) LMonoTy}
    (hpw : ProcWellTyped P C [] p) (hbody : p.body = .structured ss opq)
    (hblocks : SignatureBlocksOf p M I O) :
    ∀ x, x ∈ ListMap.keys p.header.outputs ++ Block.definedVars ss false →
      x ∉ ListMap.keys I ++ ListMap.keys (oldVars M) := by
  obtain ⟨hIn, hOut, hIdisj, hOdisj⟩ := hblocks
  have hgio := getInoutParams_of_blocks p.header M I O hIn hOut hIdisj hOdisj
  have hscopes := (procScopes_equiv_of_blocks M I O hpw hIn hOut hIdisj hOdisj).2
  have hbt := hpw.bodyTyped
  rw [hbody] at hbt
  cases hbt
  rename_i hty
  have hdecl : ∀ x, x ∈ ListMap.keys I ++ ListMap.keys (oldVars M) →
      ((procBodyScopes [] p).find? x).isSome = true := by
    intro x hx
    rw [Strata.Util.HMaps.Equiv.find? hscopes x]
    have hf : (procToTCtx (M ++ I ++ (M ++ O) ++ oldVars M)).types.find? x =
        (Map.find? (M ++ I ++ (M ++ O) ++ oldVars M) x).map (fun mty => LTy.forAll [] mty) :=
      procToTCtx_find _ x
    rw [hf]
    have hkey : x ∈ ListMap.keys (M ++ I ++ (M ++ O) ++ oldVars M) := by
      simp only [ListMap_keys_append, List.mem_append] at hx ⊢
      tauto
    rw [ListMap.keys_eq_map_fst] at hkey
    obtain ⟨⟨a, b⟩, hmem, rfl⟩ := List.mem_map.mp hkey
    cases hfind : Map.find? (M ++ I ++ (M ++ O) ++ oldVars M) a with
    | none => exact absurd hmem (Map.not_mem_of_find?_none _ a hfind b)
    | some _ => rfl
  have hfresh := hpw.oldNamesFresh.inout
  rw [hgio] at hfresh
  -- A saved starting value is named `old g` for an in-out `g`, and no output has such a name.
  have hnotOld : ∀ x ∈ ListMap.keys p.header.outputs, x ∉ ListMap.keys (oldVars M) := by
    intro x hxout hxold
    rw [ListMap.keys_eq_map_fst] at hxold
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hxold
    obtain ⟨⟨g, ty⟩, hg, rfl⟩ := List.mem_map.mp hq
    have hgkey : g ∈ ListMap.keys M := by
      rw [ListMap.keys_eq_map_fst]
      exact List.mem_map.mpr ⟨(g, ty), hg, rfl⟩
    exact hfresh g hgkey (List.mem_append_right _ hxout)
  intro x hxQ hxi
  rcases List.mem_append.mp hxQ with hxout | hxdef
  · rcases List.mem_append.mp hxi with hxI | hxold
    · have hxout' := hxout
      rw [hOut] at hxout'
      simp only [ListMap_keys_append, List.mem_append] at hxout'
      rcases hxout' with hxM | hxO
      · exact hIdisj x hxI hxM
      · exact hOdisj x hxO (by simp only [ListMap_keys_append, List.mem_append]; exact Or.inr hxI)
    · exact hnotOld x hxout hxold
  · exact (stmts_declared ss hty x (hdecl x hxi)).2 hxdef

/-- A well-typed procedure body never sets an immutable variable: an input-only parameter and a
    saved starting value are not outputs and cannot be redeclared in the body, and the body
    modifies only outputs and its own variables. -/
theorem writesOkList_of_procWellTyped {P : Program} {C : LContext CoreLParams} {p : Procedure}
    {ss : List Statement} {opq : Bool} {M I O : ListMap (Identifier Unit) LMonoTy}
    (hpw : ProcWellTyped P C [] p) (hbody : p.body = .structured ss opq)
    (hblocks : SignatureBlocksOf p M I O) :
    WritesOkList (ListMap.keys I ++ ListMap.keys (oldVars M)) ss := by
  refine writesOkList_of_modified (Q := fun v => v ∈ ListMap.keys p.header.outputs ++
    Block.definedVars ss false) (notImm_of_modifiable hpw hbody hblocks) ss ?_
  intro v hv
  have hmod := hpw.modRights v
  rw [hbody] at hmod
  exact hmod hv

mutual
/-- The names and types of a statement that the scope restricts are drawn by the generator. -/
theorem alphabetOkE_of_scope {tv : List TyIdentifier} : ∀ (st : Statement),
    Statement.AllSub (fun s => ∀ n ∈ stmtNames s, NameInAlphabet n) st →
    Statement.AllSub (fun s => ∀ ty, stmtInitTy s = some ty → SimpleTy tv ty) st →
    StrataGenerators.Stmt.SpecComplete.AlphabetOkE tv st
  | .cmd (.cmd (.init x (.forAll [] mty) _ _)), hn, hi =>
    ⟨(hn x.name (List.mem_singleton_self _)).1, hi mty rfl⟩
  | .cmd (.cmd (.init _ (.forAll (_ :: _) _) _ _)), _, _ => trivial
  | .cmd (.cmd (.set _ _ _)), _, _ => trivial
  | .cmd (.cmd (.assert l _ _)), hn, _ => (hn l (List.mem_singleton_self _)).1
  | .cmd (.cmd (.assume l _ _)), hn, _ => (hn l (List.mem_singleton_self _)).1
  | .cmd (.cmd (.cover l _ _)), hn, _ => (hn l (List.mem_singleton_self _)).1
  | .cmd (.call _ _ _ _), _, _ => trivial
  | .block l b _, hn, hi =>
    ⟨(hn.1 l (List.mem_singleton_self _)).1, alphabetOkEList_of_scope b hn.2 hi.2⟩
  | .ite _ t e _, hn, hi =>
    ⟨alphabetOkEList_of_scope t hn.2.1 hi.2.1, alphabetOkEList_of_scope e hn.2.2 hi.2.2⟩
  | .loop _ _ invs b _, hn, hi =>
    ⟨fun p hp => (hn.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)).1,
      alphabetOkEList_of_scope b hn.2 hi.2⟩
  | .exit _ _, _, _ => trivial

/-- The names and types of a statement list that the scope restricts are drawn by the
    generator. -/
theorem alphabetOkEList_of_scope {tv : List TyIdentifier} : ∀ (ss : List Statement),
    Statements.AllSub (fun s => ∀ n ∈ stmtNames s, NameInAlphabet n) ss →
    Statements.AllSub (fun s => ∀ ty, stmtInitTy s = some ty → SimpleTy tv ty) ss →
    StrataGenerators.Stmt.SpecComplete.AlphabetOkEList tv ss
  | [], _, _ => trivial
  | s :: ss, hn, hi =>
    ⟨alphabetOkE_of_scope s hn.1 hi.1, alphabetOkEList_of_scope ss hn.2 hi.2⟩
end

/-- If a flag holds or every expression of every statement of `ss` meets a condition, then every
    expression of every statement of `ss` meets the condition or the flag holds. -/
private theorem stmtExprs_flag_or {b : Bool} {R : Expression.Expr → Prop} {ss : List Statement}
    (h : b = true ∨ Statements.AllSub (fun s => ∀ e ∈ stmtExprs s, R e) ss) :
    Statements.AllSub (fun s => ∀ e ∈ stmtExprs s, b = true ∨ R e) ss := by
  rcases h with htrue | hall
  · exact Statements.AllSub.of_forall (fun _ _ _ => Or.inl htrue) _
  · exact Statements.AllSub.mono (fun _ ht e he => Or.inr (ht e he)) _ hall

/-- In a program inside the generator's scope at `allBodyPolyOps = allBody` that calls no
    eliminator unless `elim` holds, every expression that a statement of a procedure body draws
    by value meets the scope facts of an expression over the procedure's type parameters. -/
theorem stmtValueExprs_inScope {P : Program} {p : Procedure} {md : MetaData Expression}
    (hscope : InGeneratorScopeAt allBody P) (helim : elim = true ∨ NoElimCalls P)
    (harity : PolyArityOk P maxPolyArity) (hmem : Decl.proc p md ∈ P.decls) :
    Statements.AllSub
      (fun s => ∀ e ∈ stmtValueExprs s, ExprInScope elim allBody maxPolyArity P p.header.typeArgs e)
      (procStmts p) := by
  have h1 := (hscope.expressions.generatedExprs.1.2 p md hmem).2
  have h2 := (harity.1.2 p md hmem).2
  have h3 := stmtExprs_flag_or
    (hscope.expressions.bodyPolyOps.imp id fun hbody => (hbody.2 p md hmem).2)
  have h4 := (hscope.expressions.polyInstSimple.1.2 p md hmem).2
  have h5 := stmtExprs_flag_or (helim.imp id fun hno => (hno.1.2 p md hmem).2)
  refine Statements.AllSub.mono (fun t ht e he => ?_) _ (Statements.AllSub.and _
    (Statements.AllSub.and _ (Statements.AllSub.and _ (Statements.AllSub.and _ h1 h2) h3) h4) h5)
  have hmemE := mem_stmtExprs_of_value he
  exact ⟨ht.1.1.1.1 e he, ht.1.1.1.2 e hmemE, ht.1.1.2 e hmemE, ht.1.2 e hmemE, ht.2 e hmemE⟩

/-- An expression of a body statement that is well typed in the scope that
    agrees with the generator's flat context is reached by `genLExpr` at every large enough
    depth. -/
theorem exprReach_of_stmt {P : Program} {done : List (List Decl)} {C C' Cs : LContext CoreLParams}
    {s : GenState} {p : Procedure} {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.proc p md] C C' s)
    {ts : TypeScopes} {ctx : VarCtx}
    {e : Expression.Expr} {τ : LMonoTy}
    (hfun : ∀ nm : String, Cs.functions[nm]? = C.functions[nm]?)
    (hΓ : Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types) (hwt : ExprWellTyped Cs ts e τ)
    (he : ExprInScope elim allBody maxPolyArity P p.header.typeArgs e) :
    StrataGenerators.Stmt.SpecComplete.ExprReach (octx := opsOver p.header.typeArgs s.octx)
      (tvars := p.header.typeArgs)
      (pctx := s.bodyPctx allBody) (maxPolyArity := maxPolyArity) ctx τ e :=
  eventually_genLExpr_of_inScope hs hΓ hwt.1 (ScopesAnnotAgree.of_functions hfun hwt.2.2) he

/-- The flat context after a statement has simple types when the one before has and the
    declared types of the statement are simple. -/
theorem stepCtx_simple {tv : List TyIdentifier} {ctx : VarCtx} {st : Statement}
    (hctx : ∀ x ty, Map.find? ctx x = some ty → SimpleTy tv ty)
    (hinit : ∀ ty, stmtInitTy st = some ty → SimpleTy tv ty) :
    ∀ x ty, Map.find? (StrataGenerators.Stmt.SpecComplete.stepCtx ctx st) x = some ty →
      SimpleTy tv ty := by
  intro x ty hfind
  cases st with
  | cmd c =>
    cases c with
    | cmd c' =>
      cases c' with
      | init y yty e md' =>
        cases yty with
        | forAll xs mty =>
          cases xs with
          | nil =>
            simp only [StrataGenerators.Stmt.SpecComplete.stepCtx] at hfind
            by_cases hxy : x = ⟨y.name, ()⟩
            · subst hxy
              rw [Map.find?_insert_self] at hfind
              obtain rfl := Option.some.inj hfind
              exact hinit _ rfl
            · rw [Map.find?_insert_ne ctx x _ mty hxy] at hfind
              exact hctx x ty hfind
          | cons _ _ => exact hctx x ty hfind
      | _ => exact hctx x ty hfind
    | _ => exact hctx x ty hfind
  | _ => exact hctx x ty hfind

/-- A well-typed command of a body, over scopes that agree with the generator's flat context, has
    its expressions reached by `genLExpr`, and the scopes after it agree with the flat context
    after it. -/
theorem exprOkE_of_cmd {P : Program} {done : List (List Decl)} {C C' Cs : LContext CoreLParams}
    {s : GenState} {p : Procedure} {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.proc p md] C C' s)
    {ts ts' : TypeScopes} {ctx : VarCtx}
    {c : Cmd Expression} (hwt : CmdWellTyped Cs ts c ts')
    (hfun : ∀ nm : String, Cs.functions[nm]? = C.functions[nm]?)
    (hΓ : Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types)
    (hsimple : ∀ x ty, Map.find? ctx x = some ty → SimpleTy p.header.typeArgs ty)
    (hexpr : ∀ e ∈ stmtValueExprs (.cmd (.cmd c)),
      ExprInScope elim allBody maxPolyArity P p.header.typeArgs e)
    (hinit : ∀ ty, stmtInitTy (.cmd (.cmd c)) = some ty → SimpleTy p.header.typeArgs ty) :
    StrataGenerators.Stmt.SpecComplete.CmdExprOkE (octx := opsOver p.header.typeArgs s.octx)
      (tvars := p.header.typeArgs)
      (pctx := s.bodyPctx allBody) (maxPolyArity := maxPolyArity) ctx c ∧
    Strata.Util.HMaps.Equiv ts'
      (procToTCtx (StrataGenerators.Stmt.SpecComplete.stepCtx ctx (.cmd (.cmd c)))).types := by
  cases hwt with
  | init_det x xty e mty md' _ hfresh hnovar hxty hwk hexpr' hequiv =>
    subst hxty
    obtain ⟨nm, u⟩ := x
    cases u
    refine ⟨exprReach_of_stmt hs hfun hΓ hexpr'
      (hexpr e (List.mem_singleton_self _)), ?_⟩
    simp only [StrataGenerators.Stmt.SpecComplete.stepCtx]
    exact hequiv.trans ((Strata.Util.HMaps.insert_equiv hΓ _ _).trans
      (procToTCtx_insert ctx ⟨nm, ()⟩ mty).1.symm)
  | init_nondet x xty mty md' _ hfresh hxty hwk hequiv =>
    subst hxty
    obtain ⟨nm, u⟩ := x
    cases u
    refine ⟨trivial, ?_⟩
    simp only [StrataGenerators.Stmt.SpecComplete.stepCtx]
    exact hequiv.trans ((Strata.Util.HMaps.insert_equiv hΓ _ _).trans
      (procToTCtx_insert ctx ⟨nm, ()⟩ mty).1.symm)
  | set_det x mty e md' _ hfind hexpr' hequiv =>
    refine ⟨fun mty' hf => ?_, hequiv.trans hΓ⟩
    have hfind' := StrataGenerators.Stmt.SpecComplete.procToTCtx_find_rev ctx x mty
      ((hΓ.find? x).symm.trans hfind)
    obtain rfl := Option.some.inj (hf.symm.trans hfind')
    exact exprReach_of_stmt hs hfun hΓ hexpr'
      (hexpr e (List.mem_singleton_self _))
  | set_nondet x mty md' _ hfind hequiv => exact ⟨trivial, hequiv.trans hΓ⟩
  | assert l e md' _ hexpr' hequiv =>
    exact ⟨exprReach_of_stmt hs hfun hΓ hexpr'
      (hexpr e (List.mem_singleton_self _)), hequiv.trans hΓ⟩
  | assume l e md' _ hexpr' hequiv =>
    exact ⟨exprReach_of_stmt hs hfun hΓ hexpr'
      (hexpr e (List.mem_singleton_self _)), hequiv.trans hΓ⟩
  | cover l e md' _ hexpr' hequiv =>
    exact ⟨exprReach_of_stmt hs hfun hΓ hexpr'
      (hexpr e (List.mem_singleton_self _)), hequiv.trans hΓ⟩

mutual
/-- A well-typed statement of a body, over scopes that agree with the generator's flat context,
    has its expressions reached by `genLExpr`, and the scopes after it agree with the flat
    context after it. -/
theorem exprOkE_of_stmt {P : Program} {done : List (List Decl)} {C C' : LContext CoreLParams}
    {s : GenState} {p : Procedure} {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.proc p md] C C' s) :
    ∀ (st : Statement) {Cs : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String}
      {ctx : VarCtx}, StatementWellTyped P Cs ts L st ts' →
      (∀ nm : String, Cs.functions[nm]? = C.functions[nm]?) →
      Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types →
      (∀ x ty, Map.find? ctx x = some ty → SimpleTy p.header.typeArgs ty) →
      Statement.AllSub
        (fun t => ∀ e ∈ stmtValueExprs t,
          ExprInScope elim allBody maxPolyArity P p.header.typeArgs e) st →
      Statement.AllSub (fun t => ∀ ty, stmtInitTy t = some ty → SimpleTy p.header.typeArgs ty)
        st →
      StrataGenerators.Stmt.SpecComplete.ExprOkE (octx := opsOver p.header.typeArgs s.octx)
        (tvars := p.header.typeArgs)
        (pctx := s.bodyPctx allBody) (maxPolyArity := maxPolyArity) ctx st ∧
      Strata.Util.HMaps.Equiv ts'
        (procToTCtx (StrataGenerators.Stmt.SpecComplete.stepCtx ctx st)).types
  | .cmd (.cmd c), _, _, _, _, _, hwt, hfun, hΓ, hsimple, hexpr, hinit => by
    cases hwt
    rename_i hc
    cases hc
    rename_i hcc
    exact exprOkE_of_cmd hs hcc hfun hΓ hsimple hexpr hinit
  | .cmd (.call _ _ _ _), _, _, _, _, _, hwt, hfun, hΓ, _, _, _ => by
    cases hwt
    rename_i hc
    cases hc
    rename_i hequiv
    exact ⟨trivial, hequiv.trans hΓ⟩
  | .block _ b _, _, _, _, _, _, hwt, hfun, hΓ, hsimple, hexpr, hinit => by
    cases hwt
    rename_i hb hequiv
    exact ⟨exprOkE_of_stmts hs b hb hfun hΓ hsimple hexpr.2 hinit.2, hequiv.trans hΓ⟩
  | .ite _ t e _, _, _, _, _, _, hwt, hfun, hΓ, hsimple, hexpr, hinit => by
    cases hwt
    · rename_i hcond ht he hequiv
      refine ⟨⟨fun g hg => ?_, exprOkE_of_stmts hs t ht hfun hΓ hsimple hexpr.2.1 hinit.2.1,
        exprOkE_of_stmts hs e he hfun hΓ hsimple hexpr.2.2 hinit.2.2⟩, hequiv.trans hΓ⟩
      cases hg
      exact exprReach_of_stmt hs hfun hΓ hcond
        (hexpr.1 _ (List.mem_singleton_self _))
    · rename_i ht he hequiv
      refine ⟨⟨fun g hg => ?_, exprOkE_of_stmts hs t ht hfun hΓ hsimple hexpr.2.1 hinit.2.1,
        exprOkE_of_stmts hs e he hfun hΓ hsimple hexpr.2.2 hinit.2.2⟩, hequiv.trans hΓ⟩
      cases hg
  | .loop g m invs b _, _, _, _, _, _, hwt, hfun, hΓ, hsimple, hexpr, hinit => by
    cases hwt
    rename_i hguard hmeas hinv hb hequiv
    refine ⟨⟨fun g' hg => ?_, fun m' hm => ?_, fun q hq => ?_,
      exprOkE_of_stmts hs b hb hfun hΓ hsimple hexpr.2 hinit.2⟩, hequiv.trans hΓ⟩
    · refine exprReach_of_stmt hs hfun hΓ (hguard g' hg)
        (hexpr.1 _ ?_)
      simp only [stmtValueExprs, stmtExprs, hg, List.mem_append, List.mem_singleton, true_or]
    · refine exprReach_of_stmt hs hfun hΓ (hmeas m' hm)
        (hexpr.1 _ ?_)
      simp only [stmtValueExprs, stmtExprs, hm, List.mem_append, Option.toList_some,
        List.mem_singleton, true_or, or_true]
    · refine exprReach_of_stmt hs hfun hΓ (hinv q hq) (hexpr.1 _ ?_)
      simp only [stmtValueExprs, stmtExprs, List.mem_append, List.mem_map]
      exact Or.inr ⟨q, hq, rfl⟩
  | .exit _ _, _, _, _, _, _, hwt, hfun, hΓ, _, _, _ => by
    cases hwt
    rename_i hlabel hequiv
    exact ⟨trivial, hequiv.trans hΓ⟩

/-- A well-typed statement list of a body, over scopes that agree with the generator's flat
    context, has its expressions reached by `genLExpr`. -/
theorem exprOkE_of_stmts {P : Program} {done : List (List Decl)} {C C' : LContext CoreLParams}
    {s : GenState} {p : Procedure} {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.proc p md] C C' s) :
    ∀ (ss : List Statement) {Cs : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String}
      {ctx : VarCtx}, StatementsWellTyped P Cs ts L ss ts' →
      (∀ nm : String, Cs.functions[nm]? = C.functions[nm]?) →
      Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types →
      (∀ x ty, Map.find? ctx x = some ty → SimpleTy p.header.typeArgs ty) →
      Statements.AllSub
        (fun t => ∀ e ∈ stmtValueExprs t,
          ExprInScope elim allBody maxPolyArity P p.header.typeArgs e) ss →
      Statements.AllSub (fun t => ∀ ty, stmtInitTy t = some ty → SimpleTy p.header.typeArgs ty)
        ss →
      StrataGenerators.Stmt.SpecComplete.ExprOkEList (octx := opsOver p.header.typeArgs s.octx)
        (tvars := p.header.typeArgs) (pctx := s.bodyPctx allBody)
            (maxPolyArity := maxPolyArity) ctx ss
  | [], _, _, _, _, _, _, _, _, _, _, _ => trivial
  | st :: ss, _, _, _, _, _, hwt, hfun, hΓ, hsimple, hexpr, hinit => by
    cases hwt
    rename_i hst hrest
    obtain ⟨hok, hΓ'⟩ := exprOkE_of_stmt hs st hst hfun hΓ hsimple hexpr.1 hinit.1
    exact ⟨hok, exprOkE_of_stmts hs ss hrest hfun hΓ'
      (stepCtx_simple hsimple (Statement.AllSub.head st hinit.1)) hexpr.2 hinit.2⟩
end

mutual
/-- A well-typed statement whose calls each meet a leaf condition `Leaf`, given the known types and
    the flat scope at the call, meets the call condition of the generator. The walk threads the
    scope with `stepCtx`. -/
theorem callOkM_of_stmt {P : Program} {done : List (List Decl)} {C C' : LContext CoreLParams}
    {s : GenState} {p : Procedure} {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.proc p md] C C' s) {Q : Statement → Prop}
    {imm : List (Identifier Unit)}
    (leaf : ∀ {Cs : LContext CoreLParams} {ts ts' : TypeScopes} {ctx : VarCtx}
      {pname : String} {tyArgs : Option (List LTy)} {args : List (CallArg Expression)}
      {md' : MetaData Expression},
      CmdExtWellTyped Cs P ts (.call pname tyArgs args md') ts' →
      (∀ nm : String, Cs.functions[nm]? = C.functions[nm]?) →
      Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types →
      (∀ x ty, Map.find? ctx x = some ty → SimpleTy p.header.typeArgs ty) →
      Q (.cmd (.call pname tyArgs args md')) →
      (∀ e ∈ stmtValueExprs (.cmd (.call pname tyArgs args md')),
        ExprInScope elim allBody maxPolyArity P p.header.typeArgs e) →
      StrataGenerators.Stmt.SpecComplete.CallLeafMFree (octx := opsOver p.header.typeArgs s.octx)
        (tvars := p.header.typeArgs) (pctx := s.bodyPctx allBody)
            (maxPolyArity := maxPolyArity) imm s.procs Cs.knownTypes ctx
        pname tyArgs args) :
    ∀ (st : Statement) {Cs : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String}
      {ctx : VarCtx} {kt : Lambda.KnownTypes} {n : Nat},
      StatementWellTyped P Cs ts L st ts' →
      (∀ nm : String, Cs.functions[nm]? = C.functions[nm]?) → Cs.knownTypes = kt →
      Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types →
      (∀ x ty, Map.find? ctx x = some ty → SimpleTy p.header.typeArgs ty) →
      Statement.AllSub Q st →
      Statement.AllSub
        (fun t => ∀ e ∈ stmtValueExprs t,
          ExprInScope elim allBody maxPolyArity P p.header.typeArgs e) st →
      Statement.AllSub (fun t => ∀ ty, stmtInitTy t = some ty → SimpleTy p.header.typeArgs ty)
        st →
      StrataGenerators.Stmt.SpecComplete.CallOkWith
        (fun kt ctx _ => StrataGenerators.Stmt.SpecComplete.CallLeafMFree (octx := opsOver
          p.header.typeArgs s.octx)
          (tvars := p.header.typeArgs) (pctx := s.bodyPctx allBody)
              (maxPolyArity := maxPolyArity) imm s.procs kt ctx) kt ctx n st
  | .cmd (.cmd _), _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .cmd (.call pname tyArgs args md'), _, _, _, _, _, _, _, hwt, hfun, hkt, hΓ, hsimple,
      hq, hexpr, _ => by
    cases hwt
    rename_i hc
    subst hkt
    exact leaf hc hfun hΓ hsimple hq hexpr
  | .block _ b _, _, _, _, _, _, _, _, hwt, hfun, hkt, hΓ, hsimple, hq, hexpr, hinit => by
    cases hwt
    rename_i hb _
    exact callOkM_of_stmts hs leaf b hb hfun hkt hΓ hsimple hq.2 hexpr.2 hinit.2
  | .ite _ t e _, _, _, _, _, _, _, _, hwt, hfun, hkt, hΓ, hsimple, hq, hexpr, hinit => by
    cases hwt
    · rename_i hcond ht he _
      exact ⟨callOkM_of_stmts hs leaf t ht hfun hkt hΓ hsimple hq.2.1 hexpr.2.1 hinit.2.1,
        callOkM_of_stmts hs leaf e he hfun hkt hΓ hsimple hq.2.2 hexpr.2.2 hinit.2.2⟩
    · rename_i ht he _
      exact ⟨callOkM_of_stmts hs leaf t ht hfun hkt hΓ hsimple hq.2.1 hexpr.2.1 hinit.2.1,
        callOkM_of_stmts hs leaf e he hfun hkt hΓ hsimple hq.2.2 hexpr.2.2 hinit.2.2⟩
  | .loop _ _ _ b _, _, _, _, _, _, _, _, hwt, hfun, hkt, hΓ, hsimple, hq, hexpr, hinit => by
    cases hwt
    rename_i _ _ _ hb _
    exact callOkM_of_stmts hs leaf b hb hfun hkt hΓ hsimple hq.2 hexpr.2 hinit.2
  | .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial

/-- The statement-list form of `callOkM_of_stmt`. -/
theorem callOkM_of_stmts {P : Program} {done : List (List Decl)} {C C' : LContext CoreLParams}
    {s : GenState} {p : Procedure} {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.proc p md] C C' s) {Q : Statement → Prop}
    {imm : List (Identifier Unit)}
    (leaf : ∀ {Cs : LContext CoreLParams} {ts ts' : TypeScopes} {ctx : VarCtx}
      {pname : String} {tyArgs : Option (List LTy)} {args : List (CallArg Expression)}
      {md' : MetaData Expression},
      CmdExtWellTyped Cs P ts (.call pname tyArgs args md') ts' →
      (∀ nm : String, Cs.functions[nm]? = C.functions[nm]?) →
      Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types →
      (∀ x ty, Map.find? ctx x = some ty → SimpleTy p.header.typeArgs ty) →
      Q (.cmd (.call pname tyArgs args md')) →
      (∀ e ∈ stmtValueExprs (.cmd (.call pname tyArgs args md')),
        ExprInScope elim allBody maxPolyArity P p.header.typeArgs e) →
      StrataGenerators.Stmt.SpecComplete.CallLeafMFree (octx := opsOver p.header.typeArgs s.octx)
        (tvars := p.header.typeArgs) (pctx := s.bodyPctx allBody)
            (maxPolyArity := maxPolyArity) imm s.procs Cs.knownTypes ctx
        pname tyArgs args) :
    ∀ (ss : List Statement) {Cs : LContext CoreLParams} {ts ts' : TypeScopes} {L : List String}
      {ctx : VarCtx} {kt : Lambda.KnownTypes} {n : Nat},
      StatementsWellTyped P Cs ts L ss ts' →
      (∀ nm : String, Cs.functions[nm]? = C.functions[nm]?) → Cs.knownTypes = kt →
      Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types →
      (∀ x ty, Map.find? ctx x = some ty → SimpleTy p.header.typeArgs ty) →
      Statements.AllSub Q ss →
      Statements.AllSub
        (fun t => ∀ e ∈ stmtValueExprs t,
          ExprInScope elim allBody maxPolyArity P p.header.typeArgs e) ss →
      Statements.AllSub (fun t => ∀ ty, stmtInitTy t = some ty → SimpleTy p.header.typeArgs ty)
        ss →
      StrataGenerators.Stmt.SpecComplete.CallOkWithList
        (fun kt ctx _ => StrataGenerators.Stmt.SpecComplete.CallLeafMFree (octx := opsOver
          p.header.typeArgs s.octx)
          (tvars := p.header.typeArgs) (pctx := s.bodyPctx allBody)
              (maxPolyArity := maxPolyArity) imm s.procs kt ctx) kt ctx n ss
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | st :: ss, _, _, _, _, _, _, _, hwt, hfun, hkt, hΓ, hsimple, hq, hexpr, hinit => by
    cases hwt
    rename_i hst hrest
    obtain ⟨-, hΓ'⟩ := exprOkE_of_stmt hs st hst hfun hΓ hsimple hexpr.1 hinit.1
    exact ⟨callOkM_of_stmt hs leaf st hst hfun hkt hΓ hsimple hq.1 hexpr.1 hinit.1,
      callOkM_of_stmts hs leaf ss hrest hfun hkt hΓ'
      (stepCtx_simple hsimple (Statement.AllSub.head st hinit.1)) hq.2 hexpr.2 hinit.2⟩
end

/-- A list of in and out arguments interleaves its by-value inputs with its out targets. -/
theorem interleave_of_in_out : ∀ rest : List (CallArg Expression),
    (∀ a ∈ rest, (∃ e, a = CallArg.inArg e) ∨ ∃ v, a = CallArg.outArg v) →
    StrataGenerators.Stmt.Interleave
      ((rest.filterMap fun | .inArg e => some e | _ => none).map CallArg.inArg)
      ((rest.filterMap fun | .outArg v => some v | _ => none).map CallArg.outArg) rest
  | [], _ => .nil
  | a :: tl, h => by
    have htl := interleave_of_in_out tl (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rcases h a List.mem_cons_self with ⟨e, rfl⟩ | ⟨v, rfl⟩
    · simp only [List.filterMap_cons, List.map_cons]
      exact .left htl
    · simp only [List.filterMap_cons, List.map_cons]
      exact .right htl

/-- The arguments of a list of in and out arguments for the callee's inputs are its in
    arguments, and those for the callee's outputs are its out arguments. -/
theorem filter_in_out : ∀ rest : List (CallArg Expression),
    (∀ a ∈ rest, (∃ e, a = CallArg.inArg e) ∨ ∃ v, a = CallArg.outArg v) →
    CallArg.inputArgs rest =
        (rest.filterMap fun | .inArg e => some e | _ => none).map CallArg.inArg ∧
    CallArg.resultArgs rest =
        (rest.filterMap fun | .outArg v => some v | _ => none).map CallArg.outArg
  | [], _ => ⟨rfl, rfl⟩
  | a :: tl, h => by
    obtain ⟨h1, h2⟩ := filter_in_out tl (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rcases h a List.mem_cons_self with ⟨e, rfl⟩ | ⟨v, rfl⟩
    · simp only [CallArg.inputArgs, CallArg.resultArgs, List.filter_cons, List.filterMap_cons,
        List.map_cons] at h1 h2 ⊢
      rw [h1, h2]
      exact ⟨rfl, rfl⟩
    · simp only [CallArg.inputArgs, CallArg.resultArgs, List.filter_cons, List.filterMap_cons,
        List.map_cons] at h1 h2 ⊢
      rw [h1, h2]
      exact ⟨rfl, rfl⟩

/-- In a call whose arguments match its callee's signature, the argument for an input formal in
    the in-out block is an in-out argument, and the one for an input-only formal is an input. -/
theorem inputArg_kind {proc : Procedure} {M I O : @LMonoTySignature Unit}
    (hOut : proc.header.outputs = M ++ O)
    (hIdisj : ∀ k ∈ ListMap.keys I, k ∉ ListMap.keys M)
    (hOdisj : ∀ k ∈ ListMap.keys O, k ∉ ListMap.keys (M ++ I))
    {lhs : List Expression.Ident} {x : Expression.Ident} {a : CallArg Expression}
    (h : WF.inputArgMatches proc.header.outputs.keys lhs x a = true) :
    (x ∈ ListMap.keys M → ∃ v, a = CallArg.inoutArg v) ∧
      (x ∈ ListMap.keys I → ∃ e, a = CallArg.inArg e) := by
  have hkeys : proc.header.outputs.keys = ListMap.keys M ++ ListMap.keys O := by
    rw [hOut, ListMap_keys_append]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp
      (List.isSome_idxOf?.mpr (List.mem_append_left (ListMap.keys O) hx))
    rw [hkeys] at h
    simp only [WF.inputArgMatches, hk] at h
    cases a with
    | inArg e => simp only [Bool.false_eq_true] at h
    | inoutArg v => exact ⟨v, rfl⟩
    | outArg v => simp only [Bool.false_eq_true] at h
  · have hnone : (ListMap.keys M ++ ListMap.keys O).idxOf? x = none := by
      rw [List.idxOf?_eq_none_iff]
      intro hmem
      rcases List.mem_append.mp hmem with hM | hO
      · exact hIdisj x hx hM
      · refine hOdisj x hO ?_
        rw [ListMap_keys_append]
        exact List.mem_append_right _ hx
    rw [hkeys] at h
    simp only [WF.inputArgMatches, hnone] at h
    cases a with
    | inArg e => exact ⟨e, rfl⟩
    | inoutArg v => simp only [Bool.false_eq_true] at h
    | outArg v => simp only [Bool.false_eq_true] at h

/-- In a call whose arguments match its callee's signature, the argument for an output formal in
    the in-out block is an in-out argument, and the one for an output-only formal is an out
    argument. -/
theorem resultArg_kind {proc : Procedure} {M I O : @LMonoTySignature Unit}
    (hIn : proc.header.inputs = M ++ I)
    (hOdisj : ∀ k ∈ ListMap.keys O, k ∉ ListMap.keys (M ++ I))
    {z : Expression.Ident} {a : CallArg Expression}
    (h : WF.outputArgMatches proc.header.inputs.keys z a = true) :
    (z ∈ ListMap.keys M → ∃ v, a = CallArg.inoutArg v) ∧
      (z ∈ ListMap.keys O → ∃ v, a = CallArg.outArg v) := by
  have hkeys : proc.header.inputs.keys = ListMap.keys M ++ ListMap.keys I := by
    rw [hIn, ListMap_keys_append]
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · rw [hkeys] at h
    have hcont : (ListMap.keys M ++ ListMap.keys I).contains z = true :=
      List.contains_iff_mem.mpr (List.mem_append_left _ hz)
    cases a with
    | inArg e => simp only [WF.outputArgMatches, Bool.false_eq_true] at h
    | inoutArg v => exact ⟨v, rfl⟩
    | outArg v =>
      simp only [WF.outputArgMatches, hcont, Bool.not_true, Bool.false_eq_true] at h
  · have hnot : (ListMap.keys M ++ ListMap.keys I).contains z = false := by
      rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem, ← ListMap_keys_append]
      exact hOdisj z hz
    rw [hkeys] at h
    cases a with
    | inArg e => simp only [WF.outputArgMatches, Bool.false_eq_true] at h
    | inoutArg v => simp only [WF.outputArgMatches, hnot, Bool.false_eq_true] at h
    | outArg v => exact ⟨v, rfl⟩


/-- The argument lists of a call that matches its callee's signature have the lengths of the
    callee's inputs and outputs. -/
theorem call_args_lengths {proc : Procedure} {args : List (CallArg Expression)}
    {M I O : @LMonoTySignature Unit}
    (hIn : proc.header.inputs = M ++ I) (hOut : proc.header.outputs = M ++ O)
    (hm : WF.ArgsMatchSignature proc args) :
    (CallArg.inputArgs args).length = M.length + I.length ∧
      (CallArg.resultArgs args).length = M.length + O.length := by
  constructor
  · rw [length_inputArgs, hm.inputCount, hIn, StrataGenerators.Stmt.lm_length_append]
  · rw [length_resultArgs, hm.resultCount, hOut, StrataGenerators.Stmt.lm_length_append]

/-- If each argument matches the formal at its position, and a match for a formal in the first
    block `Mk` is an in-out argument while a match for a formal in the second block `Rk`
    satisfies `Q`, then the arguments at positions below `Mk.length` are in-out and the rest
    satisfy `Q`. -/
theorem arg_kind_at {keys Mk Rk : List Expression.Ident} {l : List (CallArg Expression)}
    {R : Expression.Ident → CallArg Expression → Prop} {Q : CallArg Expression → Prop}
    (hkeys : keys = Mk ++ Rk)
    (hmatch : ∀ p ∈ keys.zip l, R p.1 p.2)
    (hkind : ∀ x a, R x a →
      (x ∈ Mk → ∃ v, a = CallArg.inoutArg v) ∧ (x ∈ Rk → Q a))
    (hlen : l.length = keys.length) :
    ∀ j (hj : j < l.length),
      (j < Mk.length → ∃ v, l[j] = CallArg.inoutArg v) ∧ (Mk.length ≤ j → Q l[j]) := by
  intro j hj
  have hjk : j < keys.length := hlen ▸ hj
  have hmem : (keys[j]'hjk, l[j]) ∈ keys.zip l := by
    refine List.mem_iff_getElem.mpr ⟨j, ?_, ?_⟩
    · simp only [List.length_zip, Nat.lt_min]
      exact ⟨hjk, hj⟩
    · simp only [List.getElem_zip]
  have hkind' := hkind _ _ (hmatch _ hmem)
  have hkj := List.getElem_of_eq hkeys hjk
  refine ⟨fun hjM => hkind'.1 ?_, fun hjM => hkind'.2 ?_⟩
  · rw [hkj, List.getElem_append_left hjM]
    exact List.getElem_mem _
  · rw [hkj, List.getElem_append_right hjM]
    exact List.getElem_mem _

/-- A list of arguments whose first `m` entries are in-out arguments and whose later entries
    are not in-out arguments never has an in-out argument after a non-in-out one. -/
theorem pairwise_inout_of_kinds {l : List (CallArg Expression)} {m : Nat}
    (hk : ∀ j (hj : j < l.length),
      (j < m → ∃ v, l[j] = CallArg.inoutArg v) ∧
        (m ≤ j → ¬ ∃ v, l[j] = CallArg.inoutArg v)) :
    l.Pairwise (fun a b => (∃ v, b = CallArg.inoutArg v) → ∃ v, a = CallArg.inoutArg v) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij hbj
  by_cases hjm : j < m
  · exact (hk i hi).1 (by omega)
  · exact absurd hbj ((hk j hj).2 (by omega))

/-- In a call whose arguments match its callee's signature, an in-out argument never follows an
    input or an out argument. -/
theorem call_args_pairwise {proc : Procedure} {args : List (CallArg Expression)}
    {M I O : @LMonoTySignature Unit}
    (hIn : proc.header.inputs = M ++ I) (hOut : proc.header.outputs = M ++ O)
    (hIdisj : ∀ k ∈ ListMap.keys I, k ∉ ListMap.keys M)
    (hOdisj : ∀ k ∈ ListMap.keys O, k ∉ ListMap.keys (M ++ I))
    (hm : WF.ArgsMatchSignature proc args) :
    args.Pairwise (fun a b => (∃ v, b = CallArg.inoutArg v) → ∃ v, a = CallArg.inoutArg v) := by
  obtain ⟨hlenI, hlenO⟩ := call_args_lengths hIn hOut hm
  have hkeysIn : proc.header.inputs.keys = ListMap.keys M ++ ListMap.keys I := by
    rw [hIn, ListMap_keys_append]
  have hkeysOut : proc.header.outputs.keys = ListMap.keys M ++ ListMap.keys O := by
    rw [hOut, ListMap_keys_append]
  have hlenI' : (CallArg.inputArgs args).length = proc.header.inputs.keys.length := by
    rw [hlenI, ListMap.keys.length, hIn, StrataGenerators.Stmt.lm_length_append]
  have hlenO' : (CallArg.resultArgs args).length = proc.header.outputs.keys.length := by
    rw [hlenO, ListMap.keys.length, hOut, StrataGenerators.Stmt.lm_length_append]
  have hkindI := arg_kind_at (Q := fun a => ∃ e, a = CallArg.inArg e)
    (R := fun x a => WF.inputArgMatches proc.header.outputs.keys (CallArg.getLhs args) x a = true)
    hkeysIn
    (fun p hp => hm.inputsMatch p hp)
    (fun x a h => inputArg_kind hOut hIdisj hOdisj h)
    hlenI'
  have hkindO := arg_kind_at (Q := fun a => ∃ v, a = CallArg.outArg v)
    (R := fun x a => WF.outputArgMatches proc.header.inputs.keys x a = true) hkeysOut
    (fun p hp => hm.outputsMatch p hp)
    (fun x a h => resultArg_kind hIn hOdisj h)
    hlenO'
  have hpwI : (CallArg.inputArgs args).Pairwise
      (fun a b => (∃ v, b = CallArg.inoutArg v) → ∃ v, a = CallArg.inoutArg v) := by
    refine pairwise_inout_of_kinds (m := M.length) (fun j hj => ⟨?_, ?_⟩)
    · intro hjM
      exact (hkindI j hj).1 (by rwa [ListMap.keys.length])
    · intro hjM hv
      obtain ⟨e, he⟩ := (hkindI j hj).2 (by rwa [ListMap.keys.length])
      obtain ⟨v, hv⟩ := hv
      rw [he] at hv
      exact absurd hv (by simp only [reduceCtorEq, not_false_eq_true])
  have hpwO : (CallArg.resultArgs args).Pairwise
      (fun a b => (∃ v, b = CallArg.inoutArg v) → ∃ v, a = CallArg.inoutArg v) := by
    refine pairwise_inout_of_kinds (m := M.length) (fun j hj => ⟨?_, ?_⟩)
    · intro hjM
      exact (hkindO j hj).1 (by rwa [ListMap.keys.length])
    · intro hjM hv
      obtain ⟨e, he⟩ := (hkindO j hj).2 (by rwa [ListMap.keys.length])
      obtain ⟨v, hv⟩ := hv
      rw [he] at hv
      exact absurd hv (by simp only [reduceCtorEq, not_false_eq_true])
  rw [List.pairwise_iff_forall_sublist]
  intro a b hsub hb
  obtain ⟨v, hv⟩ := hb
  subst hv
  cases a with
  | inoutArg w => exact ⟨w, rfl⟩
  | inArg e =>
    have hs : List.Sublist (List.filter _ [CallArg.inArg e, CallArg.inoutArg v])
        (CallArg.inputArgs args) := List.Sublist.filter _ hsub
    have hs' : List.Sublist [CallArg.inArg e, CallArg.inoutArg v] (CallArg.inputArgs args) := hs
    have hpair := hpwI.sublist hs'
    simp only [List.pairwise_pair] at hpair
    exact hpair ⟨v, rfl⟩
  | outArg e =>
    have hs : List.Sublist (List.filter _ [CallArg.outArg e, CallArg.inoutArg v])
        (CallArg.resultArgs args) := List.Sublist.filter _ hsub
    have hs' : List.Sublist [CallArg.outArg e, CallArg.inoutArg v] (CallArg.resultArgs args) := hs
    have hpair := hpwO.sublist hs'
    simp only [List.pairwise_pair] at hpair
    exact hpair ⟨v, rfl⟩


/-- The arguments of a call that matches its callee's signature are the callee's in-out block,
    followed by an interleaving of by-value inputs, one for each input-only formal, and out
    targets, one for each output-only formal. -/
theorem call_args_decompose {proc : Procedure} {args : List (CallArg Expression)}
    {M I O : @LMonoTySignature Unit}
    (hIn : proc.header.inputs = M ++ I) (hOut : proc.header.outputs = M ++ O)
    (hIdisj : ∀ k ∈ ListMap.keys I, k ∉ ListMap.keys M)
    (hOdisj : ∀ k ∈ ListMap.keys O, k ∉ ListMap.keys (M ++ I))
    (hm : WF.ArgsMatchSignature proc args)
    (hnames : (CallArg.getInoutArgs args).map (·.name) = (ListMap.keys M).map (·.name)) :
    ∃ (exprs : List Expression.Expr) (outs : List Expression.Ident) (mask : List Bool),
      exprs.length = I.length ∧ outs.length = O.length ∧
      args = M.map (fun p => CallArg.inoutArg p.1) ++
        StrataGenerators.Stmt.mergeBy mask (exprs.map CallArg.inArg)
          (outs.map CallArg.outArg) := by
  obtain ⟨ids, rest, hargs, hrest⟩ :=
    inout_split args (call_args_pairwise hIn hOut hIdisj hOdisj hm)
  have hkinds : ∀ a ∈ rest, (∃ e, a = CallArg.inArg e) ∨ ∃ v, a = CallArg.outArg v := by
    intro a ha
    cases a with
    | inArg e => exact Or.inl ⟨e, rfl⟩
    | inoutArg v => exact absurd rfl (hrest _ ha v)
    | outArg v => exact Or.inr ⟨v, rfl⟩
  have hinj : Function.Injective (fun x : Identifier Unit => x.name) := by
    intro a b hab
    cases a
    cases b
    simp only at hab
    subst hab
    rfl
  have hgio : CallArg.getInoutArgs args = ids := by
    rw [hargs]
    have happ : CallArg.getInoutArgs (ids.map CallArg.inoutArg ++ rest) =
        CallArg.getInoutArgs (ids.map CallArg.inoutArg) ++ CallArg.getInoutArgs rest := by
      simp only [CallArg.getInoutArgs, List.filterMap_append]
    rw [happ, getInoutArgs_map_inoutArg, getInoutArgs_of_no_inout rest hrest, List.append_nil]
  have hids : ids = ListMap.keys M := by
    rw [hgio] at hnames
    exact (List.map_injective_iff.mpr hinj) hnames
  obtain ⟨hf1, hf2⟩ := filter_in_out rest hkinds
  have hidsLen : ids.length = M.length := by
    rw [hids, ListMap.keys.length]
  have hfi : (CallArg.inputArgs args) = ids.map CallArg.inoutArg ++
      (rest.filterMap fun | .inArg e => some e | _ => none).map CallArg.inArg := by
    rw [← hf1, hargs]
    simp only [CallArg.inputArgs, List.filter_append]
    congr 1
    exact List.filter_eq_self.mpr (fun a ha => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      rfl)
  have hfr : (CallArg.resultArgs args) = ids.map CallArg.inoutArg ++
      (rest.filterMap fun | .outArg v => some v | _ => none).map CallArg.outArg := by
    rw [← hf2, hargs]
    simp only [CallArg.resultArgs, List.filter_append]
    congr 1
    exact List.filter_eq_self.mpr (fun a ha => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      rfl)
  obtain ⟨hlenI, hlenO⟩ := call_args_lengths hIn hOut hm
  obtain ⟨mask, hmask⟩ := StrataGenerators.Stmt.mergeBy_surjective
    (interleave_of_in_out rest hkinds)
  refine ⟨rest.filterMap (fun | .inArg e => some e | _ => none),
    rest.filterMap (fun | .outArg v => some v | _ => none), mask, ?_, ?_, ?_⟩
  · rw [hfi, List.length_append, List.length_map, List.length_map, hidsLen] at hlenI
    omega
  · rw [hfr, List.length_append, List.length_map, List.length_map, hidsLen] at hlenO
    omega
  · rw [hmask, hargs, hids, keys_map_inoutArg]


/-- Inversion of the typing of a call. -/
theorem call_wellTyped_inv {Cs : LContext CoreLParams} {P : Program} {ts ts' : TypeScopes}
    {pname : String} {tyArgs : Option (List LTy)} {args : List (CallArg Expression)}
    {md : MetaData Expression}
    (h : CmdExtWellTyped Cs P ts (.call pname tyArgs args md) ts') :
    ∃ (proc : Procedure) (σ : List (TyIdentifier × LMonoTy)),
      Program.Procedure.find? P ⟨pname, ()⟩ = some proc ∧
      WF.WFcallProp P pname args ∧
      (∀ i (hi : i < (CallArg.getInputExprs args).length)
           (hj : i < proc.header.inputs.values.length),
        match (CallArg.getInputExprs args)[i] with
        | .read _ x none => ts.find? x =
            some (.forAll [] (LMonoTy.subst (Strata.Util.HMaps.ofScopes [σ])
              (proc.header.inputs.values[i])))
        | e => ExprWellTyped Cs ts e
            (LMonoTy.subst (Strata.Util.HMaps.ofScopes [σ]) (proc.header.inputs.values[i]))) ∧
      (∀ i (hi : i < (CallArg.getLhs args).length)
           (hj : i < proc.header.outputs.values.length),
        ts.find? ((CallArg.getLhs args)[i]) =
          some (.forAll [] (LMonoTy.subst (Strata.Util.HMaps.ofScopes [σ])
            (proc.header.outputs.values[i])))) ∧
      tyArgs = some (proc.header.typeArgs.map
        (fun a => .forAll [] (LMonoTy.subst (Strata.Util.HMaps.ofScopes [σ]) (.ftvar a)))) := by
  cases h
  rename_i proc σ hfind htyArgs hwk hlhs hin hout hwf hequiv
  exact ⟨proc, σ, hfind, hwf, hin, hout, htyArgs⟩

/-- A procedure declaration among well-typed declarations is a well-typed procedure. -/
theorem procWellTyped_of_mem {P : Program} {ts : TypeScopes} {p : Procedure}
    {md : MetaData Expression} :
    ∀ {ds : List Decl} {C C'' : LContext CoreLParams},
      DeclsWellTyped P C ts ds C'' → Decl.proc p md ∈ ds → ∃ Cx, ProcWellTyped P Cx ts p
  | [], _, _, _, h => absurd h List.not_mem_nil
  | d :: ds, C, _, .cons _ _ _ _ _ _ hd hrest, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · cases hd with
      | proc _ _ _ hp => exact ⟨_, hp⟩
    · exact procWellTyped_of_mem hrest hmem'

/-- The signature that the generator records for a procedure with the generator's three blocks
    has those blocks. -/
theorem generatedProcSig_of_blocks {p : Procedure} {M I O : @LMonoTySignature Unit}
    (hIn : p.header.inputs = M ++ I) (hOut : p.header.outputs = M ++ O)
    (hOdisj : ∀ k ∈ ListMap.keys O, k ∉ ListMap.keys (M ++ I)) :
    (generatedProcSig p).M = M ∧ (generatedProcSig p).I = I ∧ (generatedProcSig p).O = O := by
  have hdisj : ∀ k ∈ ListMap.keys I, k ∉ ListMap.keys O := by
    intro k hkI hkO
    refine hOdisj k hkO ?_
    rw [ListMap_keys_append]
    exact List.mem_append_right _ hkI
  have hM : ProgramGen.commonPrefix p.header.inputs p.header.outputs = M := by
    show ProgramGen.commonPrefixList p.header.inputs p.header.outputs = M
    rw [hIn, hOut]
    exact commonPrefix_of_decomp hdisj
  refine ⟨hM, ?_, ?_⟩
  · show p.header.inputs.drop (ProgramGen.commonPrefix p.header.inputs p.header.outputs).length = I
    rw [hM, hIn]
    exact List.drop_left
  · show p.header.outputs.drop
      (ProgramGen.commonPrefix p.header.inputs p.header.outputs).length = O
    rw [hM, hOut]
    exact List.drop_left

/-- A generated expression is not a variable without an annotation. -/
theorem not_fvar_none_of_shaped {tv : List TyIdentifier} {e : Expression.Expr}
    (h : ExprShaped tv e) (m : Core.ExpressionMetadata) (x : Expression.Ident) :
    e ≠ .read m x none := by
  intro heq
  obtain ⟨-, n, hn⟩ := h
  subst heq
  cases hn

/-- The by-value inputs of a call whose arguments are built from a recipe are the recipe's
    inputs. -/
theorem stmtValueExprs_mkArgs (pname : String) (tyArgs : Option (List LTy))
    (md : MetaData Expression) (M T : @LMonoTySignature Unit) (exprs : List Expression.Expr)
    (mask : List Bool) :
    stmtValueExprs (.cmd (.call pname tyArgs (StrataGenerators.Stmt.mkArgs M T exprs mask) md)) =
      exprs := by
  have h1 : ∀ f : CallArg Expression → Option Expression.Expr,
      (∀ q : Identifier Unit × LMonoTy, f (CallArg.inoutArg q.1) = none) →
      (M.map (fun q => CallArg.inoutArg (P := Expression) q.1)).filterMap f = [] := by
    intro f hf
    rw [List.filterMap_eq_nil_iff]
    intro a ha
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    exact hf q
  have h2 : ∀ f : CallArg Expression → Option Expression.Expr,
      (∀ e, f (CallArg.inArg e) = some e) → ∀ es : List Expression.Expr,
      (es.map CallArg.inArg).filterMap f = es := by
    intro f hf es
    induction es with
    | nil => rfl
    | cons e tl ih => simp only [List.map_cons, List.filterMap_cons, hf, ih]
  simp only [stmtValueExprs]
  rw [StrataGenerators.Stmt.mkArgs, List.filterMap_append,
    StrataGenerators.Stmt.filterMap_mergeBy_left _ mask _ _
      (by rintro a ha; obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha; rfl),
    h1 _ (fun q => rfl), List.nil_append]
  exact h2 _ (fun e => rfl) exprs

/-- A call of a well-typed body of a procedure in scope meets the size-free call recipe of the
    generator: its callee is a procedure declared earlier, its type arguments are drawn by the
    type sampler, its arguments are the callee's in-out block with the by-value inputs and the out
    targets interleaved, the inputs are reached by `genLExpr`, and the in-out arguments and out
    targets are writable variables of the scope. -/
theorem callLeafMFree_of_call {P : Program} {done : List (List Decl)}
    {C C' Cs : LContext CoreLParams} {s : GenState} {p : Procedure} {md : MetaData Expression}
    {ss : List Statement} {opq : Bool}
    (hs : StepSetup elim allBody maxPolyArity P done [.proc p md] C C' s)
    (hpw : ProcWellTyped P C [] p)
    (hbody : p.body = .structured ss opq)
    {imm : List (Identifier Unit)}
    {ts ts' : TypeScopes} {ctx : VarCtx} {pname : String} {tyArgs : Option (List LTy)}
    {args : List (CallArg Expression)} {md' : MetaData Expression}
    (hc : CmdExtWellTyped Cs P ts (.call pname tyArgs args md') ts')
    (hfun : ∀ nm : String, Cs.functions[nm]? = C.functions[nm]?)
    (hΓ : Strata.Util.HMaps.Equiv ts (procToTCtx ctx).types)
    (hearlier : ∃ j < done.flatten.length, ∃ p' md'', P.decls[j]? = some (Decl.proc p' md'') ∧
      p'.header.name.name = pname)
    (hnamed : ∀ q md'', Decl.proc q md'' ∈ P.decls → q.header.name.name = pname →
      (CallArg.getInoutArgs args).map (·.name) = q.header.getInoutParams.keys.map (·.name))
    (hnoimm : ∀ x ∈ CallArg.getLhs args, x ∉ imm)
    (hcmd : CmdExt.call pname tyArgs args md' ∈ stmtsCmds ss)
    (hbv : ∀ ty ∈ stmtCallTys (.cmd (.call pname tyArgs args md')), NoBitvecApplied ty)
    (hexpr : ∀ e ∈ stmtValueExprs (.cmd (.call pname tyArgs args md')),
      ExprInScope elim allBody maxPolyArity P p.header.typeArgs e) :
    StrataGenerators.Stmt.SpecComplete.CallLeafMFree (octx := opsOver p.header.typeArgs s.octx)
      (tvars := p.header.typeArgs)
      (pctx := s.bodyPctx allBody) (maxPolyArity := maxPolyArity) imm s.procs
          Cs.knownTypes ctx pname tyArgs args := by
  obtain ⟨rest, hpos⟩ := hs.position
  obtain ⟨j, hj, p', md'', hjdecl, hname⟩ := hearlier
  have hmemdone : Decl.proc p' md'' ∈ done.flatten := by
    have hget : P.decls[j]? = done.flatten[j]? := by
      rw [hpos, List.append_assoc, List.getElem?_append_left hj]
    exact List.mem_of_getElem? (hget.symm.trans hjdecl)
  have hmemP : Decl.proc p' md'' ∈ P.decls := hs.mem_program (List.mem_append_left _ hmemdone)
  have hfind' := procedure_find?_of_mem (decls := P.decls) hmemP hs.programNames.1
  obtain ⟨proc, σ, hfind, hwf, hin, hout, htyArgs⟩ := call_wellTyped_inv hc
  have hpname : p'.header.name = ⟨pname, ()⟩ := by rw [← hname]
  rw [hpname] at hfind'
  have hproc : proc = p' := Option.some.inj (hfind.symm.trans hfind')
  subst hproc
  obtain ⟨Cx, hpw'⟩ := procWellTyped_of_mem hs.preTyped hmemdone
  obtain ⟨M, I, O, hIn, hOut, hIdisj, hOdisj⟩ :=
    hs.scope.procedures.signatureBlocks proc md'' hmemP
  obtain ⟨hsM, hsI, hsO⟩ := generatedProcSig_of_blocks hIn hOut hOdisj
  have hsgmem : generatedProcSig proc ∈ s.procs :=
    (hs.agrees.procs _).mpr ⟨proc, md'', hmemdone, rfl⟩
  have hnames : (CallArg.getInoutArgs args).map (·.name) = (ListMap.keys M).map (·.name) := by
    rw [hnamed proc md'' hmemP hname,
      getInoutParams_of_blocks proc.header M I O hIn hOut hIdisj hOdisj]
  obtain ⟨exprs, outs, mask, hexl, houtl, hargs⟩ :=
    call_args_decompose hIn hOut hIdisj hOdisj (hwf.argsMatch hfind) hnames
  have hnd : proc.header.typeArgs.Nodup := hpw'.typeArgsNodup
  have hfvI : ∀ ty ∈ proc.header.inputs.values, ∀ v ∈ ty.freeVars, v ∈ proc.header.typeArgs :=
    fun ty hty v hv => hpw'.noUndeclaredVars v
      (List.mem_append_left _
        (StrataGenerators.Stmt.SpecComplete.mem_freeVars_list_iff.mpr ⟨ty, hty, hv⟩))
  have hfvO : ∀ ty ∈ proc.header.outputs.values, ∀ v ∈ ty.freeVars, v ∈ proc.header.typeArgs :=
    fun ty hty v hv => hpw'.noUndeclaredVars v
      (List.mem_append_right _
        (StrataGenerators.Stmt.SpecComplete.mem_freeVars_list_iff.mpr ⟨ty, hty, hv⟩))
  -- The instantiation of the callee's type parameters.
  set S : Lambda.Subst := Strata.Util.HMaps.ofScopes [σ] with hS
  set σvals : List LMonoTy := proc.header.typeArgs.map (fun a => LMonoTy.subst S (.ftvar a))
    with hσvals
  have hsubst : ∀ ty, (∀ v ∈ ty.freeVars, v ∈ proc.header.typeArgs) →
      LMonoTy.subst (Strata.Util.HMaps.ofScopes [proc.header.typeArgs.zip σvals]) ty =
        LMonoTy.subst S ty := fun ty h => subst_zip_map_eq S hnd h
  have hσlen : σvals.length = proc.header.typeArgs.length := List.length_map ..
  have htyArgsEq : tyArgs = StrataGenerators.Stmt.callTyArgs proc.header.typeArgs
      (proc.header.typeArgs.zip σvals) := by
    rw [htyArgs]
    show _ = some (proc.header.typeArgs.map _)
    congr 1
    refine List.map_congr_left (fun a ha => ?_)
    rw [hsubst (.ftvar a) (fun v hv => by
      simp only [LMonoTy.freeVars, List.mem_singleton] at hv
      rw [hv]; exact ha)]
  -- The targets of the call, with the types that the instantiated output-only formals give them.
  set σ' : List (TyIdentifier × LMonoTy) := proc.header.typeArgs.zip σvals with hσ'
  set tysO : List LMonoTy := (StrataGenerators.Stmt.substSig σ' O).values with htysO
  have hOlen : tysO.length = O.length := by
    rw [htysO, ListMap.values_length, StrataGenerators.Stmt.substSig_length]
  have hlenT : outs.length ≤ tysO.length := by omega
  set T : @LMonoTySignature Unit := outs.zip tysO with hT
  have hTfst : T.map Prod.fst = outs := List.map_fst_zip hlenT
  have hTkeys : ListMap.keys T = outs := by
    rw [ListMap.keys_eq_map_fst]
    exact hTfst
  have hTvals : T.values = tysO := by
    rw [ListMap.values_eq_map_snd]
    exact List.map_snd_zip (by omega)
  have hTout : T.map (fun q => CallArg.outArg (P := Expression) q.1) =
      outs.map CallArg.outArg := by
    calc T.map (fun q => CallArg.outArg (P := Expression) q.1)
        = (T.map Prod.fst).map CallArg.outArg := by rw [List.map_map]; rfl
      _ = outs.map CallArg.outArg := by rw [hTfst]
  have hTargs : args = StrataGenerators.Stmt.mkArgs M T exprs mask := by
    rw [hargs, StrataGenerators.Stmt.mkArgs, hTout]
  set Ml : List (Identifier Unit × LMonoTy) := M.toList with hMl
  set Il : List (Identifier Unit × LMonoTy) := I.toList with hIl
  set Ol : List (Identifier Unit × LMonoTy) := O.toList with hOl
  have hgi : CallArg.getInputExprs args =
      Ml.map (fun q => LExpr.read genLoc q.1 none) ++ exprs := by
    rw [hTargs]
    exact StrataGenerators.Stmt.getIn_mkArgs M T exprs mask
  have hgl : CallArg.getLhs args = Ml.map Prod.fst ++ outs := by
    rw [hTargs, StrataGenerators.Stmt.getLhs_mkArgs, hTkeys, ListMap.keys_eq_map_fst]
    rfl
  have hvalIn : proc.header.inputs.values = Ml.map Prod.snd ++ Il.map Prod.snd := by
    rw [hIn, ListMap.values_append, ListMap.values_eq_map_snd, ListMap.values_eq_map_snd]
    rfl
  have hvalOut : proc.header.outputs.values = Ml.map Prod.snd ++ Ol.map Prod.snd := by
    rw [hOut, ListMap.values_append, ListMap.values_eq_map_snd, ListMap.values_eq_map_snd]
    rfl
  have hMlen : Ml.length = M.length := rfl
  -- The in-out arguments are variables of the scope at the instantiated types.
  have hMtyped : ∀ i (hi : i < Ml.length),
      Map.find? ctx (Ml[i]'hi).1 = some (LMonoTy.subst S (Ml[i]'hi).2) := by
    intro i hi
    have hi1 : i < (CallArg.getInputExprs args).length := by
      simp only [hgi, List.length_append, List.length_map]
      omega
    have hj1 : i < proc.header.inputs.values.length := by
      simp only [hvalIn, List.length_append, List.length_map]
      omega
    have hty := hin i hi1 hj1
    have hg : (CallArg.getInputExprs args)[i]'hi1 = LExpr.read genLoc (Ml[i]'hi).1 none := by
      rw [List.getElem_of_eq hgi hi1,
        List.getElem_append_left (by simpa only [List.length_map] using hi), List.getElem_map]
    have hv : proc.header.inputs.values[i]'hj1 = (Ml[i]'hi).2 := by
      rw [List.getElem_of_eq hvalIn hj1,
        List.getElem_append_left (by simpa only [List.length_map] using hi), List.getElem_map]
    rw [hg, hv] at hty
    exact StrataGenerators.Stmt.SpecComplete.procToTCtx_find_rev ctx _ _
      ((hΓ.find? _).symm.trans hty)
  have hMusable : (StrataGenerators.Stmt.substSig σ' M).all
      (StrataGenerators.Stmt.usableName imm ctx) = true := by
    refine List.all_eq_true.mpr (fun q hq => ?_)
    have hq' : q ∈ Ml.map (fun r => (r.1, LMonoTy.subst (Strata.Util.HMaps.ofScopes [σ']) r.2)) :=
      hq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq0
    have hfv : ∀ v ∈ (Ml[i]'hi).2.freeVars, v ∈ proc.header.typeArgs := by
      refine hfvI _ ?_
      rw [hvalIn]
      exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi))
    have hfind := hMtyped i hi
    rw [← hsubst _ hfv] at hfind
    have hnot : (Ml[i]'hi).1 ∉ imm := by
      refine hnoimm _ ?_
      rw [hgl]
      exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi))
    simp only [StrataGenerators.Stmt.usableName, StrataGenerators.Stmt.reusable, VarCtx.find?,
      hfind, hnot, beq_self_eq_true, List.contains_eq_mem, decide_false, Bool.not_false,
      Bool.and_self, Bool.true_or]
  -- The out targets are variables of the scope at the instantiated types.
  have hTtyped : ∀ k (hk : k < outs.length),
      Map.find? ctx (outs[k]'hk) = some (tysO[k]'(by omega)) := by
    intro k hk
    have hkO : k < Ol.length := by
      show k < O.length
      omega
    have hi1 : Ml.length + k < (CallArg.getLhs args).length := by
      simp only [hgl, List.length_append, List.length_map]
      omega
    have hj1 : Ml.length + k < proc.header.outputs.values.length := by
      simp only [hvalOut, List.length_append, List.length_map]
      omega
    have hty := hout _ hi1 hj1
    have hg : (CallArg.getLhs args)[Ml.length + k]'hi1 = outs[k] := by
      rw [List.getElem_of_eq hgl hi1,
        List.getElem_append_right (by simp only [List.length_map]; omega)]
      simp only [List.length_map, Nat.add_sub_cancel_left]
    have hv : proc.header.outputs.values[Ml.length + k]'hj1 = (Ol[k]'hkO).2 := by
      rw [List.getElem_of_eq hvalOut hj1,
        List.getElem_append_right (by simp only [List.length_map]; omega)]
      simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_map]
    rw [hg, hv] at hty
    have hfind := StrataGenerators.Stmt.SpecComplete.procToTCtx_find_rev ctx _ _
      ((hΓ.find? _).symm.trans hty)
    have hfv : ∀ v ∈ (Ol[k]'hkO).2.freeVars, v ∈ proc.header.typeArgs := by
      refine hfvO _ ?_
      rw [hvalOut]
      exact List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem hkO))
    rw [← hsubst _ hfv] at hfind
    have htys : tysO[k]'(by omega) =
        LMonoTy.subst (Strata.Util.HMaps.ofScopes [σ']) (Ol[k]'hkO).2 := by
      have hvals := StrataGenerators.Stmt.substSig_values_getElem σ' O k
        (by rw [ListMap.values_length, StrataGenerators.Stmt.substSig_length]; exact hkO)
        (by rw [ListMap.values_length]; exact hkO)
      refine hvals.trans ?_
      congr 1
      rw [List.getElem_of_eq (ListMap.values_eq_map_snd O)
        (by rw [ListMap.values_length]; exact hkO)]
      exact List.getElem_map (f := Prod.snd) (l := Ol)
    rw [htys]
    exact hfind
  have hTentries : ∀ q ∈ T.toList, ∃ (k : Nat) (hk : k < outs.length),
      q = (outs[k]'hk, tysO[k]'(by omega)) := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
    have hzip : k < (outs.zip tysO).length := hk
    rw [List.length_zip] at hzip
    exact ⟨k, by omega, List.getElem_zip ..⟩
  have hTmem : ∀ k (hk : k < outs.length), outs[k]'hk ∈ CallArg.getLhs args := by
    intro k hk
    rw [hgl]
    exact List.mem_append_right _ (List.getElem_mem hk)
  have hTwritable : ∀ q ∈ T.toList, Map.find? (VarCtx.writable imm ctx) q.1 = some q.2 := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := hTentries q hq
    exact find?_writable ctx (hTtyped k hk) (hnoimm _ (hTmem k hk))
  have hclosed : ∀ q ∈ (generatedProcSig proc).O.toList,
      ∀ v ∈ q.2.freeVars, v ∈ (generatedProcSig proc).typeArgs := by
    intro q hq v hv
    rw [hsO] at hq
    refine hfvO q.2 ?_ v hv
    rw [hvalOut]
    exact List.mem_append_right _ (List.mem_map_of_mem hq)
  have hnobv : ∀ t ∈ σvals, ∀ k, ("bitvec", k + 1) ∉ getTypeConsArities t := by
    intro t ht k hk
    have hmem : t ∈ stmtCallTys (.cmd (.call pname tyArgs args md')) := by
      rw [htyArgs]
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      simp only [stmtCallTys, List.mem_filterMap, List.mem_map]
      exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact absurd (hbv t hmem ("bitvec", k + 1) hk rfl) (Nat.succ_ne_zero k)
  have hvalues : stmtValueExprs (.cmd (.call pname tyArgs args md')) = exprs := by
    rw [hTargs]
    exact stmtValueExprs_mkArgs pname tyArgs md' M T exprs mask
  refine ⟨generatedProcSig proc, σvals, exprs, mask, T, ⟨hsgmem, hname, ?_, htyArgsEq, ?_, ?_,
    hTwritable, hnd, hclosed⟩, ?_, ?_⟩
  · rw [hsM]
    exact hTargs
  · rw [hsM]
    exact hMusable
  · rw [hsO]
    exact hTvals
  · exact StrataGenerators.Stmt.SpecComplete.call_sampler_of_procWellTyped hpw opq hbody
      proc.header.typeArgs σvals _ hnd hσlen hnobv (by rw [← htyArgsEq]; exact hcmd)
      (by rw [← htyArgsEq]; exact hc)
  · rw [hsI]
    refine List.forall₂_iff_get.mpr ⟨?_, fun i h1 h2 => ?_⟩
    · rw [ListMap.values_length, StrataGenerators.Stmt.substSig_length]
      exact hexl
    · have hiI : i < Il.length := by
        show i < I.length
        omega
      have hi' : i < exprs.length := h1
      have hi1 : Ml.length + i < (CallArg.getInputExprs args).length := by
        simp only [hgi, List.length_append, List.length_map]
        omega
      have hj1 : Ml.length + i < proc.header.inputs.values.length := by
        simp only [hvalIn, List.length_append, List.length_map]
        omega
      have hty := hin _ hi1 hj1
      have hg : (CallArg.getInputExprs args)[Ml.length + i]'hi1 = exprs[i]'hi' := by
        rw [List.getElem_of_eq hgi hi1,
          List.getElem_append_right (by simp only [List.length_map]; omega)]
        simp only [List.length_map, Nat.add_sub_cancel_left]
      have hv : proc.header.inputs.values[Ml.length + i]'hj1 = (Il[i]'hiI).2 := by
        rw [List.getElem_of_eq hvalIn hj1,
          List.getElem_append_right (by simp only [List.length_map]; omega)]
        simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_map]
      rw [hg, hv] at hty
      have hmem : exprs[i]'hi' ∈ stmtValueExprs (.cmd (.call pname tyArgs args md')) := by
        rw [hvalues]
        exact List.getElem_mem hi'
      have hscope := hexpr _ hmem
      have hne := not_fvar_none_of_shaped hscope.1
      have hwt : ExprWellTyped Cs ts (exprs[i]'hi') (LMonoTy.subst S (Il[i]'hiI).2) := by
        generalize exprs[i]'hi' = e at hty hne
        cases e with
        | read m x ann =>
          cases ann with
          | none => exact absurd rfl (hne m x)
          | some t => exact hty
        | _ => exact hty
      have hreach := exprReach_of_stmt hs hfun hΓ hwt hscope
      have hfv : ∀ v ∈ (Il[i]'hiI).2.freeVars, v ∈ proc.header.typeArgs := by
        refine hfvI _ ?_
        rw [hvalIn]
        exact List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem hiI))
      have htyI : ((StrataGenerators.Stmt.substSig σ' I).values)[i]'h2 =
          LMonoTy.subst (Strata.Util.HMaps.ofScopes [σ']) (Il[i]'hiI).2 := by
        have hvals := StrataGenerators.Stmt.substSig_values_getElem σ' I i h2
          (by rw [ListMap.values_length]; exact hiI)
        refine hvals.trans ?_
        congr 1
        rw [List.getElem_of_eq (ListMap.values_eq_map_snd I)
          (by rw [ListMap.values_length]; exact hiI)]
        exact List.getElem_map (f := Prod.snd) (l := Il)
      simp only [List.get_eq_getElem]
      convert hreach using 2
      exact htyI.trans (hsubst _ hfv)



/-- When the formal types of a procedure are simple, so is the type of every variable in the
    scope that the generator threads through the body: the formals, the in-out inputs again, and
    the saved old values. -/
theorem signatureTypesSimple_of_blocks {p : Procedure} {M I O : ListMap (Identifier Unit) LMonoTy}
    (hIn : p.header.inputs = M ++ I) (hOut : p.header.outputs = M ++ O)
    (hsig : ∀ ty ∈ p.header.inputs.values ++ p.header.outputs.values,
      SimpleTy p.header.typeArgs ty) :
    ∀ x ty, Map.find? (M ++ I ++ (M ++ O) ++ oldVars M) x = some ty →
      SimpleTy p.header.typeArgs ty := by
    intro x ty hfind
    have hvalIn : ∀ y t, List.Mem (y, t) (M ++ I) → t ∈ p.header.inputs.values := by
      intro y t h
      rw [hIn, ListMap.values_eq_map_snd]
      exact List.mem_map.mpr ⟨(y, t), h, rfl⟩
    have hvalOut : ∀ y t, List.Mem (y, t) (M ++ O) → t ∈ p.header.outputs.values := by
      intro y t h
      rw [hOut, ListMap.values_eq_map_snd]
      exact List.mem_map.mpr ⟨(y, t), h, rfl⟩
    have hm := Map.find?_mem _ x ty hfind
    refine hsig ty ?_
    simp only [List.mem_append]
    rcases List.mem_append.mp hm with hm1 | hold
    · rcases List.mem_append.mp hm1 with hMI | hMO
      · exact Or.inl (hvalIn x ty hMI)
      · exact Or.inr (hvalOut x ty hMO)
    · obtain ⟨⟨g, t⟩, hg, hgeq⟩ := List.mem_map.mp hold
      simp only [Prod.mk.injEq] at hgeq
      obtain ⟨-, rfl⟩ := hgeq
      exact Or.inl (hvalIn g t (List.mem_append_left _ hg))

/-- Every call of a well-typed body of a procedure in scope meets the size-free call recipe: it
    names a procedure declared earlier, its type arguments are drawn by the sampler of type
    arguments (the typing and the absence of an applied `bitvec` give this), its in-out arguments
    are those of the callee, its inputs are reached by `genLExpr`, and its out arguments are
    writable variables of the scope. -/
theorem callOkMList_of_scope {P : Program} {done : List (List Decl)} {C C' : LContext CoreLParams}
    {s : GenState} {p : Procedure} {md : MetaData Expression} {ss : List Statement} {opq : Bool}
    {M I O : ListMap (Identifier Unit) LMonoTy}
    (hs : StepSetup elim allBody maxPolyArity P done [.proc p md] C C' s)
    (hpw : ProcWellTyped P C [] p)
    (hbody : p.body = .structured ss opq) (hblocks : SignatureBlocksOf p M I O)
    {ts₁ : TypeScopes}
    (hty : StatementsWellTyped P C (procBodyScopes [] p) [] ss ts₁) :
    StrataGenerators.Stmt.SpecComplete.CallOkMList (octx := opsOver p.header.typeArgs s.octx)
      (tvars := p.header.typeArgs)
      (pctx := s.bodyPctx allBody) (maxPolyArity := maxPolyArity)
          (ListMap.keys I ++ ListMap.keys (oldVars M)) s.procs
      C.knownTypes (M ++ I ++ (M ++ O) ++ oldVars M) ss := by
  obtain ⟨rest, hpos⟩ := hs.position
  have hmem : Decl.proc p md ∈ P.decls :=
    hs.mem_program (List.mem_append_right _ (List.mem_singleton_self _))
  have hmd : md = .empty := hs.scope.program.declMetadataEmpty _ hmem
  subst hmd
  have hblocks' := hblocks
  obtain ⟨hIn, hOut, hIdisj, hOdisj⟩ := hblocks
  obtain ⟨-, hbodyScope⟩ := procScopes_equiv_of_blocks M I O hpw hIn hOut hIdisj hOdisj
  have hsig := hs.scope.procedures.signatureTypesSimple p _ hmem
  have hproc : procStmts p = ss := by
    simp only [procStmts, hbody]
  have hinit := hs.scope.statements.initTypesSimple p _ hmem
  have hexpr := stmtValueExprs_inScope hs.scope hs.elimOk hs.arity hmem
  rw [hproc] at hinit hexpr
  have hnotImm := notImm_of_modifiable hpw hbody hblocks'
  -- The facts about each statement of the body.
  have hprocAt : P.decls[done.flatten.length]? = some (Decl.proc p .empty) := by
    rw [hpos, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have hA1 := hs.scope.procedures.callsEarlierOnly done.flatten.length p .empty hprocAt
  have hA2 := hs.scope.procedures.inoutArgsNamedLikeCallee p _ hmem
  have hA4 : Statements.AllSub (fun t => ∀ v ∈ Stmt.modifiedVars t,
      v ∈ ListMap.keys p.header.outputs ++ Block.definedVars ss false) ss := by
    refine allSubList_modifiedVars ss (fun v hv => ?_)
    have hmod := hpw.modRights v
    rw [hbody] at hmod
    exact hmod hv
  have hA5 := hs.scope.program.noBitvecApplied.2.2.2 p _ hmem
  have hA6 : Statements.AllSub (fun t => ∀ c, t = .cmd c → c ∈ stmtsCmds ss) ss :=
    allSubList_cmds ss (fun c hc => hc)
  rw [hproc] at hA1 hA2 hA5
  have hQ := Statements.AllSub.and ss (Statements.AllSub.and ss (Statements.AllSub.and ss
    (Statements.AllSub.and ss hA1 hA2) hA4) hA5) hA6
  have hsimple := signatureTypesSimple_of_blocks hIn hOut hsig
  refine callOkM_of_stmts hs ?_ ss hty (fun nm => rfl) rfl hbodyScope hsimple hQ hexpr hinit
  intro Cs ts ts' ctx pname tyArgs args md' hc hfun hΓ _ hq hex
  obtain ⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, h6⟩ := hq
  exact callLeafMFree_of_call hs hpw hbody hc hfun hΓ (h1 pname tyArgs args md' rfl)
    (h2 pname tyArgs args md' rfl) (fun x hx => hnotImm x (h4 x hx)) (h6 _ rfl) h5.2 hex


/-- Every expression of a well-typed body of a procedure in scope is reached by `genLExpr` at
    every large enough depth, in the scope that the generator threads through the body. -/
theorem exprOkEList_of_scope {P : Program} {done : List (List Decl)} {C C' : LContext CoreLParams}
    {s : GenState} {p : Procedure} {md : MetaData Expression} {ss : List Statement} {opq : Bool}
    {M I O : ListMap (Identifier Unit) LMonoTy}
    (hs : StepSetup elim allBody maxPolyArity P done [.proc p md] C C' s)
    (hpw : ProcWellTyped P C [] p)
    (hbody : p.body = .structured ss opq) (hblocks : SignatureBlocksOf p M I O)
    {ts₁ : TypeScopes}
    (hty : StatementsWellTyped P C (procBodyScopes [] p) [] ss ts₁) :
    StrataGenerators.Stmt.SpecComplete.ExprOkEList (octx := opsOver p.header.typeArgs s.octx)
      (tvars := p.header.typeArgs)
      (pctx := s.bodyPctx allBody) (maxPolyArity := maxPolyArity)
          (M ++ I ++ (M ++ O) ++ oldVars M) ss := by
  have hmem : Decl.proc p md ∈ P.decls :=
    hs.mem_program (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨hIn, hOut, hIdisj, hOdisj⟩ := hblocks
  obtain ⟨-, hbodyScope⟩ := procScopes_equiv_of_blocks M I O hpw hIn hOut hIdisj hOdisj
  have hsig := hs.scope.procedures.signatureTypesSimple p _ hmem
  have hproc : procStmts p = ss := by
    simp only [procStmts, hbody]
  have hinit := hs.scope.statements.initTypesSimple p _ hmem
  have hexpr := stmtValueExprs_inScope hs.scope hs.elimOk hs.arity hmem
  rw [hproc] at hinit hexpr
  exact exprOkE_of_stmts hs ss hty (fun nm => rfl) hbodyScope
    (signatureTypesSimple_of_blocks hIn hOut hsig) hexpr hinit

/-- After the procedure step the state agrees with the typing context: the name is reserved, the
    callable signature is recorded, and nothing else changes. -/
theorem stateAgrees_procStep {done : List (List Decl)} {C : LContext CoreLParams} {s : GenState}
    {p : Procedure} {md : MetaData Expression}
    (hag : StateAgrees (famOf elim) done C s) :
    StateAgrees (famOf elim) (done ++ [[.proc p md]]) C
      (procStepState s p p.header.name.name) := by
  have hflat := flatten_append_singleton done [Decl.proc p md]
  have hfuncs : (done.flatten ++ [Decl.proc p md]).flatMap declFuncs =
      done.flatten.flatMap declFuncs := by
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      declFuncs]
  refine
    { ctx := hag.ctx
      reserved := ?_
      aliases := ?_
      baseTypes := ?_
      tyCons := ?_
      dtCons := ?_
      vocab := hag.vocab
      octx := ?_
      pctx := ?_
      derivedPctx := ?_
      procs := ?_ }
  · intro n hn
    rw [hflat]
    simp only [procStepState, List.mem_cons] at hn
    rcases hn with hn | hn
    · right
      simp only [List.flatMap_append, List.map_append, List.mem_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.mem_map, List.mem_flatMap]
      refine Or.inr ⟨p.header.name, ?_, by rw [hn]⟩
      simp only [Decl.names, Decl.name, List.mem_singleton]
    · rcases hag.reserved n hn with h | h
      · exact Or.inl h
      · right
        rw [List.flatMap_append, List.map_append, List.mem_append]
        exact Or.inl h
  · have h := hag.aliases
    simp only [aliasesOf, hflat, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.append_nil] at h ⊢
    exact h
  · intro n
    change n ∈ s.baseTypes ↔ _
    rw [hag.baseTypes n, hflat]
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
  · intro kc
    change kc ∈ s.tyCons ↔ _
    rw [hag.tyCons kc, hflat]
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
  · intro kc
    change kc ∈ s.dtCons ↔ _
    rw [hag.dtCons kc, hflat]
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
  · intro q
    change q ∈ s.octx.ops ↔ _
    rw [hag.octx q, hflat, hfuncs]
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
  · intro q
    change q ∈ s.pctx ↔ _
    rw [hag.pctx q, hflat, hfuncs]
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
  · intro q
    change q ∈ s.derivedPctx ↔ _
    rw [hag.derivedPctx q, hflat]
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
  · intro sig
    show sig ∈ (_ :: s.procs) ↔ _
    rw [hflat, List.mem_cons, hag.procs sig]
    constructor
    · rintro (h | ⟨p', md', hmem, h⟩)
      · exact ⟨p, md, List.mem_append_right _ (List.mem_singleton_self _), by rw [h]; rfl⟩
      · exact ⟨p', md', List.mem_append_left _ hmem, h⟩
    · rintro ⟨p', md', hmem, h⟩
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact Or.inr ⟨p', md', hmem, h⟩
      · obtain ⟨rfl, rfl⟩ := Decl.proc.inj (List.mem_singleton.mp hmem)
        exact Or.inl (by rw [h]; rfl)

/-- A procedure declaration, typed and in the scope of the generator, is one step of the
    generator, and the state it reaches agrees with the context after it. The step needs the
    procedure's signature blocks, contract expressions and body statements to be reachable from the
    state's operator contexts. -/
theorem traceStep_procedure {P : Program} {done : List (List Decl)} {C C' : LContext CoreLParams}
    {s : GenState} {p : Procedure} {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.proc p md] C C' s) :
    StepFrom (famOf elim) allBody maxPolyArity done [.proc p md] C' s := by
  have hmem : Decl.proc p md ∈ P.decls :=
    hs.mem_program (List.mem_append_right _ (List.mem_singleton_self _))
  have hmd : md = .empty := hs.scope.program.declMetadataEmpty _ hmem
  subst hmd
  obtain ⟨hpw, hC'⟩ := declsWellTyped_proc_inv hs.typed
  have hag := hs.agrees
  have hscope := hs.scope
  have hnamesA := hscope.program.namesInAlphabet
  -- The shape of the declaration and its typing.
  obtain ⟨ss, opq, hbody⟩ := hscope.procedures.structuredBodies p _ hmem
  obtain ⟨M, I, O, hIn, hOut, hIdisj, hOdisj⟩ := hscope.procedures.signatureBlocks p _ hmem
  have hblocks : SignatureBlocksOf p M I O := ⟨hIn, hOut, hIdisj, hOdisj⟩
  have hproc : procStmts p = ss := by
    simp only [procStmts, hbody]
  obtain ⟨hinScope, hbodyScope⟩ := procScopes_equiv_of_blocks M I O hpw hIn hOut hIdisj hOdisj
  obtain ⟨ts₁, hty⟩ : ∃ ts₁,
      StatementsWellTyped P C (procBodyScopes [] p) [] ss ts₁ := by
    have hb := hpw.bodyTyped
    rw [hbody] at hb
    cases hb with
    | structured _ ts₁ _ h => exact ⟨ts₁, h⟩
  -- The generator's context is the one the body is typed against.
  have hpwS : ProcWellTyped P s.C [] p := ProcWellTyped.transport hag.ctx.symm hpw
  obtain ⟨ts₁S, htyS⟩ : ∃ ts₁,
      StatementsWellTyped P s.C (procBodyScopes [] p) [] ss ts₁ := by
    have hb := hpwS.bodyTyped
    rw [hbody] at hb
    cases hb with
    | structured _ ts₁ _ h => exact ⟨ts₁, h⟩
  -- The name of the procedure is drawn fresh.
  have hnameMem : p.header.name ∈ (Decl.proc p .empty).names := by
    simp only [Decl.names, Decl.name, List.mem_singleton]
  obtain ⟨hnameAlpha, hnm⟩ := hs.fresh_name hmem hnameMem
  -- Facts about the signature, the contracts and the names.
  obtain ⟨hTyAlpha, hFormalAlpha, hLemmaAlpha, hLabelAlpha, hStmtAlpha⟩ := hnamesA.2.2.2 p _ hmem
  have hsimple := hscope.procedures.signatureTypesSimple p _ hmem
  have hclauses := hscope.procedures.clausesDefault p _ hmem
  have hinNodup : (ListMap.keys M ++ ListMap.keys I).Nodup := by
    have h := hpw.inputsNodup
    rw [hIn, ListMap_keys_append] at h
    exact h
  have houtNodup : (ListMap.keys M ++ ListMap.keys O).Nodup := by
    have h := hpw.outputsNodup
    rw [hOut, ListMap_keys_append] at h
    exact h
  have hMkeys : ∀ x ∈ M.keys, x ∈ p.header.inputs.keys ++ p.header.outputs.keys := by
    intro x hx
    rw [hIn, ListMap_keys_append]
    exact List.mem_append_left _ (List.mem_append_left _ hx)
  have hIkeys : ∀ x ∈ I.keys, x ∈ p.header.inputs.keys ++ p.header.outputs.keys := by
    intro x hx
    rw [hIn, ListMap_keys_append]
    exact List.mem_append_left _ (List.mem_append_right _ hx)
  have hOkeys : ∀ x ∈ O.keys, x ∈ p.header.inputs.keys ++ p.header.outputs.keys := by
    intro x hx
    rw [hOut, ListMap_keys_append]
    exact List.mem_append_right _ (List.mem_append_right _ hx)
  have hInScope : ∀ c ∈ p.spec.preconditions.values ++ p.spec.postconditions.values,
      ExprInScope elim allBody maxPolyArity P p.header.typeArgs c.expr := by
    intro c hc
    have hce : c.expr ∈ procContractExprs p := List.mem_map.mpr ⟨c, hc, rfl⟩
    exact ⟨(hscope.expressions.generatedExprs.1.2 p _ hmem).1 _ hce,
      (hs.arity.1.2 p _ hmem).1 _ hce,
      hscope.expressions.bodyPolyOps.imp id fun hbody => (hbody.2 p _ hmem).1 _ hce,
      (hscope.expressions.polyInstSimple.1.2 p _ hmem).1 _ hce,
      hs.elimOk.imp id fun hno => (hno.1.2 p _ hmem).1 _ hce⟩
  -- The size-free side conditions of the body.
  have hshape : InGenShapeList ss := by
    refine inGenShapeList_of_wt ss hty ?_
    rw [← hproc]
    exact hscope.statements.metadataDefault p _ hmem
  have hwr := writesOkList_of_procWellTyped hpw hbody hblocks
  have hok : AlphabetOkEList p.header.typeArgs ss := by
    refine alphabetOkEList_of_scope ss ?_ ?_
    · rw [← hproc]
      exact hStmtAlpha
    · rw [← hproc]
      exact hscope.statements.initTypesSimple p _ hmem
  have hcall := callOkMList_of_scope hs hpw hbody hblocks hty
  have hcallS : StrataGenerators.Stmt.SpecComplete.CallOkMList
    (octx := opsOver p.header.typeArgs s.octx)
      (tvars := p.header.typeArgs) (pctx := s.bodyPctx allBody) (maxPolyArity := maxPolyArity)
      (ListMap.keys I ++ ListMap.keys (oldVars M)) s.procs
      s.C.knownTypes
      (M ++ I ++ (M ++ O) ++ oldVars M) ss := by
    rw [hag.ctx.knownTypes]
    exact hcall
  have hexpr := exprOkEList_of_scope hs hpw hbody hblocks hty
  obtain ⟨K, hK⟩ := StrataGenerators.Stmt.SpecComplete.spec_complete_chain_ev_match
    (octx := opsOver p.header.typeArgs s.octx) (tvars := p.header.typeArgs)
      (pctx := s.bodyPctx allBody) (maxPolyArity := maxPolyArity) P
    (ListMap.keys I ++ ListMap.keys (oldVars M)) s.procs ss
    { s.C with rigidTypeVars := s.C.rigidTypeVars ++ p.header.typeArgs } (procBodyScopes [] p) []
    _ (htyS.withRigid (s.C.rigidTypeVars ++ p.header.typeArgs))
    (M ++ I ++ (M ++ O) ++ oldVars M) hbodyScope hshape hwr hok hcallS hexpr
  -- At every large enough bound the procedure is in the support of `genProcedure`.
  have hlen := le_eventually (p.header.typeArgs.length + (M.keys.map (·.name)).length +
    (I.keys.map (·.name)).length + (O.keys.map (·.name)).length +
    p.spec.preconditions.keys.length + p.spec.postconditions.keys.length + ss.length +
    p.header.lemmas.length)
  have htys : Eventually fun N => ∀ ty ∈ p.header.inputs.values ++ p.header.outputs.values,
      ty ∈ SPMF.support (genLMonoTy (G := SPMF) p.header.typeArgs N) :=
    Eventually.forall_mem _ fun ty hty' => genLMonoTy_eventually (hsimple ty hty')
  have hpre : Eventually fun N => ∀ c ∈ p.spec.preconditions.values, c.expr ∈ SPMF.support
      (genLExpr (G := SPMF) (sigFctx (M ++ I)) (opsOver p.header.typeArgs s.octx)
        (s.bodyPctx allBody) p.header.typeArgs [] N
        .bool (maxPolyArity := maxPolyArity)) :=
    Eventually.forall_mem _ fun c hc =>
      eventually_genLExpr_of_inScope hs hinScope (hpw.preconditionsTyped c hc).1
        (hpw.preconditionsTyped c hc).2.2
        (hInScope c (List.mem_append_left _ hc))
  have hpost : Eventually fun N => ∀ c ∈ p.spec.postconditions.values, c.expr ∈ SPMF.support
      (genLExpr (G := SPMF) (sigFctx (M ++ I ++ (M ++ O) ++ oldVars M))
        (opsOver p.header.typeArgs s.octx) (s.bodyPctx allBody) p.header.typeArgs [] N .bool
        (maxPolyArity := maxPolyArity)) :=
    Eventually.forall_mem _ fun c hc =>
      eventually_genLExpr_of_inScope hs hbodyScope (hpw.postconditionsTyped c hc).1
        (hpw.postconditionsTyped c hc).2.2
        (hInScope c (List.mem_append_right _ hc))
  have hchain : Eventually fun N => ∃ ctx', ((ss, ctx') : List Statement × VarCtx) ∈
        SPMF.support (StrataGenerators.Stmt.genStmtChain (G := SPMF)
          (opsOver p.header.typeArgs s.octx) p.header.typeArgs
          (ListMap.keys I ++ ListMap.keys (oldVars M)) s.procs []
          { s.C with rigidTypeVars := s.C.rigidTypeVars ++ p.header.typeArgs }
          (M ++ I ++ (M ++ O) ++ oldVars M) (s.bodyPctx allBody) N ss.length N
          (maxPolyArity := maxPolyArity)) :=
    (hK.and (le_eventually K)).mono fun N ⟨h, hNK⟩ =>
      (h N hNK).imp fun _ hctx' => hctx'.2.2
  have hproc_ev : Eventually fun N => p ∈ SPMF.support (genProcedure (G := SPMF) s.octx s.procs
      s.C s.Γ N N (s.bodyPctx allBody) (maxStmtSeqLen := N)
      (maxPolyArity := maxPolyArity)) := by
    refine (hlen.and (htys.and (hpre.and (hpost.and hchain)))).mono ?_
    intro N ⟨hN, hTy, hPre, hPost, ctx', hCh⟩
    have hTyOf : ∀ ty, ty ∈ p.header.inputs.values ++ p.header.outputs.values →
        ty ∈ SPMF.support (genLMonoTy (G := SPMF) p.header.typeArgs N) := hTy
    have hMNames : ∀ x ∈ M.keys.map (·.name), x ∈ SPMF.support (genIdentName (G := SPMF)) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (hFormalAlpha y (hMkeys y hy)).1
    have hINames : ∀ x ∈ I.keys.map (·.name), x ∈ SPMF.support (genIdentName (G := SPMF)) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (hFormalAlpha y (hIkeys y hy)).1
    have hONames : ∀ x ∈ O.keys.map (·.name), x ∈ SPMF.support (genIdentName (G := SPMF)) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (hFormalAlpha y (hOkeys y hy)).1
    refine genProcedure_complete s.octx s.procs s.C s.Γ N N p M I O ss ctx' hbody hIn hOut hIdisj
      hOdisj hnameAlpha.1 hpw.typeArgsNodup (by omega) (fun x hx => (hTyAlpha x hx).1)
      (List.nodup_append.mp hinNodup).1 (by omega) hMNames ?_
      (List.nodup_append.mp hinNodup).2.1 (by omega) hINames ?_
      (List.nodup_append.mp houtNodup).2.1 (by omega) hONames ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ss.length (by omega) hCh (by omega)
      (fun l hl => (hLemmaAlpha l hl).1)
    · intro ty hm
      refine hTyOf ty ?_
      rw [hIn, ListMap.values_append]
      exact List.mem_append_left _ (List.mem_append_left _ hm)
    · intro ty hm
      refine hTyOf ty ?_
      rw [hIn, ListMap.values_append]
      exact List.mem_append_left _ (List.mem_append_right _ hm)
    · intro ty hm
      refine hTyOf ty ?_
      rw [hOut, ListMap.values_append]
      exact List.mem_append_right _ (List.mem_append_right _ hm)
    · exact (StrataGenerators.Function.mem_support_genNameList_iff N _).mpr ⟨by omega, fun l hl =>
        (hLabelAlpha l (List.mem_append_left _ hl)).1⟩
    · exact fun c hc => (hclauses c (List.mem_append_left _ hc)).1
    · exact fun c hc => (hclauses c (List.mem_append_left _ hc)).2
    · exact hPre
    · exact (StrataGenerators.Function.mem_support_genNameList_iff N _).mpr ⟨by omega, fun l hl =>
        (hLabelAlpha l (List.mem_append_right _ hl)).1⟩
    · exact fun c hc => (hclauses c (List.mem_append_right _ hc)).1
    · exact fun c hc => (hclauses c (List.mem_append_right _ hc)).2
    · exact hPost
  refine ⟨procStepState s p p.header.name.name, ?_, ?_⟩
  · exact extendProcedure_eventually hproc_ev rfl hnm hnameAlpha.2
  · rw [hC']
    exact stateAgrees_procStep hag

/-! ### The function step -/

/-- In a program inside the generator's scope that calls no eliminator unless `elim` holds, every
    expression of a function that a declaration gives meets the scope facts of an expression over
    the function's type parameters, with the polymorphic functions of its own recursive block
    allowed. -/
theorem exprInScope_of_declFunc {P : Program} (hscope : InGeneratorScopeAt allBody P)
    (helim : elim = true ∨ NoElimCalls P) (harity : PolyArityOk P maxPolyArity) {d : Decl}
    (hd : d ∈ P.decls) {f : Function} (hf : f ∈ declFuncs d) {e : Expression.Expr}
    (he : e ∈ f.toLFunc.exprs) :
    ExprInScopeWith elim allBody maxPolyArity P (recBlockPoly d) f.typeArgs e :=
  ⟨hscope.expressions.generatedExprs.1.1 d hd f hf e he, harity.1.1 d hd f hf e he,
    hscope.expressions.bodyPolyOps.imp id fun hbody => hbody.1 d hd f hf e he,
    hscope.expressions.polyInstSimple.1.1 d hd f hf e he,
    helim.imp id fun hno => hno.1.1 d hd f hf e he⟩

/-- In a program inside the generator's scope that calls no eliminator unless `elim` holds, every
    expression of a function that a function declaration gives meets the scope facts of an
    expression over the function's type parameters. -/
theorem exprInScope_of_func {P : Program} (hscope : InGeneratorScopeAt allBody P)
    (helim : elim = true ∨ NoElimCalls P) (harity : PolyArityOk P maxPolyArity) {f : Function}
    {md : MetaData Expression} (hd : Decl.func f md ∈ P.decls) {e : Expression.Expr}
    (he : e ∈ f.toLFunc.exprs) : ExprInScope elim allBody maxPolyArity P f.typeArgs e :=
  (exprInScope_of_declFunc hscope helim harity hd (List.mem_singleton_self f) he).mono
    (fun _ ho => by
      obtain ⟨_, _, hdeq, _⟩ := ho
      exact absurd hdeq (by simp only [reduceCtorEq, not_false_eq_true]))

/-- The body of a function is one of its expressions. -/
theorem body_mem_exprs {f : Function} {b : Expression.Expr} (h : f.body = some b) :
    b ∈ f.toLFunc.exprs := by
  simp only [LFuncG.exprs, LFuncDefined.toLFunc, Strata.DL.Util.Func.exprs, h, List.mem_append,
    Option.toList_some, List.mem_singleton, true_or]

/-- The expression of a precondition of a function is one of its expressions. -/
theorem precondition_mem_exprs {f : Function} {p}
    (h : p ∈ f.preconditions) : p.expr ∈ f.toLFunc.exprs := by
  simp only [LFuncG.exprs, LFuncDefined.toLFunc, Strata.DL.Util.Func.exprs, List.mem_append,
    List.mem_map]
  exact Or.inl (Or.inr ⟨p, h, rfl⟩)

/-- An axiom of a function is one of its expressions. -/
theorem axiom_mem_exprs {f : Function} {a : Expression.Expr} (h : a ∈ f.axioms) :
    a ∈ f.toLFunc.exprs := by
  simp only [LFuncG.exprs, LFuncDefined.toLFunc, Strata.DL.Util.Func.exprs, List.mem_append]
  exact Or.inl (Or.inl (Or.inr h))

/-- The declaration `d` is a function or a block of recursive functions. -/
def IsFuncDecl (d : Decl) : Prop :=
  (∃ f md, d = .func f md) ∨ ∃ fs md, d = .recFuncBlock fs md

/-- The declaration `d` is a function, a block of recursive functions, a `distinct` assertion or
    an axiom: a declaration that adds no type, no alias and no procedure. -/
def IsFuncDistinctOrAxiom (d : Decl) : Prop :=
  IsFuncDecl d ∨ (∃ n es md, d = .distinct n es md) ∨ ∃ a md, d = .ax a md

/-- A function, a block of recursive functions, a `distinct` assertion and an axiom are not types
    or procedures, and the function names that they introduce are those of their functions. -/
theorem IsFuncDistinctOrAxiom.facts {d : Decl} (hd : IsFuncDistinctOrAxiom d) :
    (∀ td md, d ≠ Decl.type td md) ∧ (∀ p md, d ≠ Decl.proc p md) ∧
      d.funcNames.map (·.name) = (declFuncs d).map (·.name.name) := by
  rcases hd with (⟨f, md, rfl⟩ | ⟨fs, md, rfl⟩) | ⟨n, es, md, rfl⟩ | ⟨a, md, rfl⟩
  · refine ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h), ?_⟩
    simp only [Decl.funcNames, declFuncs, List.map_cons, List.map_nil]
  · refine ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h), ?_⟩
    simp only [Decl.funcNames, declFuncs, List.map_map]
    rfl
  · exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h), rfl⟩
  · exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h), rfl⟩

/-- After the step of a group of function declarations, blocks of recursive functions and
    `distinct` assertions the state agrees with the typing context: the names are reserved, and
    the functions are registered in the operator context, or in the scheme context for a
    function with type parameters. -/
theorem stateAgrees_funcsGroupStep {done : List (List Decl)} {C C' : LContext CoreLParams}
    {s s₁ : GenState} {ds : List Decl} {rs : List String}
    (hds : ∀ d ∈ ds, IsFuncDistinctOrAxiom d)
    (hrs : ∀ n ∈ rs, n ∈ (ds.flatMap Decl.names).map (·.name))
    (hag : StateAgrees (famOf elim) done C s)
    (hext : FactoryExtendedBy (fun f g => g = f) C C' ((ds.flatMap declFuncs).map (·.toLFunc)))
    (hreg : s.registerFuncs (ds.flatMap declFuncs) = some s₁) :
    StateAgrees (famOf elim) (done ++ [ds]) C' { s₁ with reserved := rs ++ s.reserved } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := registerFuncs_spec hreg
  have hctx : LookupEquiv s₁.C C' := hag.ctx.of_extended (registerFuncs_extended hreg) hext
  have hflat := flatten_append_singleton done ds
  have hmemType : ∀ td md, Decl.type td md ∈ done.flatten ++ ds ↔
      Decl.type td md ∈ done.flatten := by
    intro td md
    rw [List.mem_append]
    exact ⟨fun h => h.elim id fun h => absurd rfl ((hds _ h).facts.1 td md), Or.inl⟩
  have hmemProc : ∀ p md, Decl.proc p md ∈ done.flatten ++ ds ↔
      Decl.proc p md ∈ done.flatten := by
    intro p md
    rw [List.mem_append]
    exact ⟨fun h => h.elim id fun h => absurd rfl ((hds _ h).facts.2.1 p md), Or.inl⟩
  have hfuncs : (done.flatten ++ ds).flatMap declFuncs =
      done.flatten.flatMap declFuncs ++ ds.flatMap declFuncs := List.flatMap_append
  have hexists : ∀ P : Function → Prop,
      (∃ f' ∈ done.flatten.flatMap declFuncs ++ ds.flatMap declFuncs, P f') ↔
        (∃ f' ∈ done.flatten.flatMap declFuncs, P f') ∨ ∃ f' ∈ ds.flatMap declFuncs, P f' := by
    intro P
    simp only [List.mem_append, or_and_right, exists_or]
  have hnames : ds.flatMap (fun d => d.funcNames.map (·.name)) =
      (ds.flatMap declFuncs).map (·.name.name) := by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun d hd => (hds d hd).facts.2.2
  have hfnmem : ∀ n, n ∈ C'.functions ↔
      n ∈ C.functions ∨ n ∈ ds.flatMap (fun d => d.funcNames.map (·.name)) := by
    intro n
    rw [hnames]
    constructor
    · intro h
      rcases hext.no_other n h with h | h
      · exact Or.inl h
      · right
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
        exact List.mem_map.mpr ⟨f, hf, rfl⟩
    · rintro (h | h)
      · exact Lambda.FactoryG.getElem?_some_implies_mem
          (hext.preserves_old n _ (Lambda.FactoryG.getElem?_of_mem h))
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
        obtain ⟨g, hg, -⟩ := hext.contains_new f.toLFunc (List.mem_map_of_mem hf)
        exact Lambda.FactoryG.getElem?_some_implies_mem hg
  refine
    { ctx := hctx
      reserved := ?_
      aliases := ?_
      baseTypes := ?_
      tyCons := ?_
      dtCons := ?_
      vocab := ?_
      octx := ?_
      pctx := ?_
      derivedPctx := ?_
      procs := ?_ }
  · intro n hn
    rw [hflat]
    simp only [List.mem_append] at hn
    rcases hn with hn | hn
    · right
      rw [List.flatMap_append, List.map_append, List.mem_append]
      exact Or.inr (hrs n hn)
    · rcases hag.reserved n (h1 ▸ hn) with h | h
      · exact Or.inl h
      · right
        rw [List.flatMap_append, List.map_append, List.mem_append]
        exact Or.inl h
  · have h := hag.aliases
    change s₁.Γ = _
    have hnoSyn : ds.filterMap (fun d => match d with
        | .type (.syn ts) _ =>
          some ({ typeArgs := ts.typeArgs, name := ts.name, type := ts.type } : TypeAlias)
        | _ => none) = [] := by
      refine List.filterMap_eq_nil_iff.mpr fun d hd => ?_
      rcases hds d hd with (⟨f, md, rfl⟩ | ⟨fs, md, rfl⟩) | ⟨n, es, md, rfl⟩ | ⟨a, md, rfl⟩ <;> rfl
    rw [h2, h]
    simp only [aliasesOf, hflat, List.filterMap_append, hnoSyn, List.append_nil]
  · intro n
    change n ∈ s₁.baseTypes ↔ _
    rw [h3, hag.baseTypes n, hflat]
    simp only [hmemType]
  · intro kc
    change kc ∈ s₁.tyCons ↔ _
    rw [h4, hag.tyCons kc, hflat]
    simp only [hmemType]
  · intro kc
    change kc ∈ s₁.dtCons ↔ _
    rw [h5, hag.dtCons kc, hflat]
    simp only [hmemType]
  · have hv := hag.vocab
    rw [← hext.knownTypes_eq] at hv
    change (∀ k, C'.knownTypes[k]? = some 0 → k ∈ s₁.baseTypes ∨ (k, 0) ∈ s₁.dtCons) ∧
      (∀ k n, C'.knownTypes[k]? = some n → n ≠ 0 → k ≠ "arrow" → k ≠ "bitvec" →
        (k, n) ∈ s₁.tyCons ∨ (k, n) ∈ s₁.dtCons) ∧ C'.knownTypes["arrow"]? = some 2
    rw [h3, h4, h5]
    exact hv
  · intro q
    change q ∈ s₁.octx.ops ↔ _
    rw [h8 q, hag.octx q, hflat, hfuncs, hexists (fun f' => funcOpEntry f' = some q)]
    simp only [hmemType, or_assoc]
  · intro q
    change q ∈ s₁.pctx ↔ _
    rw [h9 q, hag.pctx q, hflat, hfuncs, hexists (fun f' => funcPolyOpEntry f' = some q)]
    simp only [hmemType, or_assoc]
  · intro q
    change q ∈ s₁.derivedPctx ↔ _
    rw [h6, hag.derivedPctx q, hflat]
    simp only [hmemType]
  · intro sig
    change sig ∈ s₁.procs ↔ _
    rw [h7, hag.procs sig, hflat]
    simp only [hmemProc]

/-- After the step of a function declaration or a block of recursive functions the state agrees
    with the typing context: the names are reserved, and the functions are registered in the
    operator context, or in the scheme context for a function with type parameters. -/
theorem stateAgrees_funcsStep {done : List (List Decl)} {C C' : LContext CoreLParams}
    {s s₁ : GenState} {d : Decl} {rs : List String} (hd : IsFuncDecl d)
    (hrs : d.names.map (·.name) = rs) (hag : StateAgrees (famOf elim) done C s)
    (hext : FactoryExtendedBy (fun f g => g = f) C C' ((declFuncs d).map (·.toLFunc)))
    (hreg : s.registerFuncs (declFuncs d) = some s₁) :
    StateAgrees (famOf elim) (done ++ [[d]]) C'
      { s₁ with reserved := rs ++ s.reserved } := by
  subst hrs
  have hfl : [d].flatMap declFuncs = declFuncs d := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine stateAgrees_funcsGroupStep (ds := [d]) (fun d' hd' => ?_) (fun n hn => ?_) hag
    (by rw [hfl]; exact hext) (by rw [hfl]; exact hreg)
  · rw [List.mem_singleton.mp hd']
    exact Or.inl hd
  · simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hn

/-- A well-typed expression of a function in the generator's scope is reached by `genLExpr` at
    every large enough depth over the function's formals, at the arity cap `maxPolyArity`. -/
theorem eventually_genLExpr_of_funcInScope {P : Program} {done : List (List Decl)}
    {g : List Decl} {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {f : Function} (hfw : FuncWellTyped C [] f)
    {e : Expression.Expr} {τ : LMonoTy} (hwt : ExprWellTyped C (funcScopes [] f) e τ)
    (he : ExprInScope elim allBody maxPolyArity P f.typeArgs e) :
    Eventually fun N => e ∈ SPMF.support
      (genLExpr (G := SPMF) (funcFctx [] f.inputs f.typeArgs) (opsOver f.typeArgs s.octx)
        (s.bodyPctx allBody) f.typeArgs [] N τ (maxPolyArity := maxPolyArity)) :=
  eventually_genLExpr_of_scope (hs.genCtxAgrees_func hfw) hwt.1 hwt.2.2 he.1
    (exprAllSub_offered_of_body hs.polyFuncsNamed.1 (fun _ hd => hd.elim id False.elim)
      he.2.2.1)
    (exprAllSub_elimAllowed he.2.2.2.2)
    (he.2.1.of_subset hs.bodyPctx_subset)

/-- A function formal that is a simple type, or a datatype of the program applied to simple types,
    and is well kinded in a context with the known types of the step, is one that names a datatype
    of the state's pool. A datatype name known before the step is declared by an earlier step, as
    the declared type names of the program are distinct. -/
theorem StepSetup.formalTy_dtCons {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {Cx : LContext CoreLParams} (hCx : Cx.knownTypes = C.knownTypes)
    {tvars : List TyIdentifier} {ty : LMonoTy} (hwk : Cx.WellKindedTy ty)
    (hty : FormalTy (P.decls.flatMap declDatatypeArities) tvars ty) :
    FormalTy s.dtCons tvars ty := by
  rcases hty with hsimple | ⟨n, args, rfl, hmem, hargs⟩
  · exact Or.inl hsimple
  · refine Or.inr ⟨n, args, rfl, ?_, hargs⟩
    have hknown : C.knownTypes[n]? = some args.length := by
      have hcons : (n, args.length) ∈ getTypeConsArities (LMonoTy.tcons n args) := by
        simp only [getTypeConsArities, List.mem_cons, true_or]
      have hk := hwk n args.length hcons
      rw [← hCx]
      exact hk
    obtain ⟨dp, hdp, hdparity⟩ := List.mem_flatMap.mp hmem
    obtain ⟨rest, C'', hpos, hrest⟩ := hs.afterTyped
    have hdpmem : dp ∈ done.flatten ++ g ++ rest := by rw [← hpos]; exact hdp
    cases dp with
    | type td md =>
      cases td with
      | data block =>
        obtain ⟨dt, hdt, hdteq⟩ := List.mem_map.mp hdparity
        simp only [Prod.mk.injEq] at hdteq
        obtain ⟨hdtname, hdtlen⟩ := hdteq
        have hnamemem : (⟨dt.name, ()⟩ : Expression.Ident) ∈
            (Decl.type (.data block) md).names := by
          simp only [Decl.names, TypeDecl.names, List.mem_map]
          exact ⟨dt, hdt, rfl⟩
        rcases List.mem_append.mp hdpmem with hbefore | hrest'
        · rcases List.mem_append.mp hbefore with hdone | hgroup
          · refine (hs.agrees.dtCons _).mpr ⟨block, md, hdone, dt, hdt, ?_⟩
            rw [hdtname, hdtlen]
          · have hfresh := Core.TypeSpec.declsWellTyped_typeNames_fresh hs.typed _ hgroup rfl _
              hnamemem
            simp only at hfresh
            rw [hdtname, hknown] at hfresh
            exact absurd hfresh (by simp only [reduceCtorEq, not_false_eq_true])
        · have hfresh := Core.TypeSpec.declsWellTyped_typeNames_fresh hrest _ hrest' rfl _
            hnamemem
          simp only at hfresh
          have hgrow := Core.TypeSpec.declsWellTyped_knownTypes_mono hs.typed hknown
          rw [hdtname, hgrow] at hfresh
          exact absurd hfresh (by simp only [reduceCtorEq, not_false_eq_true])
      | con tc => simp only [declDatatypeArities, List.not_mem_nil] at hdparity
      | syn ts => simp only [declDatatypeArities, List.not_mem_nil] at hdparity
    | _ => simp only [declDatatypeArities, List.not_mem_nil] at hdparity

/-- A formal type that is simple, or a datatype of `dts` applied to simple types, is reached by
    `genInputTy dts` at every large enough depth. -/
theorem eventually_genInputTy_of_formalTy {dts : List (String × Nat)} {tvars : List TyIdentifier}
    {ty : LMonoTy} (h : FormalTy dts tvars ty) :
    Eventually fun N => ty ∈ SPMF.support (genInputTy (G := SPMF) dts tvars N) := by
  rcases h with hsimple | ⟨n, args, rfl, hmem, hargs⟩
  · exact (genLMonoTy_eventually hsimple).mono fun _ hreach =>
      StrataGenerators.Function.genInputTy_complete (Or.inl hreach)
  · have hall : Eventually fun N => ∀ a ∈ args,
        a ∈ SPMF.support (genLMonoTy (G := SPMF) tvars N) :=
      Eventually.forall_mem args fun a ha => genLMonoTy_eventually (hargs a ha)
    exact hall.mono fun _ hreach =>
      StrataGenerators.Function.genInputTy_complete
        (Or.inr ⟨(n, args.length), hmem, args, rfl, rfl, hreach⟩)

/-- An attribute whose parameter index, if any, is at most the depth, at every large enough
    depth. -/
theorem eventually_attrParamIdx (a : Strata.DL.Util.FuncAttr) :
    Eventually fun N => ∀ i ∈ attrParamIdx a, i ≤ N := by
  cases hidx : attrParamIdx a with
  | none =>
    exact .of_forall fun _ i hi => by
      simp only [Option.mem_def, reduceCtorEq] at hi
  | some k =>
    exact (le_eventually k).mono fun _ hk i hi => by
      simp only [Option.mem_def, Option.some.injEq] at hi
      omega

/-- The body, the preconditions, the axioms and the attributes of a well-typed function are
    reached by the generator at every large enough depth, over the formals of the function, when
    each well-typed expression of the function that satisfies the scope condition `Sc` is. -/
theorem eventually_function_clauses {Cx : LContext CoreLParams} {f : Function}
    {octx : OpCtx} {pctx : PolyOpCtx} {k : Nat} {Sc : Expression.Expr → Prop}
    (hfw : FuncWellTyped Cx [] f)
    (hgen : ∀ {e : Expression.Expr} {τ : LMonoTy}, ExprWellTyped Cx (funcScopes [] f) e τ → Sc e →
      Eventually fun N => e ∈ SPMF.support (genLExpr (G := SPMF)
        (funcFctx [] f.inputs f.typeArgs) octx pctx f.typeArgs [] N τ k))
    (hsc : ∀ e ∈ f.toLFunc.exprs, Sc e) :
    (Eventually fun N => ∀ b, f.body = some b → b ∈ SPMF.support (genLExpr (G := SPMF)
        (funcFctx [] f.inputs f.typeArgs) octx pctx f.typeArgs [] N f.output k)) ∧
      (Eventually fun N => ∀ p ∈ f.preconditions, p.expr ∈ SPMF.support (genLExpr (G := SPMF)
        (funcFctx [] f.inputs f.typeArgs) octx pctx f.typeArgs [] N .bool k)) ∧
      (Eventually fun N => ∀ a ∈ f.axioms, a ∈ SPMF.support (genLExpr (G := SPMF)
        (funcFctx [] f.inputs f.typeArgs) octx pctx f.typeArgs [] N .bool k)) ∧
      (Eventually fun N => ∀ a ∈ f.attr.toList, ∀ i ∈ attrParamIdx a, i ≤ N) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hb : f.body with
    | none => exact .of_forall fun _ b h => by simp only [reduceCtorEq] at h
    | some b0 =>
      exact (hgen (hfw.bodyTyped b0 hb) (hsc _ (body_mem_exprs hb))).mono
        fun _ h b h' => by
          obtain rfl := Option.some.inj h'
          exact h
  · exact Eventually.forall_mem _ fun p hp =>
      hgen (hfw.preconditionsTyped p hp) (hsc _ (precondition_mem_exprs hp))
  · exact Eventually.forall_mem _ fun a ha =>
      hgen (hfw.axiomsTyped a ha) (hsc _ (axiom_mem_exprs ha))
  · exact Eventually.forall_mem _ fun a _ => eventually_attrParamIdx a

/-- A function declaration, typed and in the scope of the generator, is one step of the generator,
    and the state it reaches agrees with the context after it. The step needs the signature, the
    attributes and the clauses of the function to be reachable from the state's operator
    contexts. -/
theorem traceStep_function {P : Program} {done : List (List Decl)} {C C' : LContext CoreLParams}
    {s : GenState} {f : Function} {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.func f md] C C' s) :
    StepFrom (famOf elim) allBody maxPolyArity done [.func f md] C' s := by
  have hmem : Decl.func f md ∈ P.decls :=
    hs.mem_program (List.mem_append_right _ (List.mem_singleton_self _))
  have hmd : md = .empty := hs.scope.program.declMetadataEmpty _ hmem
  subst hmd
  obtain ⟨hnonrec, hfresh, hfw, hext⟩ := declsWellTyped_func_inv hs.typed
  have hag := hs.agrees
  have hscope := hs.scope
  have hnamesA := hscope.program.namesInAlphabet
  have hfd : f ∈ declFuncs (Decl.func f .empty) := by
    simp only [declFuncs, List.mem_singleton]
  -- The name of the function is drawn fresh.
  have hnameMem : f.name ∈ (Decl.func f .empty).names := by
    simp only [Decl.names, Decl.name, List.mem_singleton]
  obtain ⟨hnameAlpha, hnm⟩ := hs.fresh_name hmem hnameMem
  have hmeasure : f.measure = none := hfw.measureOnlyRecursive hnonrec
  -- Facts about the names and the signature.
  obtain ⟨hTyArgAlpha, hInAlpha, hLemmaAlpha, hAttrAlpha⟩ := hnamesA.2.2.1 _ hmem f hfd
  have hpreMd := hscope.functions.preconditionMetadata _ hmem f hfd
  -- At every large enough bound the function is in the support of `genFunction`.
  have hlen := le_eventually (f.typeArgs.length + (f.inputs.keys.map (·.name)).length +
    f.attr.size + f.lemmas.length + f.preconditions.length + f.axioms.length + 1)
  have htys : Eventually fun N => ∀ ty ∈ f.inputs.values,
      ty ∈ SPMF.support (genInputTy (G := SPMF) s.dtCons f.typeArgs N) :=
    Eventually.forall_mem _ fun ty hty =>
      eventually_genInputTy_of_formalTy (hs.formalTy_dtCons rfl
        (hfw.signatureWellKinded ty (List.mem_cons_of_mem _ hty))
        (hscope.functions.formalsSimpleOrDatatype _ hmem f hfd ty hty))
  have hout : Eventually fun N => f.output ∈ SPMF.support
      (genLMonoTy (G := SPMF) f.typeArgs N) :=
    genLMonoTy_eventually (hscope.functions.outputSimple _ hmem f hfd)
  obtain ⟨hbody, hpre, haxm, hattr⟩ := eventually_function_clauses hfw
    (fun hwt he => eventually_genLExpr_of_funcInScope hs hfw hwt he)
    (fun e he => exprInScope_of_func hscope hs.elimOk hs.arity hmem he)
  have hfunc : Eventually fun N => f ∈ SPMF.support (genFunction
      (G := SPMF) [] s.octx N (s.bodyPctx allBody) (fun _ => false) s.dtCons
      (maxPolyArity := maxPolyArity)) := by
    refine (hlen.and (htys.and (hout.and (hbody.and (hpre.and (haxm.and hattr)))))).mono ?_
    intro N ⟨hN, hTy, hOut, hBody, hPre, hAx, hAttr⟩
    have hpreLen : f.preconditions.length ≤ maxFuncClauses N := by
      unfold maxFuncClauses
      omega
    have haxLen : f.axioms.length ≤ maxFuncClauses N := by
      unfold maxFuncClauses
      omega
    refine StrataGenerators.Function.genFunction_complete [] s.octx N (s.bodyPctx allBody) _
      s.dtCons C [] f hfw hnameAlpha.1 (by omega) (fun n hn => (hTyArgAlpha n hn).1) (by omega)
      ?_ hTy hOut hBody hpreLen hPre hpreMd haxLen hAx ?_ (by omega) hAttr ?_ (by omega) ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (hInAlpha x hx).1
    · intro m hm
      rw [hmeasure] at hm
      exact absurd hm (by simp only [reduceCtorEq, not_false_eq_true])
    · exact fun a ha b hab => (hAttrAlpha a ha b hab).1
    · exact fun n hn => (hLemmaAlpha n hn).1
    · exact fun _ _ => rfl
  have hnodupF : ([f].map fun f => f.name.name).Nodup := by
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_self]
  have hfreshF : ∀ g ∈ [f], g.name.name ∉ s.C.functions := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact fun hmemS => hfresh ((hag.ctx.mem_functions _).mp hmemS)
  obtain ⟨s', hreg⟩ := registerFuncs_isSome (s := s) (fs := [f]) hnodupF hfreshF
  refine ⟨{ s' with reserved := f.name.name :: s.reserved }, ?_, ?_⟩
  · exact extendFunction_eventually hfunc rfl hnonrec hmeasure hnm hnameAlpha.2 hreg
  · exact stateAgrees_funcsStep (d := .func f .empty) (Or.inl ⟨f, .empty, rfl⟩) rfl hag hext
      hreg

/-! ### The recursive function block step -/

/-- Names that are distinct, that the generator's alphabet admits and that the reserved list lacks
    are reached in order by the name generator. -/
theorem declNamesReach_of_alphabet : ∀ {reserved names : List String},
    names.Nodup → (∀ n ∈ names, NameInAlphabet n) → (∀ n ∈ names, n ∉ reserved) →
    DeclNamesReach reserved names
  | _, [], _, _, _ => trivial
  | reserved, nm :: rest, hnodup, halpha, hres => by
    have hnd := List.nodup_cons.mp hnodup
    refine ⟨genFreshName_complete reserved nm
      (halpha nm List.mem_cons_self).1 (hres nm List.mem_cons_self),
      (halpha nm List.mem_cons_self).2, ?_⟩
    refine declNamesReach_of_alphabet hnd.2
      (fun n hn => halpha n (List.mem_cons_of_mem _ hn)) ?_
    intro n hn hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hnd.1 hn
    · exact hres n (List.mem_cons_of_mem _ hn) hmem'

/-- The names that the declarations of a step introduce are distinct, since the declared names of
    the program are. -/
theorem StepSetup.stepNames_nodup {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    (g.flatMap Decl.names).Nodup := by
  obtain ⟨rest, hpos⟩ := hs.position
  have hall := hs.programNames.1
  simp only [Program.getNames, Program.getNames.go, hpos, List.flatMap_append] at hall
  exact (List.nodup_append.mp (List.nodup_append.mp hall).1).2.1

/-- The names of the members of a block of recursive functions are distinct. -/
theorem StepSetup.recBlock_namesNodup {P : Program} {done : List (List Decl)}
    {C C' : LContext CoreLParams} {s : GenState} {fs : List Function}
    {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.recFuncBlock fs md] C C' s) :
    (fs.map fun f => f.name.name).Nodup := by
  have hblock := hs.stepNames_nodup
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Decl.names] at hblock
  have hmap := List.Nodup.map (f := fun i : Expression.Ident => i.name)
    (fun a b hab => by
      cases a
      cases b
      simp only at hab
      simp only [hab]) hblock
  simpa only [List.map_map, Function.comp_def] using hmap

/-- The names of the members of a block of recursive functions are drawn by the name generator in
    order: each is a legal identifier, with no reserved prefix, that the state has not reserved and
    that no earlier member uses. -/
theorem StepSetup.recBlock_namesReach {P : Program} {done : List (List Decl)}
    {C C' : LContext CoreLParams} {s : GenState} {fs : List Function}
    {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.recFuncBlock fs md] C C' s) :
    DeclNamesReach s.reserved (fs.map fun f => f.name.name) := by
  have hnodup := hs.recBlock_namesNodup
  have hmem : Decl.recFuncBlock fs md ∈ [Decl.recFuncBlock fs md] := List.mem_singleton_self _
  have hprog : Decl.recFuncBlock fs md ∈ P.decls := hs.mem_program (List.mem_append_right _ hmem)
  refine declNamesReach_of_alphabet hnodup ?_ ?_
  · intro n hn
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hn
    exact hs.scope.program.namesInAlphabet.1 _ hprog f.name
      (List.mem_map.mpr ⟨f, hf, rfl⟩)
  · intro n hn
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hn
    exact hs.names_notReserved hmem nofun f.name (List.mem_map.mpr ⟨f, hf, rfl⟩)

/-- The functions with type parameters of the context that holds the signatures of a block of
    recursive functions are named by `polyFuncNames P` or are derived functions of datatypes. -/
theorem StepSetup.polyFuncsNamed_stub {P : Program} {done : List (List Decl)}
    {C C' : LContext CoreLParams} {s : GenState} {fs : List Function}
    {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.recFuncBlock fs md] C C' s)
    {Cstub : LContext CoreLParams}
    (hstubExt : FactoryExtendedBy (fun f g => g = f) C Cstub (recStubs fs)) :
    PolyFuncsNamed P Cstub := by
  refine polyFuncsNamed_extended hs.polyFuncsNamed.1 hstubExt (fun nf hnf hne => ?_)
  obtain ⟨fn, hfn, hfneq⟩ := List.mem_map.mp hnf
  subst hfneq
  have hdP : Decl.recFuncBlock fs md ∈ P.decls :=
    hs.mem_program (List.mem_append_right _ (List.mem_singleton_self _))
  unfold polyFuncNames
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨.recFuncBlock fs md, hdP, List.mem_map.mpr ⟨fn, ?_, rfl⟩⟩
  exact List.mem_filter.mpr ⟨hfn, decide_eq_true hne⟩

/-- The expressions of a member of a block of recursive functions read the member's formals, the
    monomorphic operators of the state that registers the signatures of the block, over the
    member's type parameters, and the polymorphic operators of those signatures and those that a
    body of the state draws from (`bodyPctx`). -/
theorem StepSetup.genCtxAgrees_recFunc {P : Program} {done : List (List Decl)}
    {C C' : LContext CoreLParams} {s : GenState} {fs : List Function}
    {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.recFuncBlock fs md] C C' s)
    {Cstub : LContext CoreLParams}
    (hstubExt : FactoryExtendedBy (fun f g => g = f) C Cstub (recStubs fs))
    {sStub : GenState} (hstub : s.registerFuncs (fs.map funcStub) = some sStub)
    {f : Function} (hf : f ∈ fs) :
    GenCtxAgrees Cstub (funcScopes [] f) (funcFctx [] f.inputs f.typeArgs)
      (opsOver f.typeArgs sStub.octx)
      ((fs.map funcStub).filterMap funcPolyOpEntry ++ s.bodyPctx allBody)
      (fun o => (allBody = true ∨ o ∈ derivedFuncNames P) ∨ recBlockPoly (.recFuncBlock fs md) o)
      (fun o => elim = true ∨ o ∉ elimFuncNames P.decls) := by
  obtain ⟨hfun, hcon⟩ := hs.funcsOk
  obtain ⟨Cstub0, -, hfresh0, -, hextS0, -, hfw0, -⟩ := declsWellTyped_recFuncBlock_inv hs.typed
  obtain ⟨-, -, -, -, -, -, -, hspecO, -⟩ := registerFuncs_spec hstub
  have harrow0 : Cstub0.knownTypes["arrow"]? = some 2 := by
    rw [hextS0.knownTypes_eq]
    exact hs.agrees.vocab.2.2
  have hlookup : ∀ (nm : String) (f' : LFunc CoreLParams), Cstub.functions[nm]? = some f' →
      C.functions[nm]? = some f' ∨ ∃ g ∈ fs, f'.typeArgs = g.typeArgs ∧ f'.inputs = g.inputs ∧
        f'.output = g.output ∧ f'.name.name = g.name.name := by
    intro nm f' hf'
    rcases hstubExt.lookup_cases hf' with hold | hnew
    · exact Or.inl hold
    · simp only [recStubs] at hnew
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hnew
      exact Or.inr ⟨g, hg, rfl, rfl, rfl, rfl⟩
  exact
    { fvars := funcFctx_of_scopes (hfw0 f hf).inputsNodup
      monoOps := fun nm f' body S hf' hty => by
        rcases hlookup nm f' hf' with hold | ⟨g, hg, hta, hin, hout, hname⟩
        · have hmem := hs.monoOps_over f.typeArgs S hold hty
          rw [mem_opsOver_iff] at hmem ⊢
          exact ⟨(hspecO _).mpr (Or.inl hmem.1), hmem.2⟩
        · obtain ⟨hsig, hclosed⟩ :=
            sigSane_of_funcWellTyped (hfw0 g hg) harrow0 hta hin hout
          rw [hsig] at hty
          simp only [Except.ok.injEq, LTy.forAll.injEq] at hty
          obtain ⟨hxs, hbody⟩ := hty
          have hfree : body.freeVars = [] := by
            rw [← hbody]
            refine List.eq_nil_iff_forall_not_mem.mpr fun v hv => ?_
            have hv' := hclosed v hv
            rw [hxs] at hv'
            exact absurd hv' List.not_mem_nil
          have hnm : g.name.name = nm :=
            hname.symm.trans (Lambda.Factory.getElem?_eq_some_iff_mem_toArray.mp hf').2
          rw [LMonoTy.subst_ground S body hfree]
          refine mem_opsOver_of_closed ?_ hfree
          rw [hspecO]
          refine Or.inr ⟨funcStub g, List.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩
          have hxs' : g.typeArgs = [] := by rw [← hta]; exact hxs
          simp only [funcOpEntry, funcStub, funcCurriedTy, hxs', hnm, List.isEmpty_nil, if_true,
            ← hbody]
          rw [hin, hout]
      polyOps := fun nm f' xs body hf' hty hxs hoff hal => by
        rcases hlookup nm f' hf' with hold | ⟨g, hg, hta, hin, hout, hname⟩
        · rcases hoff with hder | ⟨_, _, hblock, g, hg, -, hgname⟩
          · exact List.mem_append_right _ (hs.bodyPctx_of_lookup hold hty hxs hder hal)
          · cases hblock
            exact absurd (hgname ▸ Lambda.FactoryG.getElem?_some_implies_mem hold) (hfresh0 g hg)
        · obtain ⟨hsig, -⟩ := sigSane_of_funcWellTyped (hfw0 g hg) harrow0 hta hin hout
          rw [hsig] at hty
          simp only [Except.ok.injEq, LTy.forAll.injEq] at hty
          obtain ⟨hxsEq, hbody⟩ := hty
          have hnm : g.name.name = nm :=
            hname.symm.trans (Lambda.Factory.getElem?_eq_some_iff_mem_toArray.mp hf').2
          refine List.mem_append_left _ (List.mem_filterMap.mpr
            ⟨funcStub g, List.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩)
          have hne : g.typeArgs ≠ [] := by rw [← hta, hxsEq]; exact hxs
          have hnonempty : g.typeArgs.isEmpty = false :=
            List.isEmpty_eq_false_iff.mpr hne
          simp only [funcPolyOpEntry, funcStub, funcCurriedTy, hnonempty, hnm, Bool.false_eq_true,
            if_false, ← hbody, ← hxsEq, hta, hin, hout]
      polyClosed := fun nm xs body hp => by
        rcases List.mem_append.mp hp with hstubp | hder
        · obtain ⟨g', hg', hgp⟩ := List.mem_filterMap.mp hstubp
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
          simp only [funcPolyOpEntry, funcStub, funcCurriedTy] at hgp
          by_cases hemp : g.typeArgs.isEmpty = true
          · simp only [hemp, ↓reduceIte, reduceCtorEq] at hgp
          · simp only [hemp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
              LTy.forAll.injEq] at hgp
            obtain ⟨-, rfl, rfl⟩ := hgp
            intro v hv
            refine (hfw0 g hg).noUndeclaredVars v ?_
            rw [ListMap.values_eq_map_snd]
            exact hv
        · exact hs.bodyPctx_closed nm xs body hder
      opsNonempty := by
        obtain ⟨p, hp, hc⟩ := hs.closedOp
        exact List.ne_nil_of_mem
          (mem_opsOver_of_closed ((hspecO p).mpr (Or.inl hp)) hc) }

/-- A well-typed expression of a member of a recursive block in the generator's scope is reached
    by `genLExpr` at every large enough depth over the member's formals, the block's stub
    operators and schemes and `s.bodyPctx allBody`, at the arity cap `maxPolyArity`. -/
theorem eventually_genLExpr_of_recFuncInScope {P : Program} {done : List (List Decl)}
    {C C' : LContext CoreLParams} {s : GenState} {fs : List Function}
    {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.recFuncBlock fs md] C C' s)
    {Cstub : LContext CoreLParams}
    (hstubExt : FactoryExtendedBy (fun f g => g = f) C Cstub (recStubs fs))
    {sStub : GenState} (hstub : s.registerFuncs (fs.map funcStub) = some sStub)
    {f : Function} (hf : f ∈ fs) (hfw : FuncWellTyped Cstub [] f)
    {e : Expression.Expr} {τ : LMonoTy} (hwt : ExprWellTyped Cstub (funcScopes [] f) e τ)
    (he : ExprInScopeWith elim allBody maxPolyArity P (recBlockPoly (.recFuncBlock fs md))
      f.typeArgs e) :
    Eventually fun N => e ∈ SPMF.support
      (genLExpr (G := SPMF) (funcFctx [] f.inputs f.typeArgs) (opsOver f.typeArgs sStub.octx)
        ((fs.map funcStub).filterMap funcPolyOpEntry ++ s.bodyPctx allBody) f.typeArgs [] N τ
        (maxPolyArity := maxPolyArity)) := by
  have hsub : ∀ p ∈ (fs.map funcStub).filterMap funcPolyOpEntry ++ s.bodyPctx allBody,
      p ∈ polyOpSchemes P := by
    intro p hm
    rcases List.mem_append.mp hm with hstubm | hder
    · obtain ⟨f', hf', hfe⟩ := List.mem_filterMap.mp hstubm
      obtain ⟨f'', hf'', rfl⟩ := List.mem_map.mp hf'
      have hdP : Decl.recFuncBlock fs md ∈ P.decls :=
        hs.mem_program (List.mem_append_right _ (List.mem_singleton_self _))
      unfold polyOpSchemes
      refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨f'', ?_, hfe⟩)
      exact List.mem_flatMap.mpr ⟨_, hdP, hf''⟩
    · exact hs.bodyPctx_subset _ hder
  exact eventually_genLExpr_of_scope (hs.genCtxAgrees_recFunc hstubExt hstub hf) hwt.1 hwt.2.2
    he.1 (exprAllSub_offered_of_body (hs.polyFuncsNamed_stub hstubExt) (fun _ ho => ho)
      he.2.2.1)
    (exprAllSub_elimAllowed he.2.2.2.2) (he.2.1.of_subset hsub)

/-- The datatypes that a context stores after a typed list of declarations from the initial
    context are the datatypes of the data declarations of the list. -/
theorem StepSetup.stored_datatypes {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    ∀ d ∈ C.datatypes.allDatatypes, ∃ block md,
      Decl.type (.data block) md ∈ done.flatten ∧ d ∈ block := by
  intro d hd
  rcases allDatatypes_of_declsWellTyped hs.preTyped d hd with h | h
  · exact absurd h (by simp [programContext, DatatypeGen.coreContext, TypeFactory.allDatatypes])
  · exact h

/-- The measure of a function is one of its expressions. -/
theorem measure_mem_exprs {f : Function} {m : Expression.Expr} (h : f.measure = some m) :
    m ∈ f.toLFunc.exprs := by
  simp only [LFuncG.exprs, LFuncDefined.toLFunc, Strata.DL.Util.Func.exprs, h, List.mem_append,
    Option.toList_some, List.mem_singleton, or_true]

/-- The measure of a member of a block of recursive functions has the generator's form: an `int`
    expression in the generator's scope, or a formal whose type is a datatype of the state's pool,
    named by a variable that carries the generator's location and the formal's type. -/
theorem eventually_measure_of_recFuncInScope {P : Program} {done : List (List Decl)}
    {C C' : LContext CoreLParams} {s : GenState} {fs : List Function}
    {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.recFuncBlock fs md] C C' s)
    {Cstub : LContext CoreLParams}
    (hstubExt : FactoryExtendedBy (fun f g => g = f) C Cstub (recStubs fs))
    {sStub : GenState} (hstub : s.registerFuncs (fs.map funcStub) = some sStub)
    {f : Function} (hf : f ∈ fs) (hfw : FuncWellTyped Cstub [] f) :
    Eventually fun N => ∀ m, f.measure = some m → m ∈ SPMF.support
      (genLExpr (G := SPMF) (funcFctx [] f.inputs f.typeArgs) (opsOver f.typeArgs sStub.octx)
        ((fs.map funcStub).filterMap funcPolyOpEntry ++ s.bodyPctx allBody) f.typeArgs [] N .int
        (maxPolyArity := maxPolyArity)) ∨
      ∃ p ∈ datatypeFormals s.dtCons f.inputs, m = .read genLoc p.1 (some p.2) := by
  have hmem : Decl.recFuncBlock fs md ∈ P.decls :=
    hs.mem_program (List.mem_append_right _ (List.mem_singleton_self _))
  cases hmeas : f.measure with
  | none => exact Eventually.of_forall fun N m h => absurd h (by simp)
  | some m0 =>
    have hinscope :
        ExprInScopeWith elim allBody maxPolyArity P (recBlockPoly (.recFuncBlock fs md))
          f.typeArgs m0 :=
      exprInScope_of_declFunc hs.scope hs.elimOk hs.arity hmem hf (measure_mem_exprs hmeas)
    have hmt := hfw.measureTyped m0 hmeas
    by_cases hfv : ∃ l x a, m0 = .read l x a
    · obtain ⟨l, x, a, rfl⟩ := hfv
      simp only at hmt
      obtain ⟨ty, hfind, hcase⟩ := hmt
      rcases hcase with hint | ⟨n, args, hty, hdt, hwt⟩
      · exact (eventually_genLExpr_of_recFuncInScope hs hstubExt hstub hf hfw hint
          hinscope).mono fun N h m hm =>
            Or.inl (by rw [← Option.some.inj hm]; exact h)
      · refine Eventually.of_forall fun N m hm => Or.inr ?_
        have hm0 : (LExpr.read l x a : Expression.Expr) = m := Option.some.inj hm
        subst hm0
        obtain ⟨-, k, hats⟩ := hinscope.1
        cases hats
        rename_i τ
        have hdecl := hwt.2.2.fvarsDeclared x τ (by simp)
        have hxmem := mem_toList_of_find?_some hfind
        rw [StrataGenerators.Function.funcScopes_find?_formal [] f hfw.inputsNodup hxmem] at hdecl
        simp only [Option.some.injEq, LTy.forAll.injEq, true_and] at hdecl
        subst hdecl
        refine ⟨(x, ty), List.mem_filter.mpr ⟨hxmem, ?_⟩, rfl⟩
        subst hty
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hdt
        have hdmem := List.mem_of_find?_eq_some hd
        have hdname := List.find?_some hd
        rw [hstubExt.datatypes_eq] at hdmem
        obtain ⟨block, md', hblock, hdb⟩ := hs.stored_datatypes d hdmem
        have hkc := (hs.agrees.dtCons (d.name, d.typeArgs.length)).mpr
          ⟨block, md', hblock, d, hdb, rfl⟩
        simp only [isDatatypeIn, List.any_eq_true, beq_iff_eq]
        exact ⟨_, hkc, by simpa only [beq_iff_eq] using hdname⟩
    · have hint : ExprWellTyped Cstub (funcScopes [] f) m0 .int := by
        cases m0 with
        | read l x a => exact absurd ⟨l, x, a, rfl⟩ hfv
        | _ => exact hmt
      exact (eventually_genLExpr_of_recFuncInScope hs hstubExt hstub hf hfw hint
        hinscope).mono fun N h m hm =>
          Or.inl (by rw [← Option.some.inj hm]; exact h)

/-- A block of recursive functions, typed and in the scope of the generator, is one step of the
    generator, and the state it reaches agrees with the context after it: the signatures and the
    parts of the members are reachable against the stubs' context. -/
theorem traceStep_recFuncBlock {P : Program} {done : List (List Decl)}
    {C C' : LContext CoreLParams} {s : GenState} {fs : List Function} {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.recFuncBlock fs md] C C' s) :
    StepFrom (famOf elim) allBody maxPolyArity done [.recFuncBlock fs md] C' s := by
  have hmem : Decl.recFuncBlock fs md ∈ P.decls :=
    hs.mem_program (List.mem_append_right _ (List.mem_singleton_self _))
  have hmd : md = .empty := hs.scope.program.declMetadataEmpty _ hmem
  subst hmd
  obtain ⟨Cstub, hne, hfresh, hnoInline, hstubExt, hext, hfw, hrec⟩ :=
    declsWellTyped_recFuncBlock_inv hs.typed
  have hag := hs.agrees
  have hscope := hs.scope
  have hnamesA := hscope.program.namesInAlphabet
  have hfd : ∀ f ∈ fs, f ∈ declFuncs (Decl.recFuncBlock fs .empty) := fun f hf => by
    simpa only [declFuncs] using hf
  have hnodup := hs.recBlock_namesNodup
  have hnames := hs.recBlock_namesReach
  -- The stubs and the members are registered.
  have hfreshS : ∀ f ∈ fs, f.name.name ∉ s.C.functions :=
    fun f hf hmemS => hfresh f hf ((hag.ctx.mem_functions _).mp hmemS)
  have hnodupStub : ((fs.map funcStub).map fun f => f.name.name).Nodup := by
    rw [List.map_map]
    exact hnodup
  have hfreshStub : ∀ g ∈ fs.map funcStub, g.name.name ∉ s.C.functions := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact hfreshS f hf
  obtain ⟨sStub, hstub⟩ := registerFuncs_isSome (s := s) (fs := fs.map funcStub) hnodupStub
    hfreshStub
  obtain ⟨s₁, hreg⟩ := registerFuncs_isSome (s := s) (fs := fs) hnodup hfreshS
  -- The signatures of the members.
  have hsigs : ∀ f ∈ fs, Eventually fun N => funcStub f ∈ SPMF.support
      (genFuncSig (G := SPMF) f.name.name N (fun _ => false) s.dtCons) := by
    intro f hf
    obtain ⟨hTyArgAlpha, hInAlpha, -, -⟩ := hnamesA.2.2.1 _ hmem f (hfd f hf)
    have hlen := le_eventually (f.typeArgs.length + (f.inputs.keys.map (·.name)).length)
    have htys : Eventually fun N => ∀ ty ∈ f.inputs.values,
        ty ∈ SPMF.support (genInputTy (G := SPMF) s.dtCons f.typeArgs N) :=
      Eventually.forall_mem _ fun ty hty =>
        eventually_genInputTy_of_formalTy (hs.formalTy_dtCons hstubExt.knownTypes_eq
          ((hfw f hf).signatureWellKinded ty (List.mem_cons_of_mem _ hty))
          (hscope.functions.formalsSimpleOrDatatype _ hmem f (hfd f hf) ty hty))
    have hout : Eventually fun N => f.output ∈ SPMF.support
        (genLMonoTy (G := SPMF) f.typeArgs N) :=
      genLMonoTy_eventually (hscope.functions.outputSimple _ hmem f (hfd f hf))
    refine (hlen.and (htys.and hout)).mono ?_
    intro N ⟨hN, hTy, hOut⟩
    refine StrataGenerators.Function.genFuncSig_complete N _ s.dtCons f
      (hfw f hf).typeArgsNodup (hfw f hf).inputsNodup (hfw f hf).typeArgsInSignature (by omega)
      (fun n hn => (hTyArgAlpha n hn).1) (by omega) ?_ hTy hOut ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (hInAlpha x hx).1
    · exact fun _ _ => rfl
  -- The parts of the members.
  have hparts : ∀ f ∈ fs, Eventually fun N => f ∈ SPMF.support
      (genFuncParts (G := SPMF) (pure true) [] sStub.octx N
        ((fs.map funcStub).filterMap funcPolyOpEntry ++ s.bodyPctx allBody) s.dtCons
        (funcStub f) (maxPolyArity := maxPolyArity)) := by
    intro f hf
    obtain ⟨-, -, hLemmaAlpha, hAttrAlpha⟩ := hnamesA.2.2.1 _ hmem f (hfd f hf)
    have hpreMd := hscope.functions.preconditionMetadata _ hmem f (hfd f hf)
    have hlen := le_eventually (f.attr.size + f.lemmas.length + f.preconditions.length +
      f.axioms.length + 1)
    obtain ⟨hbody, hpre, haxm, hattr⟩ := eventually_function_clauses (hfw f hf)
      (fun hwt he => eventually_genLExpr_of_recFuncInScope hs hstubExt hstub hf (hfw f hf) hwt he)
      (fun e he => exprInScope_of_declFunc hscope hs.elimOk hs.arity hmem (hfd f hf) he)
    have hmeas := eventually_measure_of_recFuncInScope hs hstubExt hstub hf (hfw f hf)
    refine (hlen.and (hbody.and (hpre.and (haxm.and (hmeas.and hattr))))).mono ?_
    intro N ⟨hN, hBody, hPre, hAx, hMeas, hAttr⟩
    have hpreLen : f.preconditions.length ≤ maxFuncClauses N := by
      unfold maxFuncClauses
      omega
    have haxLen : f.axioms.length ≤ maxFuncClauses N := by
      unfold maxFuncClauses
      omega
    refine StrataGenerators.Function.genFuncParts_complete (pure true) [] sStub.octx N _ s.dtCons
      Cstub [] f (hfw f hf) ?_ hBody hpreLen hPre hpreMd haxLen hAx hMeas (by omega) hAttr
      ?_ (by omega) (fun n hn => (hLemmaAlpha n hn).1)
    · rw [hrec f hf]
      exact mem_support_pure_iff.mpr rfl
    · exact fun a ha b hab => (hAttrAlpha a ha b hab).1
  have hlen : 1 ≤ (fs.map fun f => f.name.name).length := by
    simp only [List.length_map]
    exact List.length_pos_iff.mpr hne
  refine ⟨{ s₁ with reserved := (fs.map fun f => f.name.name) ++ s.reserved }, ?_, ?_⟩
  · exact extendRecFuncBlock_eventually hlen hnames rfl hsigs hstub hparts hnoInline hreg
  · have hres : (Decl.recFuncBlock fs Imperative.MetaData.empty).names.map (·.name) =
        fs.map fun f => f.name.name := by
      simp only [Decl.names, List.map_map]
      rfl
    refine stateAgrees_funcsStep (d := .recFuncBlock fs .empty) (Or.inr ⟨fs, .empty, rfl⟩)
      hres hag hext hreg

/-- A name that a declaration introduces, added to the reserved names of the state, keeps every
    reserved name initially reserved or declared. -/
theorem reserved_extend {R init : List String} {ds : List Decl} {d : Decl} {nm : String}
    (h : ∀ n ∈ R, n ∈ init ∨ n ∈ (ds.flatMap Decl.names).map (·.name))
    (hnm : nm ∈ d.names.map (·.name)) :
    ∀ n ∈ nm :: R, n ∈ init ∨ n ∈ ((ds ++ [d]).flatMap Decl.names).map (·.name) := by
  intro n hn
  rcases List.mem_cons.mp hn with rfl | hn
  · right
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hnm
    exact List.mem_map.mpr ⟨x, List.mem_flatMap.mpr ⟨d, List.mem_append_right _
      (List.mem_singleton_self _), hx⟩, rfl⟩
  · rcases h n hn with h | h
    · exact Or.inl h
    · right
      rw [List.flatMap_append, List.map_append, List.mem_append]
      exact Or.inl h

/-- Adding a datatype block to the earlier declarations adds the entries that `F` gives for the
    block to the entries that `F` gives for the earlier datatype blocks, when the entries of the
    block come first and the other entries `A` and `B` surround those of the earlier blocks. -/
theorem datatype_entries_iff {α : Type _} {done : List (List Decl)} {block : MutualDatatype Unit}
    {F : MutualDatatype Unit → List α} {q : α} {A B : Prop} :
    (q ∈ F block ∨ A ∨ (∃ (block' : MutualDatatype Unit) (md : MetaData Expression),
        Decl.type (.data block') md ∈ done.flatten ∧ q ∈ F block') ∨ B) ↔
      (A ∨ (∃ (block' : MutualDatatype Unit) (md : MetaData Expression),
        (Decl.type (.data block') md ∈ done.flatten ∨ (block' = block ∧ md = .empty)) ∧
          q ∈ F block') ∨ B) := by
  constructor
  · rintro (h | h | ⟨block', md, hmem, h⟩ | h)
    · exact Or.inr (Or.inl ⟨block, .empty, Or.inr ⟨rfl, rfl⟩, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨block', md, Or.inl hmem, h⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨block', md, hmem | ⟨rfl, rfl⟩, h⟩ | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨block', md, hmem, h⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))

/-- The same as `datatype_entries_iff` when no other entries surround those of the datatype
    blocks. -/
theorem datatype_entries_only_iff {α : Type _} {done : List (List Decl)}
    {block : MutualDatatype Unit} {F : MutualDatatype Unit → List α} {q : α} :
    (q ∈ F block ∨ ∃ (block' : MutualDatatype Unit) (md : MetaData Expression),
        Decl.type (.data block') md ∈ done.flatten ∧ q ∈ F block') ↔
      (∃ (block' : MutualDatatype Unit) (md : MetaData Expression),
        (Decl.type (.data block') md ∈ done.flatten ∨ (block' = block ∧ md = .empty)) ∧
          q ∈ F block') := by
  constructor
  · rintro (h | ⟨block', md, hmem, h⟩)
    · exact ⟨block, .empty, Or.inr ⟨rfl, rfl⟩, h⟩
    · exact ⟨block', md, Or.inl hmem, h⟩
  · rintro ⟨block', md, hmem | ⟨rfl, rfl⟩, h⟩
    · exact Or.inr ⟨block', md, hmem, h⟩
    · exact Or.inl h

/-- Adding a datatype block to the typing context and to the state keeps them in agreement: the
    state records the block's names, its datatypes in the pool, and its derived operators. -/
theorem stateAgrees_datatypeStep {done : List (List Decl)} {C C' Cs : LContext CoreLParams}
    {s : GenState} {block : MutualDatatype Unit}
    (hag : StateAgrees (famOf elim) done C s) (hC : C.addMutualBlock block = .ok C')
    (hequiv : LookupEquiv Cs C') :
    StateAgrees (famOf elim) (done ++ [[.type (.data block) .empty]]) C'
      { s with C := Cs
               reserved := block.map (·.name) ++ s.reserved
               dtCons := block.map (fun d => (d.name, d.typeArgs.length)) ++ s.dtCons
               octx := OpCtx.ofList (adtDerivedOps block (famOf elim) ++ s.octx.ops)
               pctx := adtDerivedPolyOps block (famOf elim) ++ s.pctx
               derivedPctx := adtDerivedPolyOps block (famOf elim) ++ s.derivedPctx } := by
  have hflat := flatten_append_singleton done [Decl.type (.data block) .empty]
  have hfuncs : (done.flatten ++ [Decl.type (.data block) .empty]).flatMap declFuncs =
      done.flatten.flatMap declFuncs := by
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      declFuncs]
  have hmemData : ∀ {block' : MutualDatatype Unit} {md : MetaData Expression},
      Decl.type (.data block') md ∈ done.flatten ++ [Decl.type (.data block) .empty] ↔
        Decl.type (.data block') md ∈ done.flatten ∨ (block' = block ∧ md = .empty) := by
    intro block' md
    simp only [List.mem_append, List.mem_singleton, Decl.type.injEq, TypeDecl.data.injEq]
  have hmemCon : ∀ {tc : TypeConstructor} {md : MetaData Expression},
      Decl.type (.con tc) md ∈ done.flatten ++ [Decl.type (.data block) .empty] ↔
        Decl.type (.con tc) md ∈ done.flatten := by
    intro tc md
    simp only [List.mem_append, List.mem_singleton, Decl.type.injEq, reduceCtorEq, false_and,
      or_false]
  refine
    { ctx := hequiv
      reserved := ?_
      aliases := ?_
      baseTypes := ?_
      tyCons := ?_
      dtCons := ?_
      vocab := ?_
      octx := ?_
      pctx := ?_
      derivedPctx := ?_
      procs := ?_ }
  · intro n hn
    rw [hflat]
    simp only [List.mem_append, List.mem_map] at hn
    rcases hn with ⟨d, hd, rfl⟩ | hn
    · right
      have hdn : (⟨d.name, ()⟩ : Expression.Ident) ∈
          (done.flatten ++ [Decl.type (.data block) .empty]).flatMap Decl.names := by
        simp only [List.flatMap_append, List.mem_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, Decl.names, TypeDecl.names, List.mem_map]
        exact Or.inr ⟨d, hd, rfl⟩
      exact List.mem_map.mpr ⟨_, hdn, rfl⟩
    · rcases hag.reserved n hn with h | h
      · exact Or.inl h
      · right
        rw [List.flatMap_append, List.map_append, List.mem_append]
        exact Or.inl h
  · have h := hag.aliases
    simp only [aliasesOf, hflat, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.append_nil] at h ⊢
    exact h
  · intro n
    change n ∈ s.baseTypes ↔ _
    rw [hag.baseTypes n, hflat]
    simp only [hmemCon]
  · intro kc
    change kc ∈ s.tyCons ↔ _
    rw [hag.tyCons kc, hflat]
    simp only [hmemCon]
  · intro kc
    change kc ∈ block.map (fun d => (d.name, d.typeArgs.length)) ++ s.dtCons ↔ _
    rw [List.mem_append, hag.dtCons kc, hflat]
    simp only [hmemData, List.mem_map]
    constructor
    · rintro (⟨d, hd, rfl⟩ | ⟨block', md, hmem, d, hd, rfl⟩)
      · exact ⟨block, .empty, Or.inr ⟨rfl, rfl⟩, d, hd, rfl⟩
      · exact ⟨block', md, Or.inl hmem, d, hd, rfl⟩
    · rintro ⟨block', md, hmem | ⟨rfl, rfl⟩, d, hd, rfl⟩
      · exact Or.inr ⟨block', md, hmem, d, hd, rfl⟩
      · exact Or.inl ⟨d, hd, rfl⟩
  · obtain ⟨hv0, hvn, hva⟩ := hag.vocab
    refine ⟨?_, ?_, addMutualBlock_knownTypes_getElem? hC hva⟩
    · intro k hk
      rcases addMutualBlock_knownTypes_inv hC hk with hold | ⟨d, hd, rfl, hlen⟩
      · rcases hv0 k hold with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_append_right _ h)
      · refine Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨d, hd, ?_⟩))
        rw [hlen]
    · intro k n hk hn harrow hbv
      rcases addMutualBlock_knownTypes_inv hC hk with hold | ⟨d, hd, rfl, hlen⟩
      · rcases hvn k n hold hn harrow hbv with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_append_right _ h)
      · refine Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨d, hd, ?_⟩))
        rw [hlen]
  · intro q
    change q ∈ (adtDerivedOps block (famOf elim) ++ s.octx.ops) ↔ _
    rw [List.mem_append, hag.octx q, hflat, hfuncs]
    simp only [hmemData]
    exact datatype_entries_iff (F := fun b => adtDerivedOps b (famOf elim))
  · intro q
    change q ∈ (adtDerivedPolyOps block (famOf elim) ++ s.pctx) ↔ _
    rw [List.mem_append, hag.pctx q, hflat, hfuncs]
    simp only [hmemData]
    exact datatype_entries_iff (F := fun b => adtDerivedPolyOps b (famOf elim))
  · intro q
    change q ∈ (adtDerivedPolyOps block (famOf elim) ++ s.derivedPctx) ↔ _
    rw [List.mem_append, hag.derivedPctx q, hflat]
    simp only [hmemData]
    exact datatype_entries_only_iff (F := fun b => adtDerivedPolyOps b (famOf elim))
  · intro sig
    change sig ∈ s.procs ↔ _
    rw [hag.procs sig, hflat]
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]

/-- The pool of the state and the context of a state that agrees with the typing context satisfy
    the vocabulary conditions of the datatype generator: the pool holds each known type name and
    each stored datatype of the context. -/
theorem StateAgrees.vocabOk {done : List (List Decl)} {C : LContext CoreLParams} {s : GenState}
    (hag : StateAgrees (famOf elim) done C s)
    (hstored : ∀ d ∈ C.datatypes.allDatatypes, ∃ block md,
      Decl.type (.data block) md ∈ done.flatten ∧ d ∈ block) :
    VocabOk s.C s.baseTypes (s.tyCons ++ s.dtCons) := by
  obtain ⟨hv0, hvn, hva⟩ := hag.vocab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [hag.ctx.knownTypes] at hk
    rcases hv0 k hk with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_append_right _ h)
  · intro k n hk hn harrow hbv
    rw [hag.ctx.knownTypes] at hk
    rcases hvn k n hk hn harrow hbv with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ h
  · rw [hag.ctx.knownTypes]
    exact hva
  · intro d hd
    rw [hag.ctx.datatypes] at hd
    obtain ⟨block, md, hmem, hdb⟩ := hstored d hd
    exact List.mem_append_right _ ((hag.dtCons _).mpr ⟨block, md, hmem, d, hdb, rfl⟩)

/-! ### Names and types of the reachability lemmas for types

The lemmas below say that a name which the typing introduces, and which no earlier declaration
uses, is absent from the reserved list of the datatype generator, and that a type the program
states is built from names the checker accepts. -/

/-- A type declaration of an earlier step or of the group names a type that the initial context
    does not know. -/
theorem StepSetup.typeDeclNames_unknown {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {d : Decl} (hd : d ∈ done.flatten ++ g) (hk : d.kind = .type) :
    ∀ n ∈ d.names, programContext.knownTypes[n.name]? = none :=
  declsWellTyped_typeNames_fresh (DeclsWellTyped.append hs.preTyped hs.typed) d hd hk

/-- No type declaration of an earlier step or of the group has an initially reserved name: such a
    name is a keyword, which the alphabet of the generator excludes, or a type that the initial
    context knows. -/
theorem StepSetup.typeDeclNames_notInit {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {d : Decl} (hd : d ∈ done.flatten ++ g) (hk : d.kind = .type) :
    ∀ n ∈ d.names, n.name ∉ initState.reserved := by
  intro n hn hinit
  have halpha := hs.scope.program.namesInAlphabet.1 d (hs.mem_program hd) n hn
  have hunknown := hs.typeDeclNames_unknown hd hk n hn
  rcases initReserved_known hinit with hkw | hknown
  · have hnot := StrataGenerators.Function.genIdentName_not_keyword _ halpha.1
    rw [hnot] at hkw
    exact Bool.false_ne_true hkw
  · have hknown' : programContext.knownTypes[n.name]?.isSome = true := hknown
    rw [hunknown] at hknown'
    exact Bool.false_ne_true hknown'

/-- The name of an abstract type declaration is a name that the declaration introduces. -/
theorem mem_names_con (tc : TypeConstructor) (md : MetaData Expression) :
    (⟨tc.name, ()⟩ : Expression.Ident) ∈ (Decl.type (.con tc) md).names := by
  simp only [Decl.names, TypeDecl.names, List.mem_singleton]

/-- The name of a type alias declaration is a name that the declaration introduces. -/
theorem mem_names_syn (ts : TypeSynonym) (md : MetaData Expression) :
    (⟨ts.name, ()⟩ : Expression.Ident) ∈ (Decl.type (.syn ts) md).names := by
  simp only [Decl.names, TypeDecl.names, List.mem_singleton]

/-- The name of a datatype of a block is a name that the block declaration introduces. -/
theorem mem_names_data {block : MutualDatatype Unit} {d : LDatatype Unit} (hd : d ∈ block)
    (md : MetaData Expression) :
    (⟨d.name, ()⟩ : Expression.Ident) ∈ (Decl.type (.data block) md).names := by
  simp only [Decl.names, TypeDecl.names, List.mem_map]
  exact ⟨d, hd, rfl⟩

/-- The name of a declaration of the earlier steps is among the names of those declarations. -/
theorem mem_doneNames {done : List (List Decl)} {d : Decl} (hd : d ∈ done.flatten)
    {n : Expression.Ident} (hn : n ∈ d.names) :
    n.name ∈ (done.flatten.flatMap Decl.names).map (·.name) :=
  List.mem_map.mpr ⟨n, List.mem_flatMap.mpr ⟨d, hd, hn⟩, rfl⟩

/-- A name that is not initially reserved, and that no earlier declaration uses, is absent from the
    reserved list of the datatype generator: the pools of base types, applied type constructors
    and datatypes, and the reserved names of a state that agrees with the typing context, are
    initially reserved or are names of earlier declarations. -/
theorem StateAgrees.not_initialReserved {done : List (List Decl)} {C : LContext CoreLParams}
    {s : GenState} (hag : StateAgrees (famOf elim) done C s) {x : String}
    (hinit : x ∉ initState.reserved)
    (hdone : x ∉ (done.flatten.flatMap Decl.names).map (·.name)) :
    x ∉ initialReserved s.baseTypes (s.tyCons ++ s.dtCons) s.reserved := by
  intro hx
  simp only [initialReserved, List.mem_cons, List.mem_append, List.mem_map] at hx
  rcases hx with rfl | ((hkw | hbase) | ⟨kc, hkc, rfl⟩) | hres
  · exact hinit (by simp only [initState, initialReserved, List.mem_cons, true_or])
  · refine hinit ?_
    simp only [initState, initialReserved, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inl (Or.inl (Or.inl hkw)))
  · rcases (hag.baseTypes x).mp hbase with hdef | ⟨tc, md, hmem, rfl, -⟩
    · refine hinit ?_
      simp only [initState, initialReserved, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inl (Or.inl (Or.inr hdef)))
    · exact hdone (mem_doneNames hmem (n := ⟨tc.name, ()⟩)
        (mem_names_con tc md))
  · rcases hkc with hkc | hkc
    · rcases (hag.tyCons kc).mp hkc with hdef | ⟨tc, md, hmem, rfl, -⟩
      · refine hinit ?_
        simp only [initState, initialReserved, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inl (Or.inr ⟨kc, hdef, rfl⟩))
      · exact hdone (mem_doneNames hmem (n := ⟨tc.name, ()⟩)
          (mem_names_con tc md))
    · obtain ⟨block, md, hmem, d, hd, rfl⟩ := (hag.dtCons kc).mp hkc
      exact hdone (mem_doneNames hmem (n := ⟨d.name, ()⟩)
        (mem_names_data hd md))
  · rcases hag.reserved x hres with h | h
    · exact hinit h
    · exact hdone h

/-- The pools of base types, applied type constructors and datatypes of a state that agrees with
    the typing context hold only names that the checker accepts, when each name of an earlier
    declaration is one. -/
theorem StateAgrees.pool_allowed {done : List (List Decl)} {C : LContext CoreLParams}
    {s : GenState} (hag : StateAgrees (famOf elim) done C s)
    (hdone : ∀ d ∈ done.flatten, ∀ n ∈ d.names, isAllowedName n.name = true) :
    (∀ b ∈ s.baseTypes, isAllowedName b = true) ∧
      (∀ kc ∈ s.tyCons ++ s.dtCons, isAllowedName kc.1 = true) := by
  constructor
  · intro b hb
    rcases (hag.baseTypes b).mp hb with hdef | ⟨tc, md, hmem, rfl, -⟩
    · refine coreKnownTypes_allowed (Std.HashMap.mem_iff_isSome_getElem?.mpr ?_)
      rw [defaultBaseTypes_arity b hdef]
      rfl
    · exact hdone _ hmem ⟨tc.name, ()⟩
        (mem_names_con tc md)
  · intro kc hkc
    rcases List.mem_append.mp hkc with hkc | hkc
    · rcases (hag.tyCons kc).mp hkc with hdef | ⟨tc, md, hmem, rfl, -⟩
      · refine coreKnownTypes_allowed (Std.HashMap.mem_iff_isSome_getElem?.mpr ?_)
        rw [defaultTyCons_arity kc hdef]
        rfl
      · exact hdone _ hmem ⟨tc.name, ()⟩
          (mem_names_con tc md)
    · obtain ⟨block, md, hmem, d, hd, rfl⟩ := (hag.dtCons kc).mp hkc
      exact hdone _ hmem ⟨d.name, ()⟩
        (mem_names_data hd md)

/-- The initial context registers `arrow` at arity two. -/
theorem programContext_arrow : programContext.knownTypes["arrow"]? = some 2 := by
  show Core.KnownTypes["arrow"]? = some 2
  rw [Core.knownTypes_getElem?]
  rfl

/-- The initial context registers `bitvec` at arity one. -/
theorem programContext_bitvec : programContext.knownTypes["bitvec"]? = some 1 := by
  show Core.KnownTypes["bitvec"]? = some 1
  rw [Core.knownTypes_getElem?]
  rfl

/-- No type declaration of an earlier step or of the group is named `arrow` or `bitvec`. -/
theorem StepSetup.typeDeclNames_ne {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {d : Decl} (hd : d ∈ done.flatten ++ g) (hk : d.kind = .type) :
    ∀ n ∈ d.names, n.name ≠ "arrow" ∧ n.name ≠ "bitvec" := by
  intro n hn
  have hunknown := hs.typeDeclNames_unknown hd hk n hn
  constructor
  · intro heq
    rw [heq, programContext_arrow] at hunknown
    exact absurd hunknown (by simp only [reduceCtorEq, not_false_eq_true])
  · intro heq
    rw [heq, programContext_bitvec] at hunknown
    exact absurd hunknown (by simp only [reduceCtorEq, not_false_eq_true])

/-- No applied type constructor of the pool of a state that agrees with the typing context is
    named `arrow`. -/
theorem StepSetup.pool_ne_arrow {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    ∀ kc ∈ s.tyCons ++ s.dtCons, kc.1 ≠ "arrow" := by
  intro kc hkc
  rcases List.mem_append.mp hkc with hkc | hkc
  · rcases (hs.agrees.tyCons kc).mp hkc with hdef | ⟨tc, md, hmem, rfl, -⟩
    · exact defaultTyCons_ne_arrow kc hdef
    · exact (hs.typeDeclNames_ne (d := .type (.con tc) md) (List.mem_append_left _ hmem) rfl
        ⟨tc.name, ()⟩ (mem_names_con tc md)).1
  · obtain ⟨block, md, hmem, d, hd, rfl⟩ := (hs.agrees.dtCons kc).mp hkc
    exact (hs.typeDeclNames_ne (d := .type (.data block) md) (List.mem_append_left _ hmem) rfl
      ⟨d.name, ()⟩ (mem_names_data hd md)).1

/-- The names that a declaration of the group keeps apart from the reserved names of the
    generator: a type parameter, a constructor name or a field name of a group of one declaration
    is not initially reserved, is not the name of an earlier declaration, and is not a name of
    the declaration itself. -/
theorem StepSetup.innerNames_fresh {P : Program} {done : List (List Decl)} {d : Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done [d] C C' s) :
    ∀ n ∈ declInnerNames d, n ∉ initState.reserved ∧
      n ∉ (done.flatten.flatMap Decl.names).map (·.name) ∧ n ∉ d.names.map (·.name) := by
  intro n hn
  obtain ⟨rest, hpos⟩ := hs.position
  have hget : P.decls[done.flatten.length]? = some d := by
    rw [hpos, List.append_assoc]
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.singleton_append,
      List.getElem?_cons_zero]
  have htake : P.decls.take done.flatten.length = done.flatten := by
    rw [hpos, List.append_assoc]
    exact List.take_left
  have h := hs.scope.program.innerNamesFresh _ d hget n hn
  rw [htake] at h
  exact h

/-- The names of the earlier declarations that a state agreeing with the typing context
    reserves are names that the checker accepts. -/
theorem StepSetup.doneNames_allowed {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    ∀ d ∈ done.flatten, ∀ n ∈ d.names, isAllowedName n.name = true :=
  fun d hd n hn => (hs.scope.program.namesInAlphabet.1 d
    (hs.mem_program (List.mem_append_left _ hd)) n hn).2

/-- A type that a declaration of the program states, and that names no datatype of the program,
    names no datatype of the pool of the state. -/
theorem StepSetup.dtCons_not_ref {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {ty : LMonoTy}
    (hno : ∀ n ∈ getTypeRefs ty, n ∉ (P.decls.flatMap declDatatypeArities).map Prod.fst) :
    ∀ r ∈ getTypeRefs ty, ∀ kc ∈ s.dtCons, kc.1 ≠ r := by
  intro r hr kc hkc hkr
  obtain ⟨block, md, hmem, d, hd, rfl⟩ := (hs.agrees.dtCons kc).mp hkc
  refine hno r hr (List.mem_map.mpr ⟨(d.name, d.typeArgs.length), ?_, hkr⟩)
  refine List.mem_flatMap.mpr ⟨.type (.data block) md,
    hs.mem_program (List.mem_append_left _ hmem), ?_⟩
  simp only [declDatatypeArities, List.mem_map]
  exact ⟨d, hd, rfl⟩

/-- A type whose type constructors are registered at their arities, that applies `bitvec` to no
    type, and that names no datatype called `bitvec`, applies `bitvec` nowhere: each `bitvec` in
    it is a width. -/
theorem bitvecWidthOnly_of {C : LContext CoreLParams} {block : MutualDatatype Unit}
    (hbv1 : C.knownTypes["bitvec"]? = some 1)
    (hdt : ∀ d ∈ C.datatypes.allDatatypes, d.name ≠ "bitvec")
    (hblk : ∀ d ∈ block, d.name ≠ "bitvec") :
    ∀ ty : LMonoTy, NoBitvecApplied ty → ArgsWellKinded C block ty → BitvecWidthOnly ty := by
  intro ty
  induction ty using LMonoTy.induct with
  | ftvar v => intro _ _; unfold BitvecWidthOnly; exact True.intro
  | bitvec n => intro _ _; unfold BitvecWidthOnly; exact True.intro
  | tcons k args ih =>
    intro hno hwk
    unfold BitvecWidthOnly
    refine ⟨?_, fun a ha => ih a ha ?_ (hwk.arg ha)⟩
    · intro hk
      subst hk
      have hlen : args.length = 0 := hno ("bitvec", args.length)
        (by simp [getTypeConsArities]) rfl
      rcases hwk.head with h | ⟨d', hd', hname, -⟩ | ⟨d', hd', hname, -⟩
      · rw [hbv1, hlen] at h
        simp only [Option.some.injEq] at h
        omega
      · exact hdt d' hd' hname
      · exact hblk d' hd' hname
    · intro q hq
      have hqarg : q ∈ getTypeConsArities (.tcons k args) := by
        simp only [getTypeConsArities, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨a, ha, hq⟩
      exact hno q hqarg

/-- The initial known types stay registered along the typing: `bitvec` has arity one in the
    typing context, and no datatype of the context or of the group is named `bitvec`. -/
theorem StepSetup.bitvec_facts {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    s.C.knownTypes["bitvec"]? = some 1 ∧
      (∀ d ∈ s.C.datatypes.allDatatypes, d.name ≠ "bitvec") := by
  refine ⟨?_, ?_⟩
  · rw [hs.agrees.ctx.knownTypes]
    exact declsWellTyped_knownTypes_mono hs.preTyped programContext_bitvec
  · intro d hd
    rw [hs.agrees.ctx.datatypes] at hd
    obtain ⟨block, md, hmem, hdb⟩ := hs.stored_datatypes d hd
    have hdname : (⟨d.name, ()⟩ : Expression.Ident) ∈ (Decl.type (.data block) md).names := by
      simp only [Decl.names, TypeDecl.names, List.mem_map]
      exact ⟨d, hdb, rfl⟩
    exact (hs.typeDeclNames_ne (d := .type (.data block) md) (List.mem_append_left _ hmem) rfl
      ⟨d.name, ()⟩ hdname).2

/-- A mutual block that `addMutualBlock` accepts has, in each datatype, constructor names that
    are different in pairs, and field names that are different in pairs across all of its
    constructors: the accessor of a field is `D..f`, and the generated functions have distinct
    names. A field can carry the name of a constructor or of a type parameter. -/
theorem addMutualBlock_namesNodup {C C' : LContext CoreLParams} {block : MutualDatatype Unit}
    (h : C.addMutualBlock block = .ok C') :
    ∀ d ∈ block, (constrNameList d.constrs).Nodup ∧ (fieldNameList d.constrs).Nodup := by
  intro d hd
  have hnd := (addMutualBlock_generatedFuncNames_fresh h).2
  simp only [MutualDatatype.generatedFuncNames] at hnd
  have h1 := (List.nodup_append.mp hnd).1
  have h2 := (List.nodup_append.mp h1).1
  have h3 := (List.nodup_append.mp h2).1
  have hctors := (List.nodup_append.mp h3).2.1
  have hdest := (List.nodup_append.mp h1).2.1
  refine ⟨?_, ?_⟩
  · have hsub : (d.constrs.map (fun c : LConstr Unit => c.name.name)).Sublist
        (block.flatMap (fun d : LDatatype Unit => d.constrs.map (fun c : LConstr Unit =>
          c.name.name))) :=
      List.sublist_flatMap_of_mem
        (fun d : LDatatype Unit => d.constrs.map (fun c : LConstr Unit => c.name.name)) block d hd
    exact List.Nodup.sublist hsub hctors
  · have hsub := List.Nodup.sublist (List.sublist_flatMap_of_mem
      (fun d : LDatatype Unit => d.constrs.flatMap (fun c =>
        c.args.map (fun arg => destructorFuncName d arg.1))) block d hd) hdest
    have heq : d.constrs.flatMap (fun c => c.args.map (fun arg => destructorFuncName d arg.1)) =
        (fieldNameList d.constrs).map (fun f => d.name ++ destructorSeparator ++ f) := by
      simp only [fieldNameList, List.map_flatMap, List.map_map]
      rfl
    rw [heq] at hsub
    exact List.Nodup.of_map _ hsub

/-- The block of a datatype declaration, typed and in the scope of the generator, is drawn by the
    datatype generator over the pool of the state at every large enough uniform bound. The block
    is well formed in the context of the state, new there, and its names and parameters are
    legal identifiers, fresh against the reserved names, so every constructor argument type is
    one the generator reaches. -/
theorem StepSetup.datatype_blockReach {P : Program} {done : List (List Decl)}
    {C C' : LContext CoreLParams} {s : GenState} {block : MutualDatatype Unit}
    {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.type (.data block) md] C C' s) :
    Eventually fun N => block ∈ SPMF.support
      (DatatypeGen.genMutuallyRecursiveDatatypes (G := SPMF)
        s.baseTypes (s.tyCons ++ s.dtCons) N N N N N N s.reserved) := by
  have hmem : Decl.type (.data block) md ∈ P.decls :=
    hs.mem_program (List.mem_append_right _ (List.mem_singleton_self _))
  have hmd : md = .empty := hs.scope.program.declMetadataEmpty _ hmem
  subst hmd
  have hC : C.addMutualBlock block = .ok C' := declsWellTyped_data_inv hs.typed
  have hag := hs.agrees
  obtain ⟨Cs, hCs, -⟩ := LookupEquiv.addMutualBlock hag.ctx hC
  have hwf : MutualADTWF s.C block := Datatype.addMutualBlock_sound hCs
  have hgmem : Decl.type (.data block) .empty ∈ done.flatten ++ [Decl.type (.data block) .empty] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hdmem : ∀ d ∈ block, (⟨d.name, ()⟩ : Expression.Ident) ∈
      (Decl.type (.data block) .empty).names := by
    intro d hd
    simp only [Decl.names, TypeDecl.names, List.mem_map]
    exact ⟨d, hd, rfl⟩
  have hbn : (Decl.type (.data block) .empty).names.map (·.name) = block.map (·.name) := by
    simp only [Decl.names, TypeDecl.names, List.map_map]
    rfl
  -- The names of the datatypes are fresh against the reserved list of the generator.
  have hnamesFresh : ∀ d ∈ block, d.name ∉ initialReserved s.baseTypes (s.tyCons ++ s.dtCons)
      s.reserved := by
    intro d hd
    exact hag.not_initialReserved
      (hs.typeDeclNames_notInit hgmem rfl _ (hdmem d hd))
      (hs.names_notDone (d := Decl.type (.data block) .empty) (List.mem_singleton_self _)
        (hdmem d hd))
  -- The inner names are fresh against the reserved list of the generator and the block names.
  have hinner : ∀ n ∈ declInnerNames (Decl.type (.data block) .empty),
      n ∉ block.map (·.name) ++ initialReserved s.baseTypes (s.tyCons ++ s.dtCons) s.reserved ∧
        NameInAlphabet n := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := hs.innerNames_fresh n hn
    refine ⟨?_, hs.scope.program.namesInAlphabet.2.1 _ hmem n hn⟩
    rw [hbn] at h3
    simp only [List.mem_append, not_or]
    exact ⟨h3, hag.not_initialReserved h1 h2⟩
  have hparamsIn : ∀ d ∈ block, ∀ p ∈ d.typeArgs,
      p ∈ declInnerNames (Decl.type (.data block) .empty) := by
    intro d hd p hp
    simp only [declInnerNames, List.mem_flatMap, List.mem_append]
    exact ⟨d, hd, Or.inl hp⟩
  have hnamesIn : ∀ d ∈ block, ∀ nm ∈ ctorsNames d.constrs,
      nm ∈ declInnerNames (Decl.type (.data block) .empty) := by
    intro d hd nm hnm
    simp only [declInnerNames, List.mem_flatMap, List.mem_append]
    exact ⟨d, hd, Or.inr hnm⟩
  have hctorsIn : ∀ d ∈ block, ∀ nm ∈ constrNameList d.constrs, nm ∈ ctorsNames d.constrs := by
    intro d hd nm hnm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hnm
    exact List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_self⟩
  have hfieldsIn : ∀ d ∈ block, ∀ nm ∈ fieldNameList d.constrs, nm ∈ ctorsNames d.constrs := by
    intro d hd nm hnm
    obtain ⟨c, hc, hnm'⟩ := List.mem_flatMap.mp hnm
    exact List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_of_mem _ hnm'⟩
  have hnames : ∀ d ∈ block, NameInAlphabet d.name := fun d hd =>
    hs.scope.program.namesInAlphabet.1 _ hmem ⟨d.name, ()⟩ (hdmem d hd)
  have hvocab : VocabOk s.C s.baseTypes (s.tyCons ++ s.dtCons) :=
    hag.vocabOk hs.stored_datatypes
  have hn : NamesOk s.baseTypes (s.tyCons ++ s.dtCons) (block.map (·.name)) := by
    refine ⟨?_, hs.pool_ne_arrow, ?_, ?_⟩
    · intro n hn'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn'
      exact (hs.typeDeclNames_ne hgmem rfl _ (hdmem d hd)).1
    · intro kc hkc hin
      obtain ⟨d, hd, hdeq⟩ := List.mem_map.mp hin
      exact hnamesFresh d hd (hdeq ▸ mem_initialReserved_of_tyCon hkc)
    · intro b hb hin
      obtain ⟨d, hd, hdeq⟩ := List.mem_map.mp hin
      exact hnamesFresh d hd (hdeq ▸ mem_initialReserved_of_base hb)
  -- Each `bitvec` in a constructor argument is a width.
  obtain ⟨hbv1, hdt⟩ := hs.bitvec_facts
  have hbv : ∀ d ∈ block, ∀ c ∈ d.constrs, ∀ arg ∈ c.args, BitvecWidthOnly arg.2 := by
    intro d hd c hc arg harg
    refine bitvecWidthOnly_of hbv1 hdt (fun d' hd' => ?_) arg.2 ?_
      (argsWellKinded_ty hwf d hd c hc arg harg)
    · exact (hs.typeDeclNames_ne hgmem rfl _ (hdmem d' hd')).2
    · refine hs.scope.program.noBitvecApplied.1 _ hmem arg.2 ?_
      simp only [declSignatureTys, List.mem_flatMap, List.mem_map]
      exact ⟨d, hd, c, hc, arg, harg, rfl⟩
  obtain ⟨N0, hN0⟩ := genMutuallyRecursiveDatatypes_complete_of_MutualADTWF_uniform
    (baseTypes := s.baseTypes) (tyCons := s.tyCons ++ s.dtCons) (C := s.C)
    (extraReserved := s.reserved) hn hwf (fun d hd => hwf.namesNew d hd)
    (fun d hd => (hnames d hd).1) hnamesFresh
    (fun d hd p hp => (hinner p (hparamsIn d hd p hp)).2.1)
    (fun d hd p hp => (hinner p (hparamsIn d hd p hp)).1)
    (fun d hd p hp => (hinner p (hparamsIn d hd p hp)).2.2)
    (fun d hd c hc => hs.scope.types.testerNamesDefault block .empty hmem d hd c hc)
    (fun d hd nm hnm => (hinner nm (hnamesIn d hd nm hnm)).2.1)
    (fun d hd => (addMutualBlock_namesNodup hC d hd).1)
    (fun d hd => (addMutualBlock_namesNodup hC d hd).2)
    (fun d hd nm hnm => (hinner nm (hnamesIn d hd nm (hctorsIn d hd nm hnm))).1)
    (fun d hd nm hnm => (hinner nm (hnamesIn d hd nm (hfieldsIn d hd nm hnm))).1)
    hvocab hbv
  -- The bounds of the generator are large enough for the block, from some point on.
  have hbounds : Eventually fun N => (block.length ≤ N + 1 ∧ N0 ≤ N) ∧
      (∀ d ∈ block, d.typeArgs.length ≤ N) ∧
      (∀ d ∈ block, ∀ c ∈ d.constrs, c.args.length ≤ N) ∧
      (∀ d ∈ block, d.constrs.length ≤ N) :=
    (((le_eventually block.length).and (le_eventually N0)).mono fun N h => ⟨by omega, h.2⟩).and
      ((Eventually.forall_mem block fun d _ => le_eventually d.typeArgs.length).and
        ((Eventually.forall_mem block fun d _ =>
          Eventually.forall_mem d.constrs fun c _ => le_eventually c.args.length).and
        (Eventually.forall_mem block fun d _ => le_eventually d.constrs.length)))
  exact hbounds.mono fun N ⟨⟨h1, h5⟩, h2, h3, h4⟩ =>
    hN0 N N N N N N h1 h2 h3 (fun d hd => by have h4d := h4 d hd; omega) h5

/-- A mutual datatype block, typed and in the scope of the generator, is one step of the
    generator, and the state it reaches agrees with the context after it. -/
theorem traceStep_datatype {P : Program} {done : List (List Decl)} {C C' : LContext CoreLParams}
    {s : GenState} {block : MutualDatatype Unit} {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.type (.data block) md] C C' s) :
    StepFrom (famOf elim) allBody maxPolyArity done [.type (.data block) md] C' s := by
  have hmem : Decl.type (.data block) md ∈ P.decls :=
    hs.mem_program (List.mem_append_right _ (List.mem_singleton_self _))
  have hmd : md = .empty := hs.scope.program.declMetadataEmpty _ hmem
  subst hmd
  have hC : C.addMutualBlock block = .ok C' := declsWellTyped_data_inv hs.typed
  have hag := hs.agrees
  obtain ⟨Cs, hCs, hequiv⟩ := LookupEquiv.addMutualBlock hag.ctx hC
  have hnames : ∀ d ∈ block, NameInAlphabet d.name := by
    intro d hd
    refine hs.scope.program.namesInAlphabet.1 _ hmem ⟨d.name, ()⟩ ?_
    simp only [Decl.names, TypeDecl.names, List.mem_map]
    exact ⟨d, hd, rfl⟩
  refine ⟨_, ?_, stateAgrees_datatypeStep hag hC hequiv⟩
  exact extendDatatype_eventually hs.datatype_blockReach (fun d hd => (hnames d hd).2) hCs

/-- The names of a `distinct` group with its constants, as the generator draws them: the name of
    the assertion is drawn fresh, then the names of the constants fresh against it, and every
    name is a legal identifier that the checker accepts and is distinct from the others. -/
theorem StepSetup.distinct_namesReach {P : Program} {done : List (List Decl)}
    {C C' : LContext CoreLParams} {s : GenState} {τ : LMonoTy} {cs : List String} {nm : String}
    (hs : StepSetup elim allBody maxPolyArity P done (cs.map (mkConstantDecl · τ) ++
      [mkDistinctDecl nm (distinctElems τ cs)]) C C' s) :
    nm ∈ SPMF.support (DatatypeGen.genFreshName (G := SPMF) s.reserved) ∧
      isAllowedName nm = true ∧
      cs ∈ SPMF.support (DatatypeGen.genFreshNames (G := SPMF) (nm :: s.reserved) cs.length) ∧
      (∀ c ∈ cs, isAllowedName c = true) ∧ cs.Nodup := by
  have hnodup := hs.stepNames_nodup
  have hfm : ∀ l : List String, l.flatMap (fun a => [(⟨a, ()⟩ : Expression.Ident)]) =
      l.map (fun a => ⟨a, ()⟩) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons, List.map_cons, ih, List.singleton_append]
  simp only [List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, mkConstantDecl, mkDistinctDecl, Decl.names, Decl.name, constantFunc,
    hfm] at hnodup
  have hcsnd : cs.Nodup := by
    have h1 := (List.nodup_append.mp hnodup).1
    exact List.Nodup.of_map (fun c : String => (⟨c, ()⟩ : Expression.Ident)) h1
  have hdmem : mkDistinctDecl nm (distinctElems τ cs) ∈ cs.map (mkConstantDecl · τ) ++
      [mkDistinctDecl nm (distinctElems τ cs)] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hcmem : ∀ c ∈ cs, mkConstantDecl c τ ∈ cs.map (mkConstantDecl · τ) ++
      [mkDistinctDecl nm (distinctElems τ cs)] :=
    fun c hc => List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hnmAlpha : NameInAlphabet nm :=
    hs.scope.program.namesInAlphabet.1 _ (hs.mem_program (List.mem_append_right _ hdmem)) ⟨nm, ()⟩
      (List.mem_singleton_self _)
  have hnmRes : nm ∉ s.reserved :=
    hs.names_notReserved hdmem (by intro h; cases h) ⟨nm, ()⟩ (List.mem_singleton_self _)
  have hcAlpha : ∀ c ∈ cs, NameInAlphabet c := fun c hc =>
    hs.scope.program.namesInAlphabet.1 _ (hs.mem_program (List.mem_append_right _ (hcmem c hc)))
      ⟨c, ()⟩
      (List.mem_singleton_self _)
  have hcRes : ∀ c ∈ cs, c ∉ s.reserved := fun c hc =>
    hs.names_notReserved (hcmem c hc) (by intro h; cases h) ⟨c, ()⟩ (List.mem_singleton_self _)
  have hnmNotCs : ∀ c ∈ cs, c ≠ nm := by
    intro c hc hceq
    have h := (List.nodup_append.mp hnodup).2.2 ⟨c, ()⟩ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      ⟨nm, ()⟩ (List.mem_singleton_self _)
    exact h (by rw [hceq])
  refine ⟨genFreshName_complete s.reserved nm hnmAlpha.1 hnmRes, hnmAlpha.2, ?_,
    fun c hc => (hcAlpha c hc).2, hcsnd⟩
  exact genFreshNames_complete cs (nm :: s.reserved) hcsnd (fun c hc => (hcAlpha c hc).1)
    (fun c hc => by
      simp only [List.mem_cons, not_or]
      exact ⟨hnmNotCs c hc, hcRes c hc⟩)

/-- A typing derivation for a list of constants whose head is `c` gives that the head constant is
    well typed in the starting context. -/
theorem declsWellTyped_consts_head {P : Program} {C C₁ : LContext CoreLParams} {c : String}
    {cs : List String} {τ : LMonoTy}
    (h : DeclsWellTyped P C [] ((c :: cs).map (mkConstantDecl · τ)) C₁) :
    FuncWellTyped C [] (constantFunc c τ) := by
  cases h with
  | cons _ _ _ _ _ _ hd hrest =>
    have hd' : DeclWellTyped P C [] (Decl.func (constantFunc c τ) .empty) _ := hd
    cases hd' with
    | func _ _ _ _ _ _ hfw _ => exact hfw

/-- The element type of a `distinct` group is reached by the generator of types that mention no
    datatype, over the base types and the applied type constructors of the state, at every large
    enough depth, and every type constructor it names is one the checker accepts as a user name.
    The type is ground, because the constants have no type parameters, and mentions no datatype,
    by the scope. -/
theorem StepSetup.distinct_tyReach {P : Program} {done : List (List Decl)}
    {C C' : LContext CoreLParams} {s : GenState} {τ : LMonoTy} {cs : List String} {nm : String}
    (hs : StepSetup elim allBody maxPolyArity P done (cs.map (mkConstantDecl · τ) ++
      [mkDistinctDecl nm (distinctElems τ cs)]) C C' s) (hne : cs ≠ []) :
    (Eventually fun d => τ ∈ SPMF.support
      (genNonRecursiveArgTy (G := SPMF) s.baseTypes s.tyCons [] d)) ∧
      mtyAllTyConsNames isAllowedName τ = true := by
  have hag := hs.agrees
  obtain ⟨C₁, hconsts, hdist⟩ := DeclsWellTyped.append_inv hs.typed
  obtain ⟨c₀, cs', rfl⟩ : ∃ c₀ cs', cs = c₀ :: cs' := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons c cs' => exact ⟨c, cs', rfl⟩
  have hfw := declsWellTyped_consts_head hconsts
  have hτmem : τ ∈ (constantFunc c₀ τ).output :: (constantFunc c₀ τ).inputs.values := by
    simp only [constantFunc, List.mem_cons, true_or]
  have hwkC : ∀ ref n, (ref, n) ∈ getTypeConsArities τ → C.knownTypes[ref]? = some n :=
    fun ref n hn => hfw.signatureWellKinded τ hτmem ref n hn
  have hwk : ArgsWellKinded s.C [] τ := by
    intro ref n hn
    left
    rw [hag.ctx.knownTypes]
    exact hwkC ref n hn
  have hfv : ∀ v ∈ LMonoTy.freeVars τ, v ∈ ([] : List TyIdentifier) := by
    intro v hv
    have hvsig : v ∈ LMonoTy.freeVars (LMonoTy.mkArrow' (constantFunc c₀ τ).output
        ((constantFunc c₀ τ).inputs.map Prod.snd)) := by
      simpa only [constantFunc, ListMap.values, List.map_nil, LMonoTy.mkArrow'] using hv
    exact hfw.noUndeclaredVars v hvsig
  -- The group is in the scope of the generator.
  have hcmem : mkConstantDecl c₀ τ ∈ (c₀ :: cs').map (mkConstantDecl · τ) ++
      [mkDistinctDecl nm (distinctElems τ (c₀ :: cs'))] :=
    List.mem_append_left _ (List.mem_map.mpr ⟨c₀, List.mem_cons_self, rfl⟩)
  have hdmem : mkDistinctDecl nm (distinctElems τ (c₀ :: cs')) ∈ (c₀ :: cs').map
      (mkConstantDecl · τ) ++ [mkDistinctDecl nm (distinctElems τ (c₀ :: cs'))] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hno : ∀ n ∈ getTypeRefs τ, n ∉ (P.decls.flatMap declDatatypeArities).map Prod.fst := by
    intro n hn
    have hemem : (.op genLoc ⟨c₀, ()⟩ (some τ) : Expression.Expr) ∈
        distinctElems τ (c₀ :: cs') := by
      simp only [distinctElems, List.map_cons, List.mem_cons, true_or]
    have hτannot : τ ∈ exprAnnots (.op genLoc ⟨c₀, ()⟩ (some τ) : Expression.Expr) := by
      simp only [exprAnnots, Option.toList_some, List.mem_singleton]
    exact hs.scope.types.distinctTypeNoDatatype ⟨nm, ()⟩ (distinctElems τ (c₀ :: cs')) .empty
      (hs.mem_program (List.mem_append_right _ hdmem)) _ hemem τ hτannot n hn
  obtain ⟨hbv1, hdt⟩ := hs.bitvec_facts
  have hbv : BitvecWidthOnly τ := by
    refine bitvecWidthOnly_of hbv1 hdt (fun d hd => absurd hd List.not_mem_nil) τ ?_ hwk
    refine hs.scope.program.noBitvecApplied.1 _
      (hs.mem_program (List.mem_append_right _ hcmem)) τ ?_
    simp only [mkConstantDecl, declSignatureTys, constantFunc, List.mem_cons, true_or]
  have hvocab : VocabOk s.C s.baseTypes (s.tyCons ++ s.dtCons) :=
    hag.vocabOk hs.stored_datatypes
  obtain ⟨hb, htc⟩ := hag.pool_allowed hs.doneNames_allowed
  refine ⟨genNonRecursiveArgTy_eventually_of_datatypePool hs.pool_ne_arrow hvocab [] τ hfv hwk
    hbv (hs.dtCons_not_ref hno), ?_⟩
  exact mtyAllTyConsNames_of_wellKinded hvocab hb htc (fun ref n hn => by
    rw [hag.ctx.knownTypes]
    exact hwkC ref n hn)

/-- The type `int` is reached by the generator of types that mention no datatype, at every large
    enough depth, and it names only type constructors that the checker accepts as user names. -/
theorem StepSetup.int_tyReach {P : Program} {done : List (List Decl)} {g : List Decl}
    {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    (Eventually fun d => LMonoTy.int ∈ SPMF.support
      (genNonRecursiveArgTy (G := SPMF) s.baseTypes s.tyCons [] d)) ∧
      mtyAllTyConsNames isAllowedName LMonoTy.int = true := by
  have hag := hs.agrees
  have hintC : C.knownTypes["int"]? = some 0 :=
    declsWellTyped_knownTypes_mono hs.preTyped simpleTyArities_programContext.int
  have hwkC : ∀ ref n,
    (ref, n) ∈ getTypeConsArities LMonoTy.int → C.knownTypes[ref]? = some n := by
    intro ref n hn
    have hn' : (ref, n) = ("int", 0) := by
      simpa [LMonoTy.int, getTypeConsArities] using hn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hn'
    exact hintC
  have hwk : ArgsWellKinded s.C [] LMonoTy.int := by
    intro ref n hn
    left
    rw [hag.ctx.knownTypes]
    exact hwkC ref n hn
  have hfv : ∀ v ∈ LMonoTy.freeVars LMonoTy.int, v ∈ ([] : List TyIdentifier) := by
    intro v hv
    simp only [LMonoTy.int, LMonoTy.freeVars, LMonoTys.freeVars, List.not_mem_nil] at hv
  have hbv : BitvecWidthOnly LMonoTy.int := by
    simp [LMonoTy.int, BitvecWidthOnly]
  have hnodt : ∀ r ∈ getTypeRefs LMonoTy.int, ∀ kc ∈ s.dtCons, kc.1 ≠ r := by
    intro r hr kc hkc hkr
    obtain ⟨block, md, hmem, d, hd, rfl⟩ := (hag.dtCons kc).mp hkc
    have hunk := hs.typeDeclNames_unknown (d := Decl.type (.data block) md)
      (List.mem_append_left _ hmem) rfl ⟨d.name, ()⟩ (mem_names_data hd md)
    have hrint : r = "int" := by
      simpa [LMonoTy.int, getTypeRefs] using hr
    have hdn : d.name = "int" := hkr.trans hrint
    have hk := simpleTyArities_programContext.int
    have hunk' : programContext.knownTypes["int"]? = none := by
      simpa [hdn] using hunk
    rw [hk] at hunk'
    exact absurd hunk' (by simp)
  obtain ⟨hb, htc⟩ := hag.pool_allowed hs.doneNames_allowed
  have hvocab : VocabOk s.C s.baseTypes (s.tyCons ++ s.dtCons) :=
    hag.vocabOk hs.stored_datatypes
  refine ⟨genNonRecursiveArgTy_eventually_of_datatypePool hs.pool_ne_arrow hvocab [] LMonoTy.int
    hfv hwk hbv hnodt, ?_⟩
  exact mtyAllTyConsNames_of_wellKinded hvocab hb htc (fun ref n hn => by
    rw [hag.ctx.knownTypes]
    exact hwkC ref n hn)

/-- A `distinct` group with the constants declared right before it, typed and in the scope of the
    generator, is one step of the generator, and the state it reaches agrees with the context
    after it, once the element type is reached. -/
theorem traceStep_distinct_of_tyReach {P : Program} {done : List (List Decl)}
    {C C' : LContext CoreLParams} {s : GenState} {τ : LMonoTy} {cs : List String} {nm : String}
    (hs : StepSetup elim allBody maxPolyArity P done (cs.map (mkConstantDecl · τ) ++
      [mkDistinctDecl nm (distinctElems τ cs)]) C C' s)
    (hτ : Eventually fun d => τ ∈ SPMF.support
      (genNonRecursiveArgTy (G := SPMF) s.baseTypes s.tyCons [] d))
    (hτAllowed : mtyAllTyConsNames isAllowedName τ = true) :
    StepFrom (famOf elim) allBody maxPolyArity done (cs.map (mkConstantDecl · τ) ++
      [mkDistinctDecl nm (distinctElems τ cs)]) C' s := by
  have hag := hs.agrees
  obtain ⟨hnmGen, hnmAllowed, hcsGen, hcsAllowed, hcsNodup⟩ := hs.distinct_namesReach
  -- The typing: the constants extend the context, the assertion leaves it unchanged.
  obtain ⟨C₁, hconsts, hdist⟩ := DeclsWellTyped.append_inv hs.typed
  have hC' : C' = C₁ := declsWellTyped_distinct_inv hdist
  have hconsts' : DeclsWellTyped P C [] ((cs.map (constantFunc · τ)).map
      fun f => Decl.func f .empty) C₁ := by
    rw [List.map_map]
    exact hconsts
  obtain ⟨hext, hfresh⟩ := declsWellTyped_funcs_inv hconsts'
  -- The constants are registered.
  have hnames : (cs.map (constantFunc · τ)).map (fun f => f.name.name) = cs := by
    rw [List.map_map]
    exact List.map_id _
  obtain ⟨s₁, hreg⟩ := registerFuncs_isSome (s := s) (fs := cs.map (constantFunc · τ))
    (by rw [hnames]; exact hcsNodup)
    (fun g hg hmem => hfresh g hg ((hag.ctx.mem_functions _).mp hmem))
  refine ⟨{ s₁ with reserved := cs ++ nm :: s.reserved }, ?_, ?_⟩
  · exact extendDistinct_eventually hnmGen hnmAllowed hτ hτAllowed hcsGen hcsAllowed hreg
  · have hgf : ∀ l : List String, (l.map (mkConstantDecl · τ)).flatMap declFuncs =
        l.map (constantFunc · τ) := by
      intro l
      induction l with
      | nil => rfl
      | cons c l ih =>
        simp only [List.map_cons, List.flatMap_cons, ih]
        rfl
    have hfuncs : (cs.map (mkConstantDecl · τ) ++
        [mkDistinctDecl nm (distinctElems τ cs)]).flatMap declFuncs =
        cs.map (constantFunc · τ) := by
      have hd0 : [mkDistinctDecl nm (distinctElems τ cs)].flatMap declFuncs = [] := rfl
      rw [List.flatMap_append, hgf, hd0, List.append_nil]
    have hres : ((cs ++ [nm]) ++ s.reserved) = cs ++ nm :: s.reserved := by
      simp only [List.append_assoc, List.singleton_append]
    have hagree := stateAgrees_funcsGroupStep (done := done) (C' := C') (s := s) (s₁ := s₁)
      (ds := cs.map (mkConstantDecl · τ) ++ [mkDistinctDecl nm (distinctElems τ cs)])
      (rs := cs ++ [nm]) (fun d hd => ?_) (fun n hn => ?_) hag
      (by rw [hfuncs, hC']; exact hext) (by rw [hfuncs]; exact hreg)
    · rw [hres] at hagree
      exact hagree
    · rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hd
        exact Or.inl (Or.inl ⟨_, _, rfl⟩)
      · rw [List.mem_singleton.mp hd]
        exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
    · rw [List.mem_append, List.mem_singleton] at hn
      refine List.mem_map.mpr ⟨⟨n, ()⟩, List.mem_flatMap.mpr ?_, rfl⟩
      rcases hn with hn | rfl
      · exact ⟨mkConstantDecl n τ, List.mem_append_left _ (List.mem_map_of_mem hn), by
          simp only [Decl.names, Decl.name, mkConstantDecl, constantFunc, List.mem_singleton]⟩
      · exact ⟨mkDistinctDecl n (distinctElems τ cs), List.mem_append_right _
          (List.mem_singleton_self _), by
          simp only [Decl.names, Decl.name, mkDistinctDecl, List.mem_singleton]⟩

/-- A `distinct` group with the constants declared right before it, typed and in the scope of the
    generator, is one step of the generator, and the state it reaches agrees with the context
    after it. A group without a constant names no element type, so the proof takes `int` as the
    element type. -/
theorem traceStep_distinct {P : Program} {done : List (List Decl)} {C C' : LContext CoreLParams}
    {s : GenState} {τ : LMonoTy} {cs : List String} {nm : String}
    (hs : StepSetup elim allBody maxPolyArity P done (cs.map (mkConstantDecl · τ) ++
      [mkDistinctDecl nm (distinctElems τ cs)]) C C' s) :
    StepFrom (famOf elim) allBody maxPolyArity done (cs.map (mkConstantDecl · τ) ++
      [mkDistinctDecl nm (distinctElems τ cs)]) C' s := by
  by_cases hne : cs = []
  · subst hne
    have hs' : StepSetup elim allBody maxPolyArity P done
        (([] : List String).map (mkConstantDecl · LMonoTy.int) ++
          [mkDistinctDecl nm (distinctElems LMonoTy.int [])]) C C' s := hs
    obtain ⟨hτ, hτAllowed⟩ := hs'.int_tyReach
    exact traceStep_distinct_of_tyReach (τ := LMonoTy.int) hs' hτ hτAllowed
  · obtain ⟨hτ, hτAllowed⟩ := hs.distinct_tyReach hne
    exact traceStep_distinct_of_tyReach hs hτ hτAllowed

/-- The expression of an axiom of the program is reached by `genLExpr` at every large enough
    depth over the state's operators, at the arity cap `maxPolyArity`. -/
theorem eventually_genLExpr_of_axiomInScope {P : Program} {done : List (List Decl)}
    {g : List Decl} {C C' : LContext CoreLParams} {s : GenState}
    (hs : StepSetup elim allBody maxPolyArity P done g C C' s)
    {a : Axiom} {md : MetaData Expression}
    (hmem : Decl.ax a md ∈ P.decls) (hwt : ExprWellTyped C [] a.e .bool) :
    Eventually fun N => a.e ∈ SPMF.support
      (genLExpr (G := SPMF) [] (opsOver [] s.octx) s.pctx [] [] N .bool
        (maxPolyArity := maxPolyArity)) := by
  have hshape : ExprShaped [] a.e :=
    (hs.scope.expressions.generatedExprs.2 _ hmem).1 a md rfl
  have hallow : exprAllSub (fun s => ∀ o, exprSpine s = (some o, 0) →
      elim = true ∨ o ∉ elimFuncNames P.decls) a.e :=
    exprAllSub_elimAllowed (hs.elimOk.imp id fun hno => (hno.2 _ hmem).1 a md rfl)
  exact eventually_genLExpr_of_scope hs.genCtxAgrees_axiom hwt.1 hwt.2.2 hshape
    (exprAllSub_of_forall (fun _ _ _ _ => trivial) a.e) hallow
    (((hs.arity.2 _ hmem).1 a md rfl).of_subset hs.pctx_subset)

/-- Reserving the name of an axiom keeps the state in agreement with the context after the axiom
    declaration. -/
theorem stateAgrees_axiomStep {done : List (List Decl)} {C : LContext CoreLParams} {s : GenState}
    {nm : String} {e : PExpr} (hag : StateAgrees (famOf elim) done C s) :
    StateAgrees (famOf elim) (done ++ [[mkAxiomDecl nm e]]) C
      { s with reserved := nm :: s.reserved } := by
  have hfl : [mkAxiomDecl nm e].flatMap declFuncs = [] := rfl
  have hext : FactoryExtendedBy (fun f g => g = f) C C
      (([mkAxiomDecl nm e].flatMap declFuncs).map (·.toLFunc)) := by
    rw [hfl]
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ hf => absurd hf List.not_mem_nil,
      fun n hn => Or.inl hn⟩
  have hreg : s.registerFuncs ([mkAxiomDecl nm e].flatMap declFuncs) = some s := by
    rw [hfl]; rfl
  refine stateAgrees_funcsGroupStep (ds := [mkAxiomDecl nm e]) (rs := [nm]) (s₁ := s)
    (fun d hd => ?_) (fun n hn => ?_) hag hext hreg
  · rw [List.mem_singleton.mp hd]
    exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  · rw [List.mem_singleton.mp hn]
    exact List.mem_map.mpr ⟨⟨nm, ()⟩, List.mem_flatMap.mpr
      ⟨mkAxiomDecl nm e, List.mem_singleton_self _, List.mem_singleton_self _⟩, rfl⟩

/-- An axiom declaration, typed and in the scope of the generator, is one step of the generator,
    and the state it reaches agrees with the context after it. -/
theorem traceStep_axiom {P : Program} {done : List (List Decl)} {C C' : LContext CoreLParams}
    {s : GenState} {a : Axiom} {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.ax a md] C C' s) :
    StepFrom (famOf elim) allBody maxPolyArity done [.ax a md] C' s := by
  have hmem : Decl.ax a md ∈ P.decls :=
    hs.mem_program (List.mem_append_right _ (List.mem_singleton_self _))
  have hmd : md = .empty := hs.scope.program.declMetadataEmpty _ hmem
  subst hmd
  obtain ⟨hwt, -, rfl⟩ := declsWellTyped_ax_inv hs.typed
  have hag := hs.agrees
  have hnameMem : (⟨a.name, ()⟩ : Expression.Ident) ∈ (Decl.ax a .empty).names := by
    simp only [Decl.names, Decl.name, List.mem_singleton]
  obtain ⟨hnameAlpha, hnm⟩ := hs.fresh_name hmem hnameMem
  have hdecl : mkAxiomDecl a.name a.e = Decl.ax a .empty := rfl
  refine ⟨{ s with reserved := a.name :: s.reserved }, ?_, ?_⟩
  · have h := extendAxiom_eventually (fam := famOf elim) (allBody := allBody) hnm hnameAlpha.2
      (eventually_genLExpr_of_axiomInScope hs hmem hwt)
    rw [hdecl] at h
    exact h
  · have h := stateAgrees_axiomStep (nm := a.name) (e := a.e) hag
    rw [hdecl] at h
    exact h

/-- The parameters of a type alias of the program are drawn fresh by the generator, and the names
    of the alias, its parameters and the type constructors of its body are ones the checker accepts
    as user names. -/
theorem StepSetup.alias_paramsReach {P : Program} {done : List (List Decl)}
    {C C' : LContext CoreLParams} {s : GenState} {ts : TypeSynonym} {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.type (.syn ts) md] C C' s) :
    ts.typeArgs ∈ SPMF.support
      (DatatypeGen.genFreshNames (G := SPMF) s.reserved ts.typeArgs.length) ∧
      aliasNamesAllowed ts = true := by
  have hmem : Decl.type (.syn ts) md ∈ P.decls :=
    hs.mem_program (List.mem_append_right _ (List.mem_singleton_self _))
  have hmd : md = .empty := hs.scope.program.declMetadataEmpty _ hmem
  subst hmd
  have hag := hs.agrees
  obtain ⟨hwf, hresolved⟩ := declsWellTyped_syn_wf hs.typed
  have hin : ∀ p ∈ ts.typeArgs, p ∈ declInnerNames (Decl.type (.syn ts) .empty) := fun p hp => hp
  have halpha : ∀ p ∈ ts.typeArgs, NameInAlphabet p := fun p hp =>
    hs.scope.program.namesInAlphabet.2.1 _ hmem p (hin p hp)
  have hfresh : ∀ p ∈ ts.typeArgs, p ∉ s.reserved := by
    intro p hp hres
    obtain ⟨h1, h2, -⟩ := hs.innerNames_fresh p (hin p hp)
    rcases hag.reserved p hres with h | h
    · exact h1 h
    · exact h2 h
  refine ⟨genFreshNames_complete ts.typeArgs s.reserved hwf.typeArgs_nodup
    (fun p hp => (halpha p hp).1) hfresh, ?_⟩
  unfold aliasNamesAllowed
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun p hp => (halpha p hp).2, ?_⟩
  obtain ⟨hb, htc⟩ := hag.pool_allowed hs.doneNames_allowed
  exact mtyAllTyConsNames_of_wellKinded (hag.vocabOk hs.stored_datatypes) hb htc
    (fun ref n hn => by
      rw [hag.ctx.knownTypes]
      exact hresolved.wellKinded ref n hn)

/-- The body of a type alias of the program is reached by the generator of types that mention no
    datatype, over the base types and the applied type constructors of the state and the
    parameters of the alias, at every large enough depth. -/
theorem StepSetup.alias_bodyReach {P : Program} {done : List (List Decl)}
    {C C' : LContext CoreLParams} {s : GenState} {ts : TypeSynonym} {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.type (.syn ts) md] C C' s) :
    Eventually fun d => ts.type ∈ SPMF.support
      (genNonRecursiveArgTy (G := SPMF) s.baseTypes s.tyCons ts.typeArgs d) := by
  have hmem : Decl.type (.syn ts) md ∈ P.decls :=
    hs.mem_program (List.mem_append_right _ (List.mem_singleton_self _))
  have hmd : md = .empty := hs.scope.program.declMetadataEmpty _ hmem
  subst hmd
  have hag := hs.agrees
  obtain ⟨hwf, hresolved⟩ := declsWellTyped_syn_wf hs.typed
  have hwk : ArgsWellKinded s.C [] ts.type := by
    intro ref n hn
    left
    rw [hag.ctx.knownTypes]
    exact hresolved.wellKinded ref n hn
  obtain ⟨hbv1, hdt⟩ := hs.bitvec_facts
  have hbv : BitvecWidthOnly ts.type := by
    refine bitvecWidthOnly_of hbv1 hdt (fun d hd => absurd hd List.not_mem_nil) ts.type ?_ hwk
    exact hs.scope.program.noBitvecApplied.1 _ hmem ts.type
      (by simp only [declSignatureTys, List.mem_singleton])
  have hno := hs.scope.types.aliasBodyNoDatatype ts .empty hmem
  exact genNonRecursiveArgTy_eventually_of_datatypePool hs.pool_ne_arrow
    (hag.vocabOk hs.stored_datatypes) ts.typeArgs ts.type
    (fun v hv => (hwf.fvs_eq v).mp hv) hwk hbv (hs.dtCons_not_ref hno)

/-- Adding a type alias to the state records it in the type scope and reserves its name. -/
theorem stateAgrees_aliasStep {done : List (List Decl)} {C : LContext CoreLParams} {s : GenState}
    {ts : TypeSynonym} (hag : StateAgrees (famOf elim) done C s) :
    StateAgrees (famOf elim) (done ++ [[.type (.syn ts) .empty]]) C
      { s with
        Γ := { s.Γ with aliases :=
          { typeArgs := ts.typeArgs, name := ts.name, type := ts.type } :: s.Γ.aliases }
        reserved := ts.name :: s.reserved } := by
  have hflat := flatten_append_singleton done [Decl.type (.syn ts) .empty]
  have hfuncs : (done.flatten ++ [Decl.type (.syn ts) .empty]).flatMap declFuncs =
      done.flatten.flatMap declFuncs := by
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      declFuncs]
  have hmemT : ∀ {td : TypeDecl} {md : MetaData Expression},
      Decl.type td md ∈ done.flatten ++ [Decl.type (.syn ts) .empty] ↔
        Decl.type td md ∈ done.flatten ∨ (td = .syn ts ∧ md = .empty) := by
    intro td md
    simp only [List.mem_append, List.mem_singleton, Decl.type.injEq]
  have hmemCon : ∀ {tc : TypeConstructor} {md : MetaData Expression},
      Decl.type (.con tc) md ∈ done.flatten ++ [Decl.type (.syn ts) .empty] ↔
        Decl.type (.con tc) md ∈ done.flatten := by
    intro tc md
    simp only [hmemT, reduceCtorEq, false_and, or_false]
  have hmemData : ∀ {block : MutualDatatype Unit} {md : MetaData Expression},
      Decl.type (.data block) md ∈ done.flatten ++ [Decl.type (.syn ts) .empty] ↔
        Decl.type (.data block) md ∈ done.flatten := by
    intro block md
    simp only [hmemT, reduceCtorEq, false_and, or_false]
  refine
    { ctx := hag.ctx
      reserved := ?_
      aliases := ?_
      baseTypes := ?_
      tyCons := ?_
      dtCons := ?_
      vocab := hag.vocab
      octx := ?_
      pctx := ?_
      derivedPctx := ?_
      procs := ?_ }
  · rw [hflat]
    refine reserved_extend (d := Decl.type (.syn ts) .empty) hag.reserved ?_
    simp only [Decl.names, TypeDecl.names, List.map_cons, List.map_nil, List.mem_singleton]
  · have h := hag.aliases
    simp only [aliasesOf, hflat] at h ⊢
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [h]
  · intro n
    change n ∈ s.baseTypes ↔ _
    rw [hag.baseTypes n, hflat]
    simp only [hmemCon]
  · intro kc
    change kc ∈ s.tyCons ↔ _
    rw [hag.tyCons kc, hflat]
    simp only [hmemCon]
  · intro kc
    change kc ∈ s.dtCons ↔ _
    rw [hag.dtCons kc, hflat]
    simp only [hmemData]
  · intro q
    change q ∈ s.octx.ops ↔ _
    rw [hag.octx q, hflat, hfuncs]
    simp only [hmemData]
  · intro q
    change q ∈ s.pctx ↔ _
    rw [hag.pctx q, hflat, hfuncs]
    simp only [hmemData]
  · intro q
    change q ∈ s.derivedPctx ↔ _
    rw [hag.derivedPctx q, hflat]
    simp only [hmemData]
  · intro sig
    change sig ∈ s.procs ↔ _
    rw [hag.procs sig, hflat]
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]

/-- A type alias declaration, typed and in the scope of the generator, is one step of the
    generator, and the state it reaches agrees with the context after it. -/
theorem traceStep_alias {P : Program} {done : List (List Decl)} {C C' : LContext CoreLParams}
    {s : GenState} {ts : TypeSynonym} {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.type (.syn ts) md] C C' s) :
    StepFrom (famOf elim) allBody maxPolyArity done [.type (.syn ts) md] C' s := by
  have hmem : Decl.type (.syn ts) md ∈ P.decls :=
    hs.mem_program (List.mem_append_right _ (List.mem_singleton_self _))
  have hmd : md = .empty := hs.scope.program.declMetadataEmpty _ hmem
  subst hmd
  obtain rfl := declsWellTyped_syn_inv hs.typed
  have hag := hs.agrees
  have hfo := hs.scope.types.aliasTypeArgsFirstOccurrence ts .empty hmem
  have hnameMem := mem_names_syn ts .empty
  obtain ⟨hnameAlpha, hnm⟩ := hs.fresh_name hmem hnameMem
  obtain ⟨hparams, hallowed⟩ := hs.alias_paramsReach
  refine ⟨_, ?_, stateAgrees_aliasStep hag⟩
  have h := extendAlias_eventually (fam := famOf elim) (allBody := allBody)
    (maxPolyArity := maxPolyArity) (s := s) (nm := ts.name)
    (tyParams := ts.typeArgs) (body := ts.type) hnm hnameAlpha.2 hparams
    hs.alias_bodyReach (by rw [← hfo]; exact hallowed)
  have hdecl : mkAliasDecl ts.name ts.type = Decl.type (.syn ts) .empty := by
    simp only [mkAliasDecl, ← hfo]
  rw [← hfo, hdecl] at h
  exact h

/-- Adding an abstract type to the typing context and to the state keeps them in agreement: the
    state records the name as a base type or an applied type constructor. -/
theorem stateAgrees_abstractStep {done : List (List Decl)} {C C' Cs : LContext CoreLParams}
    {s : GenState} {tc : TypeConstructor} (hag : StateAgrees (famOf elim) done C s)
    (hC : C.addKnownTypeWithError { name := tc.name, metadata := tc.numargs } default = .ok C')
    (hequiv : LookupEquiv Cs C') :
    StateAgrees (famOf elim) (done ++ [[.type (.con tc) .empty]]) C'
      (s.addAbstract tc.name tc.numargs Cs) := by
  have hflat := flatten_append_singleton done [Decl.type (.con tc) .empty]
  have hfuncs : (done.flatten ++ [Decl.type (.con tc) .empty]).flatMap declFuncs =
      done.flatten.flatMap declFuncs := by
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      declFuncs]
  have hmemData : ∀ {block : MutualDatatype Unit} {md : MetaData Expression},
      Decl.type (.data block) md ∈ done.flatten ++ [Decl.type (.con tc) .empty] ↔
        Decl.type (.data block) md ∈ done.flatten := by
    intro block md
    simp only [List.mem_append, List.mem_singleton, Decl.type.injEq, reduceCtorEq, false_and,
      or_false]
  have hmemCon : ∀ {tc' : TypeConstructor} {md : MetaData Expression},
      Decl.type (.con tc') md ∈ done.flatten ++ [Decl.type (.con tc) .empty] ↔
        Decl.type (.con tc') md ∈ done.flatten ∨ (tc' = tc ∧ md = .empty) := by
    intro tc' md
    simp only [List.mem_append, List.mem_singleton, Decl.type.injEq, TypeDecl.con.injEq]
  have hfn : ∀ n, n ∈ C'.functions ↔ n ∈ C.functions := by
    intro n
    rw [addKnownTypeWithError_functions_eq _ _ _ _ hC]
  refine
    { ctx := hequiv
      reserved := ?_
      aliases := ?_
      baseTypes := ?_
      tyCons := ?_
      dtCons := ?_
      vocab := ?_
      octx := ?_
      pctx := ?_
      derivedPctx := ?_
      procs := ?_ }
  · rw [hflat]
    refine reserved_extend (d := Decl.type (.con tc) .empty) hag.reserved ?_
    simp only [Decl.names, TypeDecl.names, List.map_cons, List.map_nil, List.mem_singleton]
  · change s.Γ = _
    rw [hag.aliases]
    simp only [aliasesOf, hflat, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.append_nil]
  · intro n
    change n ∈ (if tc.numargs = 0 then tc.name :: s.baseTypes else s.baseTypes) ↔ _
    rw [hflat]
    simp only [hmemCon]
    by_cases h0 : tc.numargs = 0
    · simp only [h0, if_true, List.mem_cons, hag.baseTypes n]
      constructor
      · rintro (rfl | h)
        · exact Or.inr ⟨tc, .empty, Or.inr ⟨rfl, rfl⟩, rfl, h0⟩
        · rcases h with h | ⟨tc', md, hmem, hn, hz⟩
          · exact Or.inl h
          · exact Or.inr ⟨tc', md, Or.inl hmem, hn, hz⟩
      · rintro (h | ⟨tc', md, hmem | ⟨rfl, rfl⟩, hn, hz⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨tc', md, hmem, hn, hz⟩)
        · exact Or.inl hn.symm
    · simp only [h0, if_false, hag.baseTypes n]
      constructor
      · rintro (h | ⟨tc', md, hmem, hn, hz⟩)
        · exact Or.inl h
        · exact Or.inr ⟨tc', md, Or.inl hmem, hn, hz⟩
      · rintro (h | ⟨tc', md, hmem | ⟨rfl, rfl⟩, hn, hz⟩)
        · exact Or.inl h
        · exact Or.inr ⟨tc', md, hmem, hn, hz⟩
        · exact absurd hz h0
  · intro kc
    change kc ∈ (if tc.numargs = 0 then s.tyCons else (tc.name, tc.numargs) :: s.tyCons) ↔ _
    rw [hflat]
    simp only [hmemCon]
    by_cases h0 : tc.numargs = 0
    · simp only [h0, if_true, hag.tyCons kc]
      constructor
      · rintro (h | ⟨tc', md, hmem, hn, hz⟩)
        · exact Or.inl h
        · exact Or.inr ⟨tc', md, Or.inl hmem, hn, hz⟩
      · rintro (h | ⟨tc', md, hmem | ⟨rfl, rfl⟩, hn, hz⟩)
        · exact Or.inl h
        · exact Or.inr ⟨tc', md, hmem, hn, hz⟩
        · exact absurd h0 hz
    · simp only [h0, if_false, List.mem_cons, hag.tyCons kc]
      constructor
      · rintro (rfl | h)
        · exact Or.inr ⟨tc, .empty, Or.inr ⟨rfl, rfl⟩, rfl, h0⟩
        · rcases h with h | ⟨tc', md, hmem, hn, hz⟩
          · exact Or.inl h
          · exact Or.inr ⟨tc', md, Or.inl hmem, hn, hz⟩
      · rintro (h | ⟨tc', md, hmem | ⟨rfl, rfl⟩, hn, hz⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨tc', md, hmem, hn, hz⟩)
        · exact Or.inl hn.symm
  · intro kc
    change kc ∈ s.dtCons ↔ _
    rw [hag.dtCons kc, hflat]
    simp only [hmemData]
  · obtain ⟨hv0, hvn, hva⟩ := hag.vocab
    refine ⟨?_, ?_, KnownTypesExtends.of_addKnownTypeWithError _ _ _ _ hC _ _ hva⟩
    · intro k hk
      change k ∈ (if tc.numargs = 0 then tc.name :: s.baseTypes else s.baseTypes) ∨ _
      rcases addKnownTypeWithError_knownTypes_inv hC hk with hold | ⟨rfl, hz⟩
      · rcases hv0 k hold with h | h
        · refine Or.inl ?_
          split
          · exact List.mem_cons_of_mem _ h
          · exact h
        · exact Or.inr h
      · refine Or.inl ?_
        have hz' : tc.numargs = 0 := hz
        rw [if_pos hz']
        exact List.mem_cons_self ..
    · intro k n hk hn harrow hbv
      change (k, n) ∈ (if tc.numargs = 0 then s.tyCons else (tc.name, tc.numargs) :: s.tyCons) ∨ _
      rcases addKnownTypeWithError_knownTypes_inv hC hk with hold | ⟨rfl, rfl⟩
      · rcases hvn k n hold hn harrow hbv with h | h
        · refine Or.inl ?_
          split
          · exact h
          · exact List.mem_cons_of_mem _ h
        · exact Or.inr h
      · refine Or.inl ?_
        have hn' : tc.numargs ≠ 0 := hn
        rw [if_neg hn']
        exact List.mem_cons_self ..
  · intro q
    change q ∈ s.octx.ops ↔ _
    rw [hag.octx q, hflat, hfuncs]
    simp only [hmemData]
  · intro q
    change q ∈ s.pctx ↔ _
    rw [hag.pctx q, hflat, hfuncs]
    simp only [hmemData]
  · intro q
    change q ∈ s.derivedPctx ↔ _
    rw [hag.derivedPctx q, hflat]
    simp only [hmemData]
  · intro sig
    change sig ∈ s.procs ↔ _
    rw [hag.procs sig, hflat]
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]

/-- An abstract type declaration, typed and in the scope of the generator, is one step of the
    generator, and the state it reaches agrees with the context after it. -/
theorem traceStep_abstract {P : Program} {done : List (List Decl)} {C C' : LContext CoreLParams}
    {s : GenState} {tc : TypeConstructor} {md : MetaData Expression}
    (hs : StepSetup elim allBody maxPolyArity P done [.type (.con tc) md] C C' s) :
    StepFrom (famOf elim) allBody maxPolyArity done [.type (.con tc) md] C' s := by
  have hmem : Decl.type (.con tc) md ∈ P.decls :=
    hs.mem_program (List.mem_append_right _ (List.mem_singleton_self _))
  have hmd : md = .empty := hs.scope.program.declMetadataEmpty _ hmem
  subst hmd
  have hC := declsWellTyped_con_inv hs.typed
  have hag := hs.agrees
  have hshape := hs.scope.types.abstractTypeShape tc .empty hmem
  obtain ⟨Cs, hCs, hequiv⟩ := LookupEquiv.addKnownTypeWithError hag.ctx hC
  have hnameMem := mem_names_con tc .empty
  obtain ⟨hnameAlpha, hnm⟩ := hs.fresh_name hmem hnameMem
  refine ⟨s.addAbstract tc.name tc.numargs Cs, ?_, stateAgrees_abstractStep hag hC hequiv⟩
  rw [hshape]
  exact extendAbstract_eventually hnm hnameAlpha.2 hCs

/-! ### Walking the steps -/

/-- One step of the walk: any step group that follows the steps `done` is one step of the
    generator. The group is a `distinct` group with its constants, or a single declaration of one
    of the seven other kinds. -/
theorem traceStep_of_stepGroup {P : Program} {done : List (List Decl)}
    {C C' : LContext CoreLParams} {s : GenState} {g : List Decl}
    (hg : StepGroup g) (hs : StepSetup elim allBody maxPolyArity P done g C C' s) :
    StepFrom (famOf elim) allBody maxPolyArity done g C' s := by
  rcases hg with ⟨d, rfl, hnotDistinct⟩ | ⟨τ, cs, nm, rfl⟩
  · have hdmem : d ∈ P.decls :=
      hs.mem_program (List.mem_append_right _ (List.mem_singleton_self _))
    rcases d with ⟨td, md⟩ | ⟨a, md⟩ | ⟨l, md⟩ | ⟨n, es, md⟩ | ⟨p, md⟩ | ⟨f, md⟩ | ⟨fs, md⟩
    · rcases td with tc | ts | block
      · exact traceStep_abstract hs
      · exact traceStep_alias hs
      · exact traceStep_datatype hs
    · exact traceStep_axiom hs
    · exact absurd hdmem (hs.scope.program.noLemmas l md)
    · exact absurd rfl (hnotDistinct n es md)
    · exact traceStep_procedure hs
    · exact traceStep_function hs
    · exact traceStep_recFuncBlock hs
  · exact traceStep_distinct hs

/-- **The walk.** For a program in the generator's scope that calls no eliminator unless `elim`,
    and an arity cap that admits every polymorphic function it uses, the step groups `gs` after
    `done`, from a state that agrees with the context after `done`, are the declarations of a trace
    with `TraceReach (famOf elim) allBody maxPolyArity`. -/
theorem exists_traceReach_aux {P : Program} (hkinds : ∀ k, (programNamesOfKind P k).Nodup)
    (hnames : ProgramNamesWF programContext P) (hscope : InGeneratorScopeAt allBody P)
    (helim : elim = true ∨ NoElimCalls P) (harity : PolyArityOk P maxPolyArity) :
    ∀ (gs done : List (List Decl)) (C C'' : LContext CoreLParams) (s : GenState),
      (∀ g ∈ gs, StepGroup g) → P.decls = done.flatten ++ gs.flatten →
      StateAgrees (famOf elim) done C s →
      DeclsWellTyped P programContext [] done.flatten C →
      DeclsWellTyped P C [] gs.flatten C'' →
      ∃ steps : List (List Decl × GenState),
        TraceReach (famOf elim) allBody maxPolyArity s steps ∧ (steps.map Prod.fst).flatten =
            gs.flatten
  | [], _, _, _, s, _, _, _, _, _ => ⟨[], trivial, rfl⟩
  | g :: gs, done, C, C'', s, hgroups, hdecls, hagrees, hpre, htyped => by
    simp only [List.flatten_cons] at htyped hdecls ⊢
    obtain ⟨C₁, hgty, hrestty⟩ := DeclsWellTyped.append_inv htyped
    have hsetup : StepSetup elim allBody maxPolyArity P done g C C₁ s :=
      { agrees := hagrees, preTyped := hpre, typed := hgty
        afterTyped := ⟨gs.flatten, C'', by rw [hdecls]; simp only [List.append_assoc], hrestty⟩
        kindsNodup := hkinds, programNames := hnames, scope := hscope, elimOk := helim
        arity := harity }
    obtain ⟨s', hreach, hagrees'⟩ :=
      traceStep_of_stepGroup (hgroups g (List.mem_cons_self ..)) hsetup
    have hflat := flatten_append_singleton done g
    have hpre' : DeclsWellTyped P programContext [] (done ++ [g]).flatten C₁ := by
      rw [hflat]
      exact DeclsWellTyped.append hpre hgty
    have hdecls' : P.decls = (done ++ [g]).flatten ++ gs.flatten := by
      rw [hflat, List.append_assoc]
      exact hdecls
    obtain ⟨steps, htrace, hsteps⟩ :=
      exists_traceReach_aux hkinds hnames hscope helim harity gs (done ++ [g]) C₁ C'' s'
        (fun g' hg' => hgroups g' (List.mem_cons_of_mem _ hg')) hdecls' hagrees'
        hpre' hrestty
    refine ⟨(g, s') :: steps, ⟨hreach, htrace⟩, ?_⟩
    simp only [List.map_cons, List.flatten_cons, hsteps]

/-- A well-typed program with well-formed names in the generator's scope, calling no eliminator
    unless `elim`, is the declarations of a trace from `initState` with
    `TraceReach (famOf elim) allBody maxPolyArity`, for every arity cap that admits every
    polymorphic function the program uses. -/
theorem exists_traceReach_of_inGeneratorScope (P : Program)
    (hwt : ProgramWellTyped programContext [] P)
    (hnames : ProgramNamesWF programContext P)
    (hscope : InGeneratorScopeAt allBody P) (helim : elim = true ∨ NoElimCalls P)
    (harity : PolyArityOk P maxPolyArity) :
    ∃ steps : List (List Decl × GenState),
      TraceReach (famOf elim) allBody maxPolyArity initState steps ∧
        (steps.map Prod.fst).flatten = P.decls := by
  obtain ⟨hkinds, C'', hdt⟩ := hwt
  obtain ⟨gs, hgs, hgroups⟩ := exists_stepGroups P hscope.types
  have hdecls : P.decls = ([] : List (List Decl)).flatten ++ gs.flatten := by
    simp only [List.flatten_nil, List.nil_append]
    exact hgs.symm
  have hdt' : DeclsWellTyped P programContext [] gs.flatten C'' := by
    rw [hgs]
    exact hdt
  obtain ⟨steps, htrace, hsteps⟩ :=
    exists_traceReach_aux hkinds hnames hscope helim harity gs [] programContext C'' initState
      hgroups
      hdecls stateAgrees_initial (.nil _ _) hdt'
  exact ⟨steps, htrace, hsteps.trans hgs⟩

/-- Completeness at given flags: every well-typed program with well-formed names, inside the
    generator's scope at `allBodyPolyOps = allBody` and calling no eliminator unless `elim` holds,
    is reachable by `genProgram`, at every arity cap from `polyArityBound P` on, for some number of
    declaration steps and some bounds with `derivedFamilies = { elim := elim }`,
    `allBodyPolyOps = allBody` and that cap. -/
private theorem genProgram_complete_flags (P : Program)
    (hwt : ProgramWellTyped programContext [] P)
    (hnames : ProgramNamesWF programContext P)
    (hscope : InGeneratorScopeAt allBody P) (helim : elim = true ∨ NoElimCalls P) :
    ∀ maxPolyArity ≥ polyArityBound P, ∃ numDecls b, b.derivedFamilies = { elim := elim } ∧
      b.allBodyPolyOps = allBody ∧ b.maxPolyArity = maxPolyArity ∧
      P ∈ SPMF.support (genProgram (G := SPMF) numDecls b) := by
  intro maxPolyArity hk
  obtain ⟨steps, htrace, hdecls⟩ := exists_traceReach_of_inGeneratorScope P hwt hnames hscope
    helim ((polyArityOk_polyArityBound P).mono hk)
  obtain ⟨b, hfam, hbody, harity, hb⟩ :=
    genProgram_complete_eventually (famOf elim) allBody maxPolyArity steps htrace
  rw [hdecls] at hb
  have hP : P = { decls := P.decls } := by
    have hunset := hscope.program.prefixesUnset
    obtain ⟨decls, prefixes⟩ := P
    simp only at hunset ⊢
    rw [hunset]
  rw [hP]
  exact ⟨steps.length, b, hfam, hbody, harity, hb⟩

/-- **End-to-end completeness of the generator.** Every well-typed program with well-formed
    declared names, inside the generator's scope with `allBodyPolyOps` on, is reachable by
    `genProgram`, at every arity cap from `polyArityBound P` on, for some number of declaration
    steps and some bounds that offer every derived function, eliminators included, turn
    `allBodyPolyOps` on and use that cap. -/
theorem genProgram_complete (P : Program)
    (hwt : ProgramWellTyped programContext [] P)
    (hnames : ProgramNamesWF programContext P)
    (hscope : InGeneratorScopeAt true P) :
    ∀ maxPolyArity ≥ polyArityBound P, ∃ numDecls b, b.derivedFamilies = { elim := true } ∧
      b.allBodyPolyOps = true ∧ b.maxPolyArity = maxPolyArity ∧
      P ∈ SPMF.support (genProgram (G := SPMF) numDecls b) :=
  genProgram_complete_flags P hwt hnames hscope (Or.inl rfl)

/-- Completeness at the default flags of `Bounds`: every well-typed program with well-formed
    declared names, inside the generator's scope with `allBodyPolyOps` off and calling no
    eliminator of its datatypes, is reachable by `genProgram`, at every arity cap from
    `polyArityBound P` on, for some number of declaration steps and some bounds with the default
    `derivedFamilies` and `allBodyPolyOps` and that cap. -/
theorem genProgram_complete_default (P : Program)
    (hwt : ProgramWellTyped programContext [] P)
    (hnames : ProgramNamesWF programContext P)
    (hscope : InGeneratorScope P) (hnoElim : NoElimCalls P) :
    ∀ maxPolyArity ≥ polyArityBound P, ∃ numDecls b, b.derivedFamilies = {} ∧
      b.allBodyPolyOps = false ∧ b.maxPolyArity = maxPolyArity ∧
      P ∈ SPMF.support (genProgram (G := SPMF) numDecls b) :=
  genProgram_complete_flags (elim := false) P hwt hnames hscope (Or.inr hnoElim)

end ProgramGen
