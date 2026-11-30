import StrataGenerators.StmtHasTypeAGen
import StrataGenerators.CmdHasTypeAGenSound
import Strata.Languages.Core.Procedure

open Lambda LExpr RandomChoice Core Imperative TypeSpec
open StrataGenerators.Stmt StrataGenerators.Function StrataGenerators.AnnotFacts

/-!
# The type variables of the annotations in a generated body

`ProcWellTyped.annotTyVarsBound` asks that every type variable of the declared types of the
locals, of the type arguments of the calls and of the annotations of every expression of a body
use only the type parameters of the procedure. `genStmtChain` builds the body over the type
parameters `tvars` of the procedure, over the operators and polymorphic schemes that mention only
those parameters. This file shows, by recursion on the generated statements, that all of these
type variables are in `tvars`. The recursion carries three facts. Every type in the scope has its
type variables in `tvars`, every callable procedure mentions only its own type parameters in its
blocks, and the operators and the schemes the expressions draw on are over `tvars`.
-/

namespace StrataGenerators.Procedure

variable {octx : OpCtx} {tvars : List TyIdentifier} {pctx : PolyOpCtx}
  {immutableVars : List (Identifier Unit)} {maxStmtSeqLen : Nat}

-- ── Types over bounded type variables ────────────────────────────────────

/-- The operators of `octx` are over `tvars`, and the polymorphic schemes of `pctx` are closed. -/
structure OpsScoped (tvars : List TyIdentifier) (octx : OpCtx) (pctx : PolyOpCtx) : Prop where
  /-- Every operator type has its type variables in `tvars`. -/
  ops : ∀ p ∈ octx.ops, ∀ v ∈ LMonoTy.freeVars p.2, v ∈ tvars
  /-- Every scheme names no type variable outside its parameters. -/
  polys : ∀ nm bvs body, (nm, LTy.forAll bvs body) ∈ pctx → ∀ v ∈ LMonoTy.freeVars body, v ∈ bvs

/-- A scope whose types are over `tvars`, with operators and schemes over `tvars`, reads
    expressions whose annotation type variables are in `tvars`. -/
theorem exprScoped_of_ctx {ctx : VarCtx} (hs : OpsScoped tvars octx pctx)
    (hctx : ∀ ty ∈ ctx.values, tyVarsWithin tvars ty = true) :
    StrataGenerators.AnnotFacts.ExprScopedCtx tvars ctx.toFVarCtx octx pctx where
  fvars := by
    intro p hp v hv
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    refine mem_of_tyVarsWithin (hctx q.2 ?_) hv
    rw [Map.values_eq_map_snd]
    exact List.mem_map_of_mem hq
  ops := hs.ops
  polys := hs.polys

/-- Instantiating the types of a block over the callee's type parameters by values within `tvars`
    gives types within `tvars`. -/
theorem substSig_values_tyVarsWithin (typeArgs : List TyIdentifier) (σvals : List LMonoTy)
    (hlen : typeArgs.length ≤ σvals.length) (hσ : ∀ t ∈ σvals, tyVarsWithin tvars t = true)
    (block : @LMonoTySignature Unit)
    (hblock : ∀ ty ∈ block.values, ∀ v ∈ ty.freeVars, v ∈ typeArgs) :
    ∀ ty ∈ (substSig (typeArgs.zip σvals) block).values, tyVarsWithin tvars ty = true := by
  intro ty hty
  rw [substSig_values, List.mem_map] at hty
  obtain ⟨ty0, hty0, rfl⟩ := hty
  exact subst_zip_tyVarsWithin typeArgs σvals hlen hσ ty0 (hblock ty0 hty0)

/-- A call that instantiates the callee's type parameters by values within `tvars` stores type
    arguments within `tvars`. -/
theorem callTyArgs_tyVarsWithin (typeArgs : List TyIdentifier) (σvals : List LMonoTy)
    (hlen : typeArgs.length ≤ σvals.length) (hσ : ∀ t ∈ σvals, tyVarsWithin tvars t = true) :
    ∀ lty ∈ (callTyArgs typeArgs (typeArgs.zip σvals)).getD [],
      tyVarsWithin tvars lty.toMonoTypeUnsafe = true := by
  intro lty hlty
  simp only [callTyArgs, Option.getD_some, List.mem_map] at hlty
  obtain ⟨a, ha, rfl⟩ := hlty
  have hvars : ∀ v ∈ (LMonoTy.ftvar a).freeVars, v ∈ typeArgs := by
    intro v hv
    simp only [LMonoTy.freeVars, List.mem_singleton] at hv
    exact hv ▸ ha
  exact subst_zip_tyVarsWithin typeArgs σvals hlen hσ (.ftvar a) hvars

-- ── Statement lists whose declarations stay within `tvars` ───────────────

/-- What a collector gathers from a concatenation of statement lists is what it gathers from
    each. -/
theorem stmtsCollect_append_gen {β : Type} (fe : Expression.Expr → List β)
    (ft : LMonoTy → List β) (xs ys : List Statement) :
    stmtsCollect fe ft (xs ++ ys) = stmtsCollect fe ft xs ++ stmtsCollect fe ft ys := by
  induction xs with
  | nil => simp only [List.nil_append, stmtsCollect_nil]
  | cons s rest ih => simp only [List.cons_append, stmtsCollect_cons, ih, List.append_assoc]

/-- Every type variable that the declared types, the stored type arguments and the expression
    annotations of the statements `ss` mention is in `tvars`. -/
def StmtsTyVarsWithin (tvars : List TyIdentifier) (ss : List Statement) : Prop :=
  ∀ v ∈ stmtsCollect annotTyVars LMonoTy.freeVars ss, v ∈ tvars

/-- A generated group mentions only type variables of `tvars`, and it leaves a scope whose types
    have their type variables in `tvars`. -/
def DeclsWithin (tvars : List TyIdentifier) (stmts : List Statement) (outCtx : VarCtx) : Prop :=
  StmtsTyVarsWithin tvars stmts ∧ ∀ ty ∈ outCtx.values, tyVarsWithin tvars ty = true

/-- The empty statement list mentions nothing. -/
theorem StmtsTyVarsWithin.nil : StmtsTyVarsWithin tvars [] := by
  intro v hv
  simp only [stmtsCollect_nil, List.not_mem_nil] at hv

/-- A concatenation of statement lists mentions only type variables of `tvars` when each part
    does. -/
theorem StmtsTyVarsWithin.append {xs ys : List Statement} (hx : StmtsTyVarsWithin tvars xs)
    (hy : StmtsTyVarsWithin tvars ys) : StmtsTyVarsWithin tvars (xs ++ ys) := by
  intro v hv
  rw [stmtsCollect_append_gen, List.mem_append] at hv
  rcases hv with h | h
  · exact hx v h
  · exact hy v h

/-- A command statement mentions only type variables of `tvars` when its command does. -/
theorem StmtsTyVarsWithin.cmd {c : Command}
    (h : ∀ v ∈ cmdCollect annotTyVars LMonoTy.freeVars c, v ∈ tvars) :
    StmtsTyVarsWithin tvars [Stmt.cmd c] := by
  intro v hv
  simp only [stmtsCollect_cons, stmtCollect_cmd, stmtsCollect_nil, List.append_nil] at hv
  exact h v hv

/-- A block mentions only type variables of `tvars` when its body does. -/
theorem StmtsTyVarsWithin.block {l : String} {body : List Statement}
    {md : MetaData Expression} (h : StmtsTyVarsWithin tvars body) :
    StmtsTyVarsWithin tvars [Stmt.block l body md] := by
  intro v hv
  simp only [stmtsCollect_cons, stmtCollect_block, stmtsCollect_nil, List.append_nil] at hv
  exact h v hv

/-- A conditional mentions only type variables of `tvars` when its guard and both of its branches
    do. -/
theorem StmtsTyVarsWithin.ite {cond : ExprOrNondet Expression} {thenb elseb : List Statement}
    {md : MetaData Expression}
    (hc : ∀ e ∈ cond.toList, ∀ v ∈ annotTyVars e, v ∈ tvars)
    (ht : StmtsTyVarsWithin tvars thenb)
    (he : StmtsTyVarsWithin tvars elseb) :
    StmtsTyVarsWithin tvars [Stmt.ite cond thenb elseb md] := by
  intro v hv
  simp only [stmtsCollect_cons, stmtCollect_ite, stmtsCollect_nil, List.append_nil,
    List.mem_append, List.mem_flatMap] at hv
  rcases hv with ⟨e, he', hve⟩ | h | h
  · exact hc e he' v hve
  · exact ht v h
  · exact he v h

/-- A loop mentions only type variables of `tvars` when its guard, measure, invariants and body
    do. -/
theorem StmtsTyVarsWithin.loop {guard : ExprOrNondet Expression} {measure : Option Expression.Expr}
    {invs : List (String × Expression.Expr)} {body : List Statement} {md : MetaData Expression}
    (hg : ∀ e ∈ guard.toList, ∀ v ∈ annotTyVars e, v ∈ tvars)
    (hm : ∀ e ∈ measure.toList, ∀ v ∈ annotTyVars e, v ∈ tvars)
    (hi : ∀ p ∈ invs, ∀ v ∈ annotTyVars p.2, v ∈ tvars)
    (h : StmtsTyVarsWithin tvars body) :
    StmtsTyVarsWithin tvars [Stmt.loop guard measure invs body md] := by
  intro v hv
  simp only [stmtsCollect_cons, stmtCollect_loop, stmtsCollect_nil, List.append_nil,
    List.mem_append, List.mem_flatMap, Statement.loopExprs] at hv
  rcases hv with ⟨e, he, hve⟩ | h'
  · rcases he with (he | he) | he
    · exact hg e he v hve
    · exact hm e he v hve
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      exact hi p hp v hve
  · exact h v h'

/-- An `exit` mentions nothing. -/
theorem StmtsTyVarsWithin.exit {l : String} {md : MetaData Expression} :
    StmtsTyVarsWithin tvars [Stmt.exit l md] := by
  intro v hv
  simp only [stmtsCollect_cons, stmtCollect, stmtOwnCollect, stmtsCollect_nil, List.append_nil,
    List.not_mem_nil] at hv

/-- A type declaration mentions nothing. -/
theorem StmtsTyVarsWithin.typeDecl {tc : TypeConstructor} {md : MetaData Expression} :
    StmtsTyVarsWithin tvars [Stmt.typeDecl tc md] := by
  intro v hv
  simp only [stmtsCollect_cons, stmtCollect, stmtOwnCollect, stmtsCollect_nil, List.append_nil,
    List.not_mem_nil] at hv

/-- A command of the core language, other than a call, mentions only type variables of `tvars`
    when its declared types and its expressions do. -/
theorem cmdCollect_cmd_within (c : Cmd Expression)
    (hty : ∀ ty ∈ Cmd.initTypes c, ∀ v ∈ ty.toMonoTypeUnsafe.freeVars, v ∈ tvars)
    (hex : ∀ e ∈ c.readExprs, ∀ v ∈ annotTyVars e, v ∈ tvars) :
    ∀ v ∈ cmdCollect annotTyVars LMonoTy.freeVars (CmdExt.cmd c), v ∈ tvars := by
  intro v hv
  simp only [cmdCollect, CmdExt.initTypes, Statement.cmdTyArgs, Statement.cmdExprs,
    List.flatMap_nil, List.append_nil, List.mem_append, List.mem_flatMap] at hv
  rcases hv with ⟨ty, hty', hv⟩ | ⟨e, he, hv⟩
  · exact hty ty hty' v hv
  · exact hex e he v hv

/-- A call mentions only type variables of `tvars` when its type arguments and its input
    expressions do. -/
theorem StmtsTyVarsWithin.call {pname : String} {tyArgs : Option (List LTy)}
    {args : List (CallArg Expression)} {md : MetaData Expression}
    (h : ∀ lty ∈ tyArgs.getD [], tyVarsWithin tvars lty.toMonoTypeUnsafe = true)
    (hargs : ∀ e ∈ CallArg.getInputExprs args, ∀ v ∈ annotTyVars e, v ∈ tvars) :
    StmtsTyVarsWithin tvars [Statement.call pname tyArgs args md] := by
  refine StmtsTyVarsWithin.cmd fun v hv => ?_
  simp only [cmdCollect, CmdExt.initTypes, Statement.cmdTyArgs, Statement.cmdExprs,
    List.flatMap_nil, List.nil_append, List.mem_append, List.mem_flatMap] at hv
  rcases hv with ⟨lty, hlty, hvl⟩ | ⟨e, he, hve⟩
  · exact mem_of_tyVarsWithin (h lty hlty) hvl
  · exact hargs e he v hve

/-- A chain of `init` statements mentions only type variables of `tvars` when each declared type
    does. -/
theorem initChain_tyVarsWithin (news : List (Identifier Unit × LMonoTy))
    (h : ∀ ty ∈ news.map Prod.snd, tyVarsWithin tvars ty = true) :
    StmtsTyVarsWithin tvars (initChain news) := by
  induction news with
  | nil => exact StmtsTyVarsWithin.nil
  | cons p rest ih =>
    have hp : tyVarsWithin tvars p.2 = true := h p.2 (List.mem_cons_self ..)
    have hrest : ∀ ty ∈ rest.map Prod.snd, tyVarsWithin tvars ty = true :=
      fun ty hty => h ty (List.mem_cons_of_mem _ hty)
    have hhead : StmtsTyVarsWithin tvars [Statement.init p.1 (.forAll [] p.2) .nondet default] := by
      refine StmtsTyVarsWithin.cmd (cmdCollect_cmd_within _ ?_ ?_)
      · intro ty hty v hv
        simp only [Cmd.initTypes, List.mem_singleton] at hty
        subst hty
        exact mem_of_tyVarsWithin hp hv
      · intro e he
        simp only [Cmd.readExprs, ExprOrNondet.toList, List.not_mem_nil] at he
    exact StmtsTyVarsWithin.append hhead (ih hrest)

-- ── The leaf generators ──────────────────────────────────────────────────

/-- A generated expression, drawn at a type over `tvars` in a scope over `tvars`, has its
    annotation type variables in `tvars`. -/
theorem annot_of_genLExpr {ctx : VarCtx} (hs : OpsScoped tvars octx pctx)
    (hctx : ∀ ty ∈ ctx.values, tyVarsWithin tvars ty = true) {d : Nat} {τ : LMonoTy}
    (hτ : tyVarsWithin tvars τ = true) {e : Expression.Expr}
    (he : e ∈ SPMF.support (genLExpr (G := SPMF) ctx.toFVarCtx octx pctx tvars [] d τ)) :
    ∀ v ∈ annotTyVars e, v ∈ tvars :=
  genLExpr_annotTyVars (exprScoped_of_ctx hs hctx) (fun _ hv => mem_of_tyVarsWithin hτ hv) he

/-- A writable variable of a scope over `tvars` has a type over `tvars`. -/
theorem tyVarsWithin_of_writable {ctx : VarCtx} {imm : List (Identifier Unit)}
    (hctx : ∀ ty ∈ ctx.values, tyVarsWithin tvars ty = true)
    {q : Identifier Unit × LMonoTy} (hq : List.Mem q (VarCtx.writable imm ctx)) :
    tyVarsWithin tvars q.2 = true := by
  refine hctx q.2 ?_
  rw [Map.values_eq_map_snd]
  exact List.mem_map_of_mem (List.mem_filter.mp hq).1

/-- The type `bool` has no type variable. -/
theorem tyVarsWithin_bool : tyVarsWithin tvars LMonoTy.bool = true := by
  simp [tyVarsWithin, LMonoTy.freeVars, LMonoTys.freeVars]

/-- The type `int` has no type variable. -/
theorem tyVarsWithin_int : tyVarsWithin tvars LMonoTy.int = true := by
  simp [tyVarsWithin, LMonoTy.freeVars, LMonoTys.freeVars]

/-- An expression that `knownOrTrue` keeps or replaces by `true` has annotation type variables in
    `tvars` when the original does. -/
theorem annot_knownOrTrue {kt : Lambda.KnownTypes} {e : LExpr'}
    (h : ∀ v ∈ annotTyVars e, v ∈ tvars) : ∀ v ∈ annotTyVars (knownOrTrue kt e), v ∈ tvars := by
  unfold knownOrTrue
  split
  · exact h
  · intro v hv
    simp [annotTyVars, exprAnnotTys] at hv

/-- A generated command mentions only type variables of `tvars`: the type of an `init` comes from
    `genLMonoTy tvars`, and each expression is drawn in a scope over `tvars`. -/
theorem genCmd_tyVars (hs : OpsScoped tvars octx pctx) (depth : Nat) (ctx : VarCtx)
    {avoid : List String} {kt : Lambda.KnownTypes}
    (hctx : ∀ ty ∈ ctx.values, tyVarsWithin tvars ty = true)
    (r : GenCmdResult)
    (hr : r ∈ SPMF.support
      (genCmd (G := SPMF) octx tvars immutableVars ctx depth pctx avoid kt)) :
    DeclsWithin tvars [Stmt.cmd (CmdExt.cmd r.cmd)] r.outCtx := by
  revert r; show IsSoundFor _ _; walk_genCmd
  all_goals refine And.intro (StmtsTyVarsWithin.cmd (cmdCollect_cmd_within _ ?_ ?_)) ?_
  all_goals (try split_ifs)
  all_goals first
    | exact hctx
    | (intro ty hty
       rcases mem_values_insert ctx _ _ hty with rfl | hold
       · exact tyVarsWithin_of_genLMonoTy ‹_ ∈ SPMF.support (genLMonoTy (G := SPMF) _ _)›
       · exact hctx ty hold)
    | (intro x hx
       simp only [Cmd.initTypes, Cmd.readExprs, ExprOrNondet.toList, List.mem_singleton,
         List.not_mem_nil] at hx
       first
         | (intro v hv
            subst hx
            exact mem_of_tyVarsWithin
              (tyVarsWithin_of_genLMonoTy ‹_ ∈ SPMF.support (genLMonoTy (G := SPMF) _ _)›) hv)
         | (subst hx
            first
              | exact annot_of_genLExpr hs hctx
                  (tyVarsWithin_of_genLMonoTy ‹_ ∈ SPMF.support (genLMonoTy (G := SPMF) _ _)›)
                  ‹_ ∈ SPMF.support (genLExpr (G := SPMF) _ _ _ _ _ _ _)›
              | exact annot_of_genLExpr hs hctx
                  (tyVarsWithin_of_writable hctx ‹List.Mem _ (VarCtx.writable _ _)›)
                  ‹_ ∈ SPMF.support (genLExpr (G := SPMF) _ _ _ _ _ _ _)›
              | exact annot_of_genLExpr hs hctx tyVarsWithin_bool
                  ‹_ ∈ SPMF.support (genLExpr (G := SPMF) _ _ _ _ _ _ _)›
              | exact annot_knownOrTrue (annot_of_genLExpr hs hctx tyVarsWithin_bool
                  ‹_ ∈ SPMF.support (genLExpr (G := SPMF) _ _ _ _ _ _ _)›))
         | skip)

/-- A call group declares only within `tvars`: its `init`s and its call use the callee's types
    instantiated at values within `tvars`. -/
theorem genCallTail_tyVars
  (hsc : OpsScoped tvars octx pctx) {C : LContext CoreLParams} {ctx : VarCtx} {d : Nat} {s :
ProcSig}
    {σvals : List LMonoTy} {T : @LMonoTySignature Unit}
    (hctx : ∀ ty ∈ ctx.values, tyVarsWithin tvars ty = true)
    (hsig : ∀ ty ∈ (s.M ++ s.I ++ s.O).values, ∀ v ∈ ty.freeVars, v ∈ s.typeArgs)
    (hlen : s.typeArgs.length ≤ σvals.length) (hσ : ∀ t ∈ σvals, tyVarsWithin tvars t = true)
    (hT : T.values = (substSig (s.typeArgs.zip σvals) s.O).values)
    (r : GenStmtResult)
    (hr : r ∈ SPMF.support
      (genCallTail (G := SPMF) octx tvars immutableVars C ctx d pctx s (s.typeArgs.zip σvals) T)) :
    DeclsWithin tvars r.stmts r.outCtx := by
  have hM : ∀ ty ∈ s.M.values, ∀ v ∈ ty.freeVars, v ∈ s.typeArgs := by
    intro ty hty
    have hmem : ty ∈ (s.M ++ s.I ++ s.O).values := by
      rw [lm_values_append, lm_values_append]
      exact List.mem_append_left _ (List.mem_append_left _ hty)
    exact hsig ty hmem
  have hI : ∀ ty ∈ s.I.values, ∀ v ∈ ty.freeVars, v ∈ s.typeArgs := by
    intro ty hty
    have hmem : ty ∈ (s.M ++ s.I ++ s.O).values := by
      rw [lm_values_append, lm_values_append]
      exact List.mem_append_left _ (List.mem_append_right _ hty)
    exact hsig ty hmem
  have hO : ∀ ty ∈ s.O.values, ∀ v ∈ ty.freeVars, v ∈ s.typeArgs := by
    intro ty hty
    have hmem : ty ∈ (s.M ++ s.I ++ s.O).values := by
      rw [lm_values_append, lm_values_append]
      exact List.mem_append_right _ hty
    exact hsig ty hmem
  have hMσ := substSig_values_tyVarsWithin s.typeArgs σvals hlen hσ s.M hM
  have hOσ := substSig_values_tyVarsWithin s.typeArgs σvals hlen hσ s.O hO
  have hIσ := substSig_values_tyVarsWithin s.typeArgs σvals hlen hσ s.I hI
  -- A filtered signature block's values are among the block's values.
  have hfilt : ∀ (L : @LMonoTySignature Unit) (p : Identifier Unit × LMonoTy → Bool)
      (v : LMonoTy), v ∈ (L.filter p).map Prod.snd → v ∈ L.values := by
    intro L p v hv
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
    rw [ListMap.values_eq_map_snd]
    exact List.mem_map_of_mem (List.mem_filter.mp hq).1
  obtain ⟨_, exprs, mask, hF₂, _, rfl⟩ := genCallTail_support hr
  have hnew : ∀ ty ∈ ((substSig (s.typeArgs.zip σvals) s.M).filter (needsInit ctx)
      ++ T.filter (needsInit ctx)).map Prod.snd, tyVarsWithin tvars ty = true := by
    intro ty hty
    rw [List.map_append] at hty
    rcases List.mem_append.mp hty with hin | hout
    · exact hMσ ty (hfilt _ _ ty hin)
    · have hmem := hfilt _ _ ty hout
      rw [hT] at hmem
      exact hOσ ty hmem
  have hargs : ∀ e ∈ CallArg.getInputExprs (mkArgs s.M T exprs mask), ∀ v ∈ annotTyVars e,
      v ∈ tvars := by
    intro e he v hv
    rw [getIn_mkArgs] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
      simp [annotTyVars, exprAnnotTys] at hv
    · obtain ⟨τ, hτ, hrel⟩ := forall₂_mem_left hF₂ e he
      exact annot_of_genLExpr hsc hctx (hIσ τ hτ) hrel v hv
  refine And.intro ?_ ?_
  · exact StmtsTyVarsWithin.append (initChain_tyVarsWithin _ hnew)
      (StmtsTyVarsWithin.call (callTyArgs_tyVarsWithin s.typeArgs σvals hlen hσ) hargs)
  · intro ty hty
    rcases mem_values_insertAllCtx _ ctx hty with hnewty | hold
    · exact hnew ty hnewty
    · exact hctx ty hold

/-- A `genCallStmt` group declares only within `tvars`, when each callee mentions only its own
    type parameters in its in-out and out-only types. -/
theorem genCallStmt_tyVars (hsc : OpsScoped tvars octx pctx) (procs : ProcSigCtx)
  (C : LContext CoreLParams) (ctx : VarCtx)
    (d : Nat) (hctx : ∀ ty ∈ ctx.values, tyVarsWithin tvars ty = true)
    (hsigs : ∀ s ∈ procs, ∀ ty ∈ (s.M ++ s.I ++ s.O).values, ∀ v ∈ ty.freeVars,
      v ∈ s.typeArgs)
    (r : GenStmtResult)
    (hr : r ∈ SPMF.support
      (genCallStmt (G := SPMF) octx tvars immutableVars procs C ctx d pctx)) :
    DeclsWithin tvars r.stmts r.outCtx := by
  cases procs with
  | nil => simp only [genCallStmt, mem_support_bot_iff] at hr
  | cons p₀ ps =>
    simp only [genCallStmt, mem_support_bind_iff] at hr
    obtain ⟨s, hs, σvals, hσvals, hr⟩ := hr
    have hs' := (mem_support_elements_iff (by simp)).mp hs
    have hmapM := (mem_support_mapM_iff _ _ σvals).mp hσvals
    have hlen : s.typeArgs.length ≤ σvals.length := Nat.le_of_eq hmapM.length_eq.symm
    have hσ : ∀ t ∈ σvals, tyVarsWithin tvars t = true := by
      intro t ht
      obtain ⟨_, _, hmem⟩ := forall₂_mem_left hmapM t ht
      exact sampleTyArg_tyVarsWithin _ _ _ t hmem
    exact genCallTail_tyVars hsc hctx (hsigs s hs') hlen hσ (outTargets_values _ _ _ _) r hr

/-- A `genCallStmtMatch` group declares only within `tvars`, when each callee mentions only its
    own type parameters in its in-out and out-only types. -/
theorem genCallStmtMatch_tyVars (hsc : OpsScoped tvars octx pctx) (procs : ProcSigCtx)
  (C : LContext CoreLParams) (ctx : VarCtx)
    (d : Nat) (hctx : ∀ ty ∈ ctx.values, tyVarsWithin tvars ty = true)
    (hsigs : ∀ s ∈ procs, ∀ ty ∈ (s.M ++ s.I ++ s.O).values, ∀ v ∈ ty.freeVars,
      v ∈ s.typeArgs)
    (r : GenStmtResult)
    (hr : r ∈ SPMF.support
      (genCallStmtMatch (G := SPMF) octx tvars immutableVars procs C ctx d pctx)) :
    DeclsWithin tvars r.stmts r.outCtx := by
  obtain ⟨s, chosen, σvals, hs, hlen, _, hσlen, hσ, _, _, hr⟩ :=
    genCallStmtMatch_cases (octx := octx) (tvars := tvars) (pctx := pctx) r hr
  exact genCallTail_tyVars hsc hctx (hsigs s hs) (Nat.le_of_eq hσlen.symm) hσ
    (matchOutTargets_values _ _ _ hlen) r hr

/-- The guard of a generated conditional or loop has annotation type variables in `tvars`. -/
theorem genCondOrNondet_annot (hsc : OpsScoped tvars octx pctx) {ctx : VarCtx} {d : Nat}
    (hctx : ∀ ty ∈ ctx.values, tyVarsWithin tvars ty = true) {c : ExprOrNondet Expression}
    (hc : c ∈ SPMF.support (genCondOrNondet (G := SPMF) octx tvars ctx d pctx)) :
    ∀ e ∈ c.toList, ∀ v ∈ annotTyVars e, v ∈ tvars := by
  revert c; show IsSoundFor _ _; rw [IsSoundFor.iff_obs, genCondOrNondet]
  walk [(isSoundFor_self_support (genLExpr _ _ _ _ _ _ _)).obs]
  all_goals first
    | (rename_i e he v hv
       simp only [ExprOrNondet.toList, List.not_mem_nil] at he
       done)
    | (rename_i e he v hv
       simp only [ExprOrNondet.toList, List.mem_singleton] at he
       subst he
       exact annot_of_genLExpr hsc hctx tyVarsWithin_bool
         ‹_ ∈ SPMF.support (genLExpr (G := SPMF) _ _ _ _ _ _ _)› v hv)

/-- The measure of a generated loop has annotation type variables in `tvars`. -/
theorem genOptMeasure_annot (hsc : OpsScoped tvars octx pctx) {ctx : VarCtx} {d : Nat}
    (hctx : ∀ ty ∈ ctx.values, tyVarsWithin tvars ty = true) {m : Option Expression.Expr}
    (hm : m ∈ SPMF.support (genOptMeasure (G := SPMF) octx tvars ctx d pctx)) :
    ∀ e ∈ m.toList, ∀ v ∈ annotTyVars e, v ∈ tvars := by
  simp only [genOptMeasure,
    mem_support_biasedOptionGen_iff (r := 3/4) (by decide +kernel) (by decide +kernel)] at hm
  rcases hm with hm | ⟨e, he, hm⟩
  · subst hm
    intro e he
    simp only [Option.toList, List.not_mem_nil] at he
  · subst hm
    intro e' he'
    simp only [Option.toList, List.mem_singleton] at he'
    subst he'
    exact annot_of_genLExpr hsc hctx tyVarsWithin_int he

/-- The invariants of a generated loop have annotation type variables in `tvars`. -/
theorem genInvariants_annot (hsc : OpsScoped tvars octx pctx) {ctx : VarCtx} {m d : Nat}
    (hctx : ∀ ty ∈ ctx.values, tyVarsWithin tvars ty = true)
    {invs : List (String × Expression.Expr)}
    (hinv : invs ∈ SPMF.support (genInvariants (G := SPMF) octx tvars ctx m d pctx)) :
    ∀ p ∈ invs, ∀ v ∈ annotTyVars p.2, v ∈ tvars := by
  simp only [genInvariants, mem_support_listOfMaxLength_iff] at hinv
  intro p hp
  have hp_supp := hinv.2 p hp
  simp only [genInvariant, mem_support_bind_iff, mem_support_pure_iff] at hp_supp
  obtain ⟨l, _, e, he, rfl⟩ := hp_supp
  exact annot_of_genLExpr hsc hctx tyVarsWithin_bool he

/-- A generated command statement declares only within `tvars`. -/
theorem genCmdStmt_tyVars (hsc : OpsScoped tvars octx pctx) (C : LContext CoreLParams)
  (ctx : VarCtx) (d : Nat)
    (hctx : ∀ ty ∈ ctx.values, tyVarsWithin tvars ty = true) (r : GenStmtResult)
    (hr : r ∈ SPMF.support (genCmdStmt (G := SPMF) octx tvars immutableVars C ctx d pctx)) :
    DeclsWithin tvars r.stmts r.outCtx := by
  revert r; show IsSoundFor _ _; rw [IsSoundFor.iff_obs, genCmdStmt]
  walk [(isSoundFor_self_support (genCmd _ _ _ _ _ _ _ _)).obs]
  exact genCmd_tyVars hsc d ctx hctx _ ‹_›

/-- A generated `exit` declares nothing and keeps the scope. -/
theorem genExitStmt_tyVars (labels : List String) (C : LContext CoreLParams) (ctx : VarCtx)
    (hctx : ∀ ty ∈ ctx.values, tyVarsWithin tvars ty = true) (r : GenStmtResult)
    (hr : r ∈ SPMF.support (genExitStmt (G := SPMF) labels C ctx)) :
    DeclsWithin tvars r.stmts r.outCtx := by
  revert r; show IsSoundFor _ _; rw [IsSoundFor.iff_obs]; unfold genExitStmt; walk
  exact And.intro StmtsTyVarsWithin.exit hctx

/-- A generated type declaration declares no local variable and keeps the scope. -/
theorem genTypeDeclStmt_tyVars (C : LContext CoreLParams) (ctx : VarCtx) (d : Nat)
    (hctx : ∀ ty ∈ ctx.values, tyVarsWithin tvars ty = true) (r : GenStmtResult)
    (hr : r ∈ SPMF.support (genTypeDeclStmt (G := SPMF) C ctx d)) :
    DeclsWithin tvars r.stmts r.outCtx := by
  revert r; show IsSoundFor _ _; rw [IsSoundFor.iff_obs, genTypeDeclStmt]
  walk [(isSoundFor_self_support (genTypeConstructor _)).obs]
  exact And.intro StmtsTyVarsWithin.typeDecl hctx

-- ── The statement-level invariant (mutual over genStmt / genStmtChain) ────────

mutual

/-- A generated statement list declares only within `tvars` and leaves a scope within `tvars`,
    from a scope within `tvars` and callees that mention only their own type parameters. -/
theorem genStmt_tyVars (hsc : OpsScoped tvars octx pctx) (procs : ProcSigCtx)
  (labels : List String) (C : LContext CoreLParams)
    (ctx : VarCtx) (n : Nat) (hctx : ∀ ty ∈ ctx.values, tyVarsWithin tvars ty = true)
    (hsigs : ∀ s ∈ procs, ∀ ty ∈ (s.M ++ s.I ++ s.O).values, ∀ v ∈ ty.freeVars,
      v ∈ s.typeArgs)
    (r : GenStmtResult)
    (hr : r ∈ SPMF.support
      (genStmt (G := SPMF) octx tvars immutableVars procs labels C ctx pctx n maxStmtSeqLen)) :
    DeclsWithin tvars r.stmts r.outCtx := by
  revert r; show IsSoundFor _ _; rw [IsSoundFor.iff_obs]
  cases n <;> rw [genStmt] <;>
    walk [(isSoundFor_self_support (genCmdStmt _ _ _ _ _ _ _)).obs,
      (isSoundFor_self_support (genExitStmt _ _ _)).obs,
      (isSoundFor_self_support (genTypeDeclStmt _ _ _)).obs,
      (isSoundFor_self_support (genCallStmt _ _ _ _ _ _ _ _)).obs,
      (isSoundFor_self_support (genCallStmtMatch _ _ _ _ _ _ _ _)).obs,
      (isSoundFor_self_support (genFreshLabel _)).obs,
      (isSoundFor_self_support (genStmtChain _ _ _ _ _ _ _ _ _ _ _)).obs,
      (isSoundFor_self_support (genLExpr _ _ _ _ _ _ _)).obs,
      (isSoundFor_self_support (genCondOrNondet _ _ _ _ _)).obs,
      (isSoundFor_self_support (genOptMeasure _ _ _ _ _)).obs,
      (isSoundFor_self_support (genInvariants _ _ _ _ _ _)).obs]
  all_goals first
    | exact genCmdStmt_tyVars hsc C ctx _ hctx _ ‹_›
    | exact genExitStmt_tyVars labels C ctx hctx _ ‹_›
    | exact genTypeDeclStmt_tyVars C ctx _ hctx _ ‹_›
    | exact genCallStmt_tyVars hsc procs C ctx _ hctx hsigs _ ‹_›
    | exact genCallStmtMatch_tyVars hsc procs C ctx _ hctx hsigs _ ‹_›
    | exact And.intro (StmtsTyVarsWithin.block
        (genStmtChain_tyVars hsc procs _ C ctx _ _ hctx hsigs _ ‹_›).1) hctx
    | exact And.intro (StmtsTyVarsWithin.ite
        (fun e he => by
          simp only [ExprOrNondet.toList, List.mem_singleton] at he
          subst he
          exact annot_of_genLExpr hsc hctx tyVarsWithin_bool ‹_ ∈ SPMF.support
            (genLExpr (G := SPMF) _ _ _ _ _ _ _)›)
        (genStmtChain_tyVars hsc procs labels C ctx _ _ hctx hsigs _ ‹_›).1
        (genStmtChain_tyVars hsc procs labels C ctx _ _ hctx hsigs _ ‹_›).1) hctx
    | exact And.intro (StmtsTyVarsWithin.ite
        (fun e he => by simp only [ExprOrNondet.toList, List.not_mem_nil] at he)
        (genStmtChain_tyVars hsc procs labels C ctx _ _ hctx hsigs _ ‹_›).1
        (genStmtChain_tyVars hsc procs labels C ctx _ _ hctx hsigs _ ‹_›).1) hctx
    | exact And.intro (StmtsTyVarsWithin.loop
        (genCondOrNondet_annot hsc hctx
          ‹_ ∈ SPMF.support (genCondOrNondet (G := SPMF) _ _ _ _ _)›)
        (genOptMeasure_annot hsc hctx
          ‹_ ∈ SPMF.support (genOptMeasure (G := SPMF) _ _ _ _ _)›)
        (genInvariants_annot hsc hctx
          ‹_ ∈ SPMF.support (genInvariants (G := SPMF) _ _ _ _ _ _)›)
        (genStmtChain_tyVars hsc procs labels C ctx _ _ hctx hsigs _ ‹_›).1) hctx
termination_by (n, 0, 0)

/-- A generated statement chain declares only within `tvars` and leaves a scope within `tvars`,
    under the same conditions as `genStmt_tyVars`. -/
theorem genStmtChain_tyVars (hsc : OpsScoped tvars octx pctx) (procs : ProcSigCtx)
  (labels : List String) (C : LContext CoreLParams)
    (ctx : VarCtx) (size len : Nat) (hctx : ∀ ty ∈ ctx.values, tyVarsWithin tvars ty = true)
    (hsigs : ∀ s ∈ procs, ∀ ty ∈ (s.M ++ s.I ++ s.O).values, ∀ v ∈ ty.freeVars,
      v ∈ s.typeArgs)
    (result : List Statement × LContext CoreLParams × VarCtx)
    (hr : result ∈ SPMF.support
      (genStmtChain (G := SPMF) octx tvars immutableVars procs labels C ctx pctx size len
        maxStmtSeqLen)) :
    DeclsWithin tvars result.1 result.2.2 := by
  revert result; show IsSoundFor _ _; rw [IsSoundFor.iff_obs]
  cases len <;> rw [genStmtChain] <;>
    walk [(isSoundFor_self_support (genStmt _ _ _ _ _ _ _ _ _ _)).obs,
      (isSoundFor_self_support (genStmtChain _ _ _ _ _ _ _ _ _ _ _)).obs]
  · exact And.intro StmtsTyVarsWithin.nil hctx
  · have hhead := genStmt_tyVars hsc procs labels C ctx size hctx hsigs _ ‹_›
    have htail := genStmtChain_tyVars hsc procs labels _ _ size _ hhead.2 hsigs _ ‹_›
    exact And.intro (StmtsTyVarsWithin.append hhead.1 htail.1) htail.2
termination_by (size, 1, len)

end

end StrataGenerators.Procedure
