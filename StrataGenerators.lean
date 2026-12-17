-- The root module of the `StrataGenerators` library. Add an import here for each
-- module that the library must build.
import StrataGenerators.HasTypeAGen
-- The `retryCont` parameter of `genLExpr` does not change the set of terms that the
-- generator can produce.
import StrataGenerators.RetryGenSupport
-- The bridge between `SPMF` and `Plausible.Gen`. A generator that runs can
-- produce only terms in its `Set` support, and a retry keeps this property. The
-- converse is not proved.
import StrataGenerators.ExecRefinement
import StrataGenerators.DatatypeGen
import StrataGenerators.DatatypeGenProofs
import StrataGenerators.FunctionHasTypeAGen.IdentNameTests
import StrataGenerators.ProgramGen
import StrataGenerators.ProgramGen.Sound
import StrataGenerators.ProgramGen.ContextOkPreserve
import StrataGenerators.ProgramGen.ProcSigThread
import StrataGenerators.ProgramGen.SoundProgram
import StrataGenerators.ProgramGen.Complete
-- Whole-program completeness for some `Bounds`, from declaration-extension lemmas at every large
-- enough bound.
import StrataGenerators.ProgramGen.CompleteEventually
import StrataGenerators.ProgramGen.EndToEnd
import StrataGenerators.Properties.PhaseChangedFlag
import StrataGenerators.Properties.PrinterCoverage
-- `SPMF.prob` bounds on how the size and the body-length cap shape the statement generator's
-- distribution: probability lower bounds on nested statements, and upper bounds on their expected number.
import StrataGenerators.SizeDistribution
import StrataGenerators.SizeDistributionStmt
import StrataGenerators.SizeDistributionLoops
-- Completeness of `genStmt` for some size and some body-length cap, with size-free side conditions.
import StrataGenerators.StmtHasTypeAGenCompleteExists
-- Build-time checks that the registration attributes record the tuning and the seed pin
-- that they were given. No test driver imports this module.
import StrataGenerators.Test.RegistrySelfTest
