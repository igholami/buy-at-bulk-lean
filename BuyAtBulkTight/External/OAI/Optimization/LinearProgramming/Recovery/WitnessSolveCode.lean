/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Recovery.WitnessSolveSize
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Elimination.UniformSolve
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Recovery.WitnessExportCore
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.RAM.CallableReentrant
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.RAM.CallableOddCalls
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

/-! The fixed rectangular solver fragment and its physical caller-window export. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery
namespace WitnessSolve

open RAM RAM.Callable

def call : Fragment :=
  Fragment.stage (.invoke Elimination.uniformSolveProgram 1 (Odd.sink (.index 1)))

def program : Fragment := .seq call WitnessExport.program

def time (d m cap : ℕ) : ℕ := callTime d m cap + WitnessExport.time d

instance program_fixedAccess : Fragment.FixedAccess program := by
  unfold program call Fragment.stage
  infer_instance

end WitnessSolve
end Recovery
end LinearProgramming
end Optimization
end OAI
