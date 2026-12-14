/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Recovery.PairBuilderProgram
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

/-! The pair builder's isolated normal calls and actual leaf blocks have fixed access operands. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery
namespace PairBuilder
open RAM RAM.Callable

instance program_fixedAccess (rev : Bool) : Fragment.FixedAccess (program rev) := by
  unfold program firstCall firstExport residualCall residualExport lastCall lastExport «meta» header normalCall receive copyRows Fragment.stage Odd.leaf
  infer_instance

end PairBuilder
end Recovery
end LinearProgramming
end Optimization
end OAI
