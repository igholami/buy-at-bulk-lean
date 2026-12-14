/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Recovery.PrimalHeader
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Recovery.PrimalTableCode
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Recovery.WitnessSolveCode
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Recovery.PublishOdd

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery
namespace PrimalOutput
open RAM RAM.Callable Geometry

def program : Fragment:=.seq (Odd.leaf (.seq headerBlock assemble)) (.seq WitnessSolve.program (.ofBlock (Publish.fromOdd 0)))
noncomputable def programTime (m d cap limit : ℕ) := 4*((headerTime.eval limit)+assembleTime m d)+
  (WitnessSolve.time d m cap+Publish.oddTime d)

instance program_fixedAccess : Fragment.FixedAccess program := by
  unfold program Odd.leaf
  infer_instance

end PrimalOutput
end Recovery
end LinearProgramming
end Optimization
end OAI
