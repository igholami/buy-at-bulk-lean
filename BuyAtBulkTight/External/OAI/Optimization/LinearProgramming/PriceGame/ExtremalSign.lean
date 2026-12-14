/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PriceGame.ControlEndpoint
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PriceGame.ControlDispatchMachine

/-! # The anchored hidden-sign oracle algorithm (Theorem 1.3). -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame

/-- One fixed finite bit program recovers the hidden sign on every valid adaptive
transcript and obeys the same polynomial internal bit clock for every possible reply. -/
theorem extremalSignRecovery : OracleSpec.ExtremalSignRecovery :=
  Control.extremalSignRecovery_of_campaignProcedure Control.Native.dispatchProcedure

end PriceGame
end LinearProgramming
end Optimization
end OAI
