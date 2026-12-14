/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PriceGame.ControlCampaignNative
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PriceGame.ControlTrialRefinement

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Control
namespace Driver

/-- The transcript compiler is witnessed by the actual common-unit root trial. -/
theorem commonRoundCompilation (N R : ℕ) : RoundCompilation N R :=
  roundCompilation_of_root R (fun experts w hw _ _ e => Trial.run_common_refines experts w hw e)

end Driver
end Control
end PriceGame
end LinearProgramming
end Optimization
end OAI
