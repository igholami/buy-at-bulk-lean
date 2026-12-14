/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PriceGame.ControlWireCampaign
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PriceGame.ControlWireState
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PriceGame.ControlCampaignDriver

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Control
namespace Wire

open ExactQuantumFactoring.BitStackProgram

/-- The suspended outer loop appears once, followed, in trial mode, by the active stack. -/
def combinedCode : Driver.PC → List Bool
  | .campaign c => false :: campaignCursorCode c
  | .trial c s => true :: prodCode campaignCursorCode stateCode (c,s)

end Wire
end Control
end PriceGame
end LinearProgramming
end Optimization
end OAI
