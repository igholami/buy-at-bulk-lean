/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PriceGame.ControlCampaignInit
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PriceGame.ControlWireCombined

/-! First-order entry into the complete public campaign. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Control
namespace Native

open ExactQuantumFactoring.BitStackProgram Procedure

noncomputable def initialPCP : Procedure eiPad Wire.combinedCode (fun i => Driver.PC.campaign
    (startCampaign i.goods i.range i.anchor.val (Campaign.rounds i.goods i.range))) :=
  ((prepend Wire.campaignCursorCode [false]).comp startFromPublicP).result (by intro _; rfl)

end Native
end Control
end PriceGame
end LinearProgramming
end Optimization
end OAI
