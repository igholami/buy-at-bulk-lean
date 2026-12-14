/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PriceGame.ControlCampaignPhysical
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PriceGame.ControlReplaySource

/-! # Direct source-run contracts used by the physical finite-tape replay -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Control
namespace Native
namespace Replay

/-- The equality to the physical microprogram includes the very last dispatch. -/
theorem sourceRuns_physical (ops : TrialGlobals → TrialKernel) (i : PublicInput)
    (inner : Driver.InnerRoundCompiler i.goods i.range (innerAgrees ops)) :
    SourceRuns i (fun pc => physicalMicro ops (i.goods,pc) = Driver.step pc) := by
  intro tr b source
  obtain ⟨last,good,stop,_,_⟩ := Driver.physical_campaign_trace ops inner i.anchor source
  exact ⟨.campaign last,good,stop⟩

end Replay
end Native
end Control
end PriceGame
end LinearProgramming
end Optimization
end OAI
