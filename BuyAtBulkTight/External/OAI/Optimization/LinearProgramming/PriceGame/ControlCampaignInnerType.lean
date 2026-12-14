/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PriceGame.ControlCampaignDriver

/-! # Live predicates on the outer and recursive program counters -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Control
namespace Driver

abbrev InnerPredicate := ℕ → ℕ → List PackedExpert → Trial.MachineState → Prop

def InnerHolds (P : InnerPredicate) : PC → Prop
  | .campaign _ => True
  | .trial c s => P c.dimension c.range c.state.population.experts s

end Driver
end Control
end PriceGame
end LinearProgramming
end Optimization
end OAI
