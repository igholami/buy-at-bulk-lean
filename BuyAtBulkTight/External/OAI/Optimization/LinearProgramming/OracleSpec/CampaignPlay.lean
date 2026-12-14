/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.OracleSpec.PriceRealization
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PriceGame.ControlExchanges

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace OracleSpec

variable {N : ℕ} {α : Type*}
open PriceGame

/-- The independently specified interleaving of public replies and the source
algorithm emit the same words, in the same order, against every adaptive oracle. -/
theorem serializedPlay_eq_wirePlay (reply : Transcript → Word → Bool)
    (p : Computation N α) (hist : Transcript) :
    serializedPlay reply p hist = Control.wirePlay reply p hist := by
  induction p generalizing hist with
  | pure => rfl
  | ask q next ih => exact ih _ _

end OracleSpec
end LinearProgramming
end Optimization
end OAI
