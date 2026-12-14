/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import Mathlib.Algebra.Order.Field.Rat

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Market

variable {E G : Type*}

/-- An expert's bid on a real arc, or zero for its dummy arc. -/
def bid (c : E → G → ℚ) (e : E) : Option G → ℚ
  | none => 0
  | some i => c e i

end Market
end PriceGame
end LinearProgramming
end Optimization
end OAI
