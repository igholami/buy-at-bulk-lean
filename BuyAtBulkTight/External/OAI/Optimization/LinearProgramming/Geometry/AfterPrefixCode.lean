/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Geometry.PostGram
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Geometry.PostPivotLayout
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Geometry.UniformGramCore

/-! The fixed Gram, residual, and Frank–Wolfe instruction block shared by the
rational scalar-size proof and the ordered-field caller. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Geometry

open RAM

def afterPrefixBlock : Block :=
  .seq PostPivotLayout.prepare (.seq uniformGramBlock postGramLabel)

def afterPrefixTime (r n : ℕ) : ℕ := 64*(r+n+1)^2 + uniformGramTime r n + postGramTime r n

end Geometry
end LinearProgramming
end Optimization
end OAI
