/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Recovery.MaskedInput
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Recovery.MaskedTable

/-! The fixed support-mask input program and its dimension-only instruction budget,
shared by rational and ordered-field decision and witness callers. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery
namespace MaskedInput

open RAM Geometry

def program : Block := .seq snapshot MaskedTable.program

noncomputable def programTime (h n : ℕ) := time h n+uniformTableTime n n (4*n+11)

end MaskedInput
end Recovery
end LinearProgramming
end Optimization
end OAI
