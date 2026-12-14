/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import Mathlib.Data.Nat.Notation

/-! The operation budget for publishing a tagged rational of the given encoded length. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

def taggedReplyClock (k : ℕ) := 2*k*(16*k+17)+2*k*(16*k+18)+76*k+205

end Compression
end LinearProgramming
end Optimization
end OAI
