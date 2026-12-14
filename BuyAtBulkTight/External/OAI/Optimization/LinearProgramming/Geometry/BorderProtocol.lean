/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.OracleSpec.Compression
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Contract.AppOracleMachine

/-! Scalar encoding of the frozen index words and service reply tags. Kept independent
of determinant computation so replaying the persistent service requires only its contract. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Geometry
namespace BorderBatch

open OracleSpec

def packet {r s n : ℕ} (u : MinorLog.RawIndex r s n) : List ℚ := (MinorLog.words u).map Nat.cast

def reply : Option ℚ → List ℚ
  | none => [1]
  | some q => [0,q]

end BorderBatch
end Geometry
end LinearProgramming
end Optimization
end OAI
