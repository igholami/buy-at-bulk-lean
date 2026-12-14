/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Lattice.BitBasicCodes
import BuyAtBulkTight.External.OAI.Computability.QuantumFactoring.BitStackRationals

/-! Data carried by a residual query. The physical frames do not require the geometry proofs. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice
namespace Bit
namespace Driver
open ExactQuantumFactoring.BitStackProgram

abbrev Row := List ℤ
def rowPairCode := prodCode intRowCode intRowCode

namespace Probe
abbrev Params := (ℕ × ℕ) × IntMatrix
abbrev MaxState := (Params × IntMatrix) × (Row × Row)
abbrev Pivot := Params × Row
abbrev Ratio := (Pivot × (Row × IntMatrix)) × ((ℤ × ℕ) × (ℕ × List ℚ))
abbrev Carry := (MaxState ⊕ MaxState) ⊕ (Pivot ⊕ Ratio)
abbrev Result := Bool × List ℚ
abbrev Action := Result ⊕ (Row × Carry)

end Probe
end Driver
end Bit
end Lattice
end LinearProgramming
end Optimization
end OAI
