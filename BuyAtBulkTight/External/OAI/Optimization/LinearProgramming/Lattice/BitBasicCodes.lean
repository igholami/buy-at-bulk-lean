/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Computability.QuantumFactoring.BitStackIntegers
import BuyAtBulkTight.External.OAI.Computability.QuantumFactoring.BitStackListCode

/-! The two row-major signed matrix codecs used by the whole bit-machine chain.
They are independent of a native LLL state or an ambient real geometry. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice
namespace Bit

open ExactQuantumFactoring.BitStackProgram

abbrev IntMatrix := List (List ℤ)
def intRowCode := listCode intCode
def intMatrixCode := listCode intRowCode

end Bit
end Lattice
end LinearProgramming
end Optimization
end OAI
