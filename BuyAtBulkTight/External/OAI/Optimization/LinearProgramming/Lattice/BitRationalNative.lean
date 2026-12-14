/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Lattice.BitRationalRows
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Lattice.LLLBitNative

/-! One polynomial-clocked finite bit program for arbitrary rational LLL input. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice
namespace Bit

open ExactQuantumFactoring.BitStackProgram

noncomputable def lllRatRows : RatMatrix → RatMatrix := lllRatRowsWith lllRows

noncomputable def lllRatRowsP : Procedure ratMatrixCode ratMatrixCode lllRatRows :=
  lllRatRowsWithP lllRowsP

theorem lllRatRows_pack {p n : ℕ} (A : Matrix (Fin (p+1)) (Fin n) ℚ)
    (ha : LinearIndependent ℝ (fun i => euclideanRow (A i))) :
    lllRatRows (Selector.packedTable A) = Selector.packedTable (reduceRational A) :=
  lllRatRowsWith_pack lllRows A ha (fun b hb => lllRows_packMatrix b (by omega) hb)

end Bit
end Lattice
end LinearProgramming
end Optimization
end OAI
