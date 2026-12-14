/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Lattice.BitBirdDetFormula
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Lattice.BitBirdGrowth

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice
namespace Bit
open ExactQuantumFactoring.BitStackProgram

/-- A single bit-stack program computes the integer determinant of every encoded square matrix;
the polynomial intermediate word bound is proved for arbitrary, even ragged, input lists. -/
noncomputable def listDetP : Procedure intMatrixCode intCode listDet :=
  listDetWithGrowthP birdIterationBound birdUpdate_word_growth

end Bit
end Lattice
end LinearProgramming
end Optimization
end OAI
