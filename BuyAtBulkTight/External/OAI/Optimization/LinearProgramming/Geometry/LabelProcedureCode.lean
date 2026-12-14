/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Geometry.LabelRAMCode
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Geometry.BorderBatchCode

/-! The dimension-independent finite program shared by rational and real label calls. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Geometry

open OracleSegments

/-- A fixed instruction list for the scalar-oracle calling convention. -/
def geometricLabelProcedure : Segment := LabelRAM.segment BorderBatch.batchProgram

end Geometry
end LinearProgramming
end Optimization
end OAI
