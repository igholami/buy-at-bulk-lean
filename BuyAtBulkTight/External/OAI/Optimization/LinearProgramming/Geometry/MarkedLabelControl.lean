/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Geometry.MarkedCore
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Geometry.LabelControl

/-! The post-prefix continuation cannot issue a new scalar query. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Geometry

open RAM OracleSegments

/-- Each instruction after completion or interruption of the pivot prefix is ordinary. -/
theorem LabelControl.continuation_coreOnly (after : Block) : CoreOnly (LabelControl.continuation after) :=
  CoreOnly.seq (CoreOnly.core _) (CoreOnly.branch _ (CoreOnly.core _) (CoreOnly.core _))

end Geometry
end LinearProgramming
end Optimization
end OAI
