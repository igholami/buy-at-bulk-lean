/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Recovery.PrincipalProgram
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.NormalSubspace.Unconditional

/-! Theorem 1.1 of *A strongly polynomial algorithm for linear programming*. -/

namespace OAI
namespace Optimization
namespace LinearProgramming

/-- A fixed rational RAM finds a feasible point or a sparse Farkas certificate.
Its running time is polynomial in the dimensions, and every scalar has bit length
polynomial in the encoded input size. -/
theorem strongly_polynomial_feasibility : StronglyPolynomialFeasibility := by
  obtain ⟨subspace⟩ := NormalSubspace.normal_decision
  exact Recovery.Principal.feasibility_of_subspace subspace

end LinearProgramming
end Optimization
end OAI
