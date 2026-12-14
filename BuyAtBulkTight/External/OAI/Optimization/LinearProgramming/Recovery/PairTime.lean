/-
Vendored from https://github.com/openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0; original authors and copyright notices are retained.
Local modification: internal source import paths are prefixed by BuyAtBulkTight.External.
See LICENSE and VENDORED.md in this dependency root.
-/

import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Recovery.PairBuilderProgram
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.Recovery.PairTimePolynomial

/-! Polynomial runtime witness of the fixed complementary-pair recovery ROM. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery
namespace PairBuilder

noncomputable def timePolynomial : Polynomial ℕ := timePolynomialFor codeReserve metaBudget

theorem time_le_eval {h n : ℕ} (l : Layout h n) :
    time l ≤ timePolynomial.eval (h+n+l.scratch+l.previous) :=
  timePolynomialFor_bound codeReserve metaBudget h n l.scratch l.previous

end PairBuilder
end Recovery
end LinearProgramming
end Optimization
end OAI
