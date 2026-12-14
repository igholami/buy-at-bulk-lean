module

/-
Vendored dependency from mahdi-jfri/MinCostFlowAlmostLinear,
commit ed429e34c6c83449d922cad76e1cb47f26d7c4bf, Apache-2.0.
Original author: Mahdi JafariRaviz. See LICENSE and VENDORED.md.
Local modification: internal MinCostFlow and WordRAM import paths are prefixed
by BuyAtBulkTight.External; original declarations and proofs are retained.
-/

public import BuyAtBulkTight.External.MinCostFlow.ExplicitExpander.Graph
import BuyAtBulkTight.External.MinCostFlow.ExplicitExpander.Expansion
import BuyAtBulkTight.External.MinCostFlow.ExplicitExpander.Degree

/-!
# The explicit expander: the graph part of Theorem 2.4 of [CGLNPS21]

This file collects the properties of `explicitGraph n` that `Cited.ExplicitExpander` asks for:
it has `n` vertices, its edges join vertices, it has no loops, it has expansion at least `1/12`,
and its degrees are at most `9`. The program that writes it is in `Program.lean`.
-/

public section

namespace MinCostFlow.ExplicitExpander

open MinCostFlow.Cited

/-- The expansion constant `α₀` of the explicit expander. -/
@[expose] noncomputable def alpha0 : ℝ := 1 / 12

/-- **The explicit expander.** For every `n > 1`, `explicitGraph n` is a loopless graph on `n`
vertices with expansion at least `α₀ = 1/12` and degrees at most `9`. -/
theorem explicitGraph_spec (n : ℕ) (hn : 1 < n) :
    (explicitGraph n).n = n ∧ (explicitGraph n).IsValid ∧ (explicitGraph n).IsLoopless ∧
      (explicitGraph n).IsExpansionExpanderOn (explicitGraph n).verts alpha0 ∧
      ∀ v < n, (explicitGraph n).deg v ≤ 9 :=
  ⟨rfl, explicitGraph_isValid n hn.le, explicitGraph_isLoopless n hn.le,
    explicitGraph_expansion n hn.le, fun v _ => explicitGraph_deg_le n hn.le v⟩

end MinCostFlow.ExplicitExpander
