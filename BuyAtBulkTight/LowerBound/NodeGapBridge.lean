import BuyAtBulk.LowerBound.NodeGap

/-!
The elementary Set Cover gap already proved in the pinned dependency uses the
same complete graph-path LP as the new edge construction.  This bridge exposes
its exact request count, node-only realization, and total objective, so no
zero-rental convention is left implicit in the theorem map.
-/

namespace BuyAtBulkTight.LowerBound

open BuyAtBulk

theorem node_gap : BuyAtBulk.NodeGapTarget := BuyAtBulk.LowerBound.node_gap

theorem node_total_cost_gap (h : ℕ) (hh : 2 ≤ h) :
    ∃ I : Instance, I.requestCount = h ∧
    ∃ realization : I.GraphRealization,
      (∀ a, ∃ v, realization.location a = Sum.inl v) ∧
      (∀ a, I.length a = 0) ∧ Nonempty I.IntegralRouting ∧
    ∃ f : I.FractionalSolution, I.Feasible f ∧
      0 < I.buyingCost f + I.rentalCost f ∧
      ∀ routing : I.IntegralRouting,
        (Real.log h / Real.log 2 / 4) *
          ((I.buyingCost f + I.rentalCost f : ℚ) : ℝ) <
          ((I.integralBuyingCost routing + I.integralRentalCost routing : ℚ) : ℝ) := by
  obtain ⟨I,hI,R,hn,hzero,hroute,f,hf,hpos,hgap⟩ := node_gap h hh
  have hpath : ∀ p, I.pathLength p = 0 := by
    intro p
    simp [Instance.pathLength, hzero]
  have hr : I.rentalCost f = 0 := by
    simp [Instance.rentalCost, Instance.fractionalLength, hpath]
  have hir : ∀ routing, I.integralRentalCost routing = 0 := by
    intro routing
    simp [Instance.integralRentalCost, hpath]
  refine ⟨I,hI,R,hn,hzero,hroute,f,hf,?_,?_⟩
  · simpa [hr] using hpos
  · intro routing
    simpa [hr, hir routing] using hgap routing

#print axioms node_total_cost_gap

end BuyAtBulkTight.LowerBound
