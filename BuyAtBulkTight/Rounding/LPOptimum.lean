import BuyAtBulk.Model.LPOptimum
import BuyAtBulkTight.Rounding.NaturalLPTheorems

set_option autoImplicit false

/-!
The tight rounding factor compared with an attained optimum of the complete
natural path LP. This is an exact mathematical optimum theorem; no running
time for finding that optimum or the rounded solution is asserted here.
-/
noncomputable section
namespace BuyAtBulkTight.Rounding
open BuyAtBulk
open GraphBridge

/-- An optimal fractional solution and a 69H integral solution, simultaneously
compared with every feasible rational solution of the complete path LP. -/
theorem natural_lp_optimum_rounding (D : GraphData)
    (seed : D.toInstance.FractionalSolution) (hseed : D.toInstance.Feasible seed)
    (hh : 0 < D.requestCount) :
    ∃ f : D.toInstance.FractionalSolution, D.toInstance.Feasible f ∧
      (∀ g : D.toInstance.FractionalSolution, D.toInstance.Feasible g →
        D.toInstance.buyingCost f + D.toInstance.rentalCost f ≤
          D.toInstance.buyingCost g + D.toInstance.rentalCost g) ∧
    ∃ routing : D.toInstance.IntegralRouting,
      OriginalSourceSupported D f routing ∧
      (∀ g : D.toInstance.FractionalSolution, D.toInstance.Feasible g →
        (D.toInstance.integralBuyingCost routing : ℝ) +
            D.toInstance.integralRentalCost routing ≤
          69 * roundingHeight D.requestCount *
            ((D.toInstance.buyingCost g : ℝ) + D.toInstance.rentalCost g)) ∧
      ∀ i, D.toInstance.fractionalLength f i = 0 →
        D.toInstance.pathLength (routing.path i) = 0 := by
  obtain ⟨f, hf, hmin⟩ := NodeReduction.exists_optimal_canonical D seed hseed
  obtain ⟨routing, hs, hcost, hzero⟩ := natural_lp_rounding_69 D f hf hh
  refine ⟨f, hf, hmin, routing, hs, ?_, hzero⟩
  intro g hg
  have hminR : (D.toInstance.buyingCost f : ℝ) + D.toInstance.rentalCost f ≤
      (D.toInstance.buyingCost g : ℝ) + D.toInstance.rentalCost g := by
    exact_mod_cast hmin g hg
  exact hcost.trans (mul_le_mul_of_nonneg_left hminR (by positivity))

#print axioms natural_lp_optimum_rounding

end BuyAtBulkTight.Rounding
