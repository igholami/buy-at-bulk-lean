import BuyAtBulkTight.Priority.Exponential

set_option autoImplicit false

/-! The priority upper bound is an application of the proved natural-LP
rounding theorem, rather than an assumption about a rounding oracle.
The resulting paths are actual paths of the original graph. -/

noncomputable section
namespace BuyAtBulkTight.Priority
open BuyAtBulk

theorem natural_lp_priority_rounding (D : GraphData)
    (release : Fin D.resourceCount → ℕ) (deadline : Fin D.requestCount → ℕ)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (eligible : FractionalEligible D release deadline f) (hh : 0 < D.requestCount) :
    ∃ routing : D.toInstance.IntegralRouting,
      Rounding.GraphBridge.OriginalSourceSupported D f routing ∧
      RoutingEligible D release deadline routing ∧
      (D.toInstance.integralBuyingCost routing : ℝ) ≤
        121*Rounding.roundingHeight D.requestCount*D.toInstance.buyingCost f := by
  obtain ⟨routing,supported,buying,length,_⟩ := Rounding.natural_lp_rounding_121
    (weightedData D release) (weightedFractional D release f) (weighted_feasible D release f hf) hh
  refine ⟨originalRouting D release routing,originalRouting_supported D release f routing supported,?_,?_⟩
  · intro i
    have fractional := eligible_fractional_length D release deadline f hf eligible i
    have bounded : (weightedData D release).toInstance.pathLength (routing.path i) ≤
        121*(Rounding.roundingHeight D.requestCount : ℚ)*
          (weightedData D release).toInstance.fractionalLength (weightedFractional D release f) i := by
      exact_mod_cast length i
    have short := (bounded.trans (mul_le_mul_of_nonneg_left fractional
      (by positivity : (0:ℚ) ≤ 121*(Rounding.roundingHeight D.requestCount : ℚ)))).trans_lt
        (separation_gap D (deadline i))
    exact short_path_eligible D release deadline i (routing.path i) short
  · have hr : (weightedData D release).requestCount = D.requestCount := rfl
    simpa only [originalRouting_buying,weighted_buying,hr] using buying

#print axioms natural_lp_priority_rounding

end BuyAtBulkTight.Priority
