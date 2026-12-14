import BuyAtBulkTight.Rounding.GraphSupport
import BuyAtBulkTight.Rounding.FullTheorems

set_option autoImplicit false

/-! The new rounding guarantees for the complete natural node-and-edge
path LP. No pre-existing routing, spanner or rounding oracle is assumed. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open BuyAtBulk
open GraphBridge
local instance naturalLPNodeDecidableEq (D : GraphData) :
    DecidableEq (NodeReduction.Vertex D) := Classical.decEq _

theorem natural_lp_objective_strong (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (hh : 0 < D.requestCount) :
    ∃ routing : D.toInstance.IntegralRouting,
      OriginalSourceSupported D f routing ∧
      (D.toInstance.integralBuyingCost routing : ℝ) + D.toInstance.integralRentalCost routing ≤
        (342/5:ℝ)*roundingHeight D.requestCount*
          ((D.toInstance.buyingCost f : ℝ)+D.toInstance.rentalCost f) ∧
      ∀ i, D.toInstance.fractionalLength f i = 0 → D.toInstance.pathLength (routing.path i) = 0 := by
  have hw : ∀ i, (0:ℝ) ≤ D.demand i := by intro i; exact_mod_cast (D.demand_pos i).le
  obtain ⟨out,hs,hcost,hzero⟩ := supported_objective_rounding_all (nodeInput D f hf) hh
    (fun i => (D.demand i:ℝ)) hw
  refine ⟨projectOutput D f hf out,projectOutput_sourceSupported D f hf out hs,?_,?_⟩
  · rw [projectOutput_rental]
    have h := add_le_add (projectOutput_buying D f hf out)
      (le_refl (out.rental (fun i => (D.demand i : ℝ))))
    apply h.trans
    simpa only [IntegralOutput.objective,nodeInput_buying,nodeInput_rental] using hcost
  · intro i hi
    have hn : (nodeInput D f hf).fractionalLength i = 0 := by simp [hi]
    have ho := projectOutput_length D f hf out i
    rw [hzero i hn] at ho
    exact_mod_cast ho

theorem natural_lp_simultaneous_strong (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (hh : 0 < D.requestCount) :
    ∃ routing : D.toInstance.IntegralRouting,
      OriginalSourceSupported D f routing ∧
      (D.toInstance.integralBuyingCost routing : ℝ) ≤
        (603/5:ℝ)*roundingHeight D.requestCount*D.toInstance.buyingCost f ∧
      (∀ i, (D.toInstance.pathLength (routing.path i) : ℝ) ≤
        (603/5:ℝ)*roundingHeight D.requestCount*D.toInstance.fractionalLength f i) ∧
      ∀ i, D.toInstance.fractionalLength f i = 0 → D.toInstance.pathLength (routing.path i) = 0 := by
  obtain ⟨out,hs,hbuy,hlength⟩ := supported_simultaneous_rounding_all (nodeInput D f hf) hh
  refine ⟨projectOutput D f hf out,projectOutput_sourceSupported D f hf out hs,?_,?_,?_⟩
  · apply (projectOutput_buying D f hf out).trans
    simpa only [nodeInput_buying] using hbuy
  · intro i
    rw [projectOutput_length]
    simpa only [nodeInput_length] using hlength i
  · intro i hi
    have hn : (nodeInput D f hf).fractionalLength i = 0 := by simp [hi]
    have he : walkCost (nodeInput D f hf).length (out.path i).val = 0 := by
      apply le_antisymm
      · simpa only [hn,mul_zero] using hlength i
      · exact walkCost_nonneg _ (nodeInput D f hf).length_nonneg _
    have ho := projectOutput_length D f hf out i
    rw [he] at ho
    exact_mod_cast ho

theorem natural_lp_rounding_69 (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (hh : 0 < D.requestCount) :
    ∃ routing : D.toInstance.IntegralRouting,
      OriginalSourceSupported D f routing ∧
      (D.toInstance.integralBuyingCost routing : ℝ) + D.toInstance.integralRentalCost routing ≤
        69*roundingHeight D.requestCount*
          ((D.toInstance.buyingCost f : ℝ)+D.toInstance.rentalCost f) ∧
      ∀ i, D.toInstance.fractionalLength f i = 0 → D.toInstance.pathLength (routing.path i) = 0 := by
  obtain ⟨routing,hs,hcost,hzero⟩ := natural_lp_objective_strong D f hf hh
  have hb : (0:ℝ) ≤ D.toInstance.buyingCost f := by
    simpa only [nodeInput_buying] using (nodeInput D f hf).buyingBudget_nonneg
  have hr : (0:ℝ) ≤ D.toInstance.rentalCost f := by
    have hw : ∀ i, (0:ℝ) ≤ D.demand i := by intro i; exact_mod_cast (D.demand_pos i).le
    simpa only [nodeInput_rental] using fractionalRental_nonneg (nodeInput D f hf) _ hw
  have hcoef : (342/5:ℝ)*roundingHeight D.requestCount ≤ 69*roundingHeight D.requestCount :=
    mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  exact ⟨routing,hs,hcost.trans (mul_le_mul_of_nonneg_right hcoef (add_nonneg hb hr)),hzero⟩

theorem natural_lp_rounding_121 (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (hh : 0 < D.requestCount) :
    ∃ routing : D.toInstance.IntegralRouting,
      OriginalSourceSupported D f routing ∧
      (D.toInstance.integralBuyingCost routing : ℝ) ≤
        121*roundingHeight D.requestCount*D.toInstance.buyingCost f ∧
      (∀ i, (D.toInstance.pathLength (routing.path i) : ℝ) ≤
        121*roundingHeight D.requestCount*D.toInstance.fractionalLength f i) ∧
      ∀ i, D.toInstance.fractionalLength f i = 0 → D.toInstance.pathLength (routing.path i) = 0 := by
  obtain ⟨routing,hs,hbuy,hlength,hzero⟩ := natural_lp_simultaneous_strong D f hf hh
  have hcoef : (603/5:ℝ)*roundingHeight D.requestCount ≤ 121*roundingHeight D.requestCount :=
    mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  have hb : (0:ℝ) ≤ D.toInstance.buyingCost f := by
    simpa only [nodeInput_buying] using (nodeInput D f hf).buyingBudget_nonneg
  refine ⟨routing,hs,hbuy.trans (mul_le_mul_of_nonneg_right hcoef hb),?_,hzero⟩
  intro i
  have hl : (0:ℝ) ≤ D.toInstance.fractionalLength f i := by
    simpa only [nodeInput_length] using (nodeInput D f hf).fractionalLength_nonneg i
  exact (hlength i).trans (mul_le_mul_of_nonneg_right hcoef hl)

#print axioms natural_lp_rounding_69
#print axioms natural_lp_rounding_121

end BuyAtBulkTight.Rounding
