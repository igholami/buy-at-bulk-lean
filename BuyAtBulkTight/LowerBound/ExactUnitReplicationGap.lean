import BuyAtBulkTight.LowerBound.PositiveUnitFamily
import BuyAtBulkTight.LowerBound.ExactEdgeGap

/-! The logarithmic-over-loglog gap for actual attained optima of the
authoritative paper's replicated, positively perturbed matching family. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.LowerBound.EdgeGap
open BuyAtBulk BuyAtBulk.EdgeOnlyGap BuyAtBulkTight.Rounding

set_option maxHeartbeats 1500000 in
theorem positiveUnit_exact_gap (m : ℕ) (hm : 4 ≤ m) :
    ∃ opt lp : ℚ,
      ExactOptima (positiveUnitGraph m (by omega)) opt lp ∧ 0 < lp ∧
      0 < realLPValue (positiveUnitGraph m (by omega)).toInstance ∧
      (1/48 : ℝ) * (Real.log (positiveUnitGraph m (by omega)).requestCount /
        Real.log (Real.log (positiveUnitGraph m (by omega)).requestCount)) ≤
        (opt : ℝ) / realLPValue (positiveUnitGraph m (by omega)).toInstance := by
  let D := positiveUnitGraph m (by omega : 2 ≤ m)
  obtain ⟨f, feasible, atLeastOne, gap⟩ := positiveUnitGraph_gap m (by omega)
  have coefficient : (0 : ℚ) < (m : ℚ)/8-1/4 := by
    have mQ : (4 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have count : 0 < D.requestCount := by
    rw [positiveUnitGraph_count]
    exact chosen_unitRequestCount_positive m (by omega)
  have routing_positive : ∀ r : D.toInstance.IntegralRouting, 0 < integralObjective D.toInstance r := by
    intro r
    have witnessPositive : 0 < lpObjective D.toInstance f := lt_of_lt_of_le (by norm_num) atLeastOne
    exact (mul_pos coefficient witnessPositive).trans_le (gap r)
  obtain ⟨opt, lp, exactValues⟩ := natural_lp_exact_optima D f feasible
  obtain ⟨bestFlow, bestFeasible, bestValue⟩ := exactValues.1.2.2.1
  have lpPositive : 0 < lp := by
    by_contra notPositive
    have nonpos : lp ≤ 0 := le_of_not_gt notPositive
    obtain ⟨r, _, upper, _⟩ := natural_lp_rounding_69 D bestFlow bestFeasible count
    have upperReal : (integralObjective D.toInstance r : ℝ) ≤
        69 * roundingHeight D.requestCount * (lp : ℝ) := by
      rw [← bestValue]
      simpa only [integralObjective, lpObjective, Rat.cast_add] using upper
    have nonposReal : (lp : ℝ) ≤ 0 := by exact_mod_cast nonpos
    have positiveReal : (0 : ℝ) < integralObjective D.toInstance r := by
      exact_mod_cast routing_positive r
    exact (not_le_of_gt positiveReal)
      (upperReal.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) nonposReal))
  have realPositive : 0 < realLPValue D.toInstance := by
    rw [exactValues.2.2]
    exact_mod_cast lpPositive
  obtain ⟨bestRoute, bestRouteValue⟩ := exactValues.1.1
  have lpBound := exactValues.1.2.2.2 f feasible
  have ratioProduct : ((m : ℚ)/8-1/4)*lp ≤ opt := by
    have routeGap := gap bestRoute
    rw [bestRouteValue] at routeGap
    exact (mul_le_mul_of_nonneg_left lpBound coefficient.le).trans routeGap
  have ratio : ((m : ℚ)/8-1/4) ≤ opt/lp := (le_div_iff₀ lpPositive).mpr ratioProduct
  have ratioReal := (Rat.cast_le (K := ℝ)).mpr ratio
  push_cast at ratioReal
  have logGap := chosen_replication_log_gap m hm
  have smallerLogGap : (1/48 : ℝ) * (Real.log (unitRequestCount m (m*m)) /
      Real.log (Real.log (unitRequestCount m (m*m)))) ≤ (m : ℝ)/8-1/4 := by
    linarith
  refine ⟨opt, lp, exactValues, lpPositive, realPositive, ?_⟩
  change (1/48 : ℝ) * (Real.log D.requestCount / Real.log (Real.log D.requestCount)) ≤ _
  rw [exactValues.2.2, positiveUnitGraph_count]
  exact smallerLogGap.trans ratioReal

theorem chosen_unitRequestCount_ge_parameter (m : ℕ) (hm : 2 ≤ m) :
    m ≤ unitRequestCount m (m*m) := by
  have lower := (unitRequestCount_bounds m (m*m) (by omega) (by nlinarith)).1
  have power := Nat.pow_le_pow_right (by nlinarith : 0 < 2*(m*m)) (by omega : 1 ≤ m-1)
  simp only [pow_one] at power
  nlinarith

/-- An unbounded sequence of actual finite graphs, with the quantified
real-LP gap. Encoding-size bounds for its coefficients are provided separately. -/
theorem unit_replication_exact_gap_family :
    ∃ family : ℕ → GraphData,
      ∀ k, k ≤ (family k).requestCount ∧ MatchingTerminals (family k) ∧
        EdgeOnlyInstance (family k) ∧
        (∀ a, 0 < (family k).buying a) ∧ (∀ a, 0 < (family k).length a) ∧
        Fintype.card (family k).Vertex ≤ 14*(family k).requestCount ∧
        (family k).resourceCount ≤ 18*(family k).requestCount ∧
        ∃ opt lp : ℚ, ExactOptima (family k) opt lp ∧ 0 < lp ∧
          0 < realLPValue (family k).toInstance ∧
          (1/48 : ℝ) * (Real.log (family k).requestCount /
            Real.log (Real.log (family k).requestCount)) ≤
              (opt : ℝ)/realLPValue (family k).toInstance := by
  refine ⟨fun k => positiveUnitGraph (k+4) (by omega), ?_⟩
  intro k
  have count : k ≤ (positiveUnitGraph (k+4) (by omega)).requestCount := by
    rw [positiveUnitGraph_count]
    exact (by omega : k ≤ k+4).trans (chosen_unitRequestCount_ge_parameter (k+4) (by omega))
  rcases positiveUnitGraph_scope (k+4) (by omega) with ⟨matching, edgeOnly, buying, rental, vertices, resources⟩
  exact ⟨count, matching, edgeOnly, buying, rental, vertices, resources,
    positiveUnit_exact_gap (k+4) (by omega)⟩

end BuyAtBulkTight.LowerBound.EdgeGap

#print axioms BuyAtBulkTight.LowerBound.EdgeGap.positiveUnit_exact_gap
#print axioms BuyAtBulkTight.LowerBound.EdgeGap.unit_replication_exact_gap_family
