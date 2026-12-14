import BuyAtBulkTight.LowerBound.ReplicatedMatching
import BuyAtBulkTight.LowerBound.PositivePerturbation

/-! The paper's explicit perturbation `ε=h_u^(-4)` on its actual replicated
matching-terminal family. The estimate spends at most one unit of fractional
cost and hence at most an absolute factor two in the gap. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.LowerBound.EdgeGap
open BuyAtBulk BuyAtBulk.EdgeOnlyGap

def unitEpsilon (h : ℕ) : ℚ := 1 / (h : ℚ)^4

theorem unitEpsilon_positive (h : ℕ) (hh : 0 < h) : 0 < unitEpsilon h := by
  unfold unitEpsilon
  positivity

theorem unitEpsilon_extra (h r : ℕ) (hh : 6 ≤ h) (hr : r ≤ 18*h) :
    ((h : ℚ)+1) * r * unitEpsilon h ≤ 1 := by
  have hQ : (6 : ℚ) ≤ h := by exact_mod_cast hh
  have hrQ : (r : ℚ) ≤ 18*(h : ℚ) := by exact_mod_cast hr
  have hpos : (0 : ℚ) < h := by linarith
  have step := mul_le_mul_of_nonneg_left hrQ (by positivity : (0 : ℚ) ≤ (h : ℚ)+1)
  have numerator : ((h : ℚ)+1) * r ≤ 36*(h : ℚ)^2 := by nlinarith
  calc
    _ ≤ 36*(h : ℚ)^2 * unitEpsilon h :=
      mul_le_mul_of_nonneg_right numerator (unitEpsilon_positive h (by omega)).le
    _ ≤ 1 := by
      unfold unitEpsilon
      rw [mul_one_div]
      apply (div_le_iff₀ (by positivity : (0 : ℚ) < (h : ℚ)^4)).mpr
      have square : (36 : ℚ) ≤ (h : ℚ)^2 := by nlinarith
      have product := mul_nonneg (sq_nonneg (h : ℚ)) (sub_nonneg.mpr square)
      nlinarith

abbrev positiveUnitGraph (m : ℕ) (hm : 2 ≤ m) : GraphData :=
  PositivePerturbation.graphData
    (matchingReplicatedGraph m (chosenExponent m) (m*m) (by nlinarith))
    (unitEpsilon (unitRequestCount m (m*m)))
    (unitEpsilon_positive _ (chosen_unitRequestCount_positive m hm))

theorem positiveUnitGraph_count (m : ℕ) (hm : 2 ≤ m) :
    (positiveUnitGraph m hm).requestCount = unitRequestCount m (m*m) :=
  matchingReplicated_requestCount m (chosenExponent m) (m*m) (by nlinarith)

theorem positiveUnitGraph_scope (m : ℕ) (hm : 2 ≤ m) :
    MatchingTerminals (positiveUnitGraph m hm) ∧ EdgeOnlyInstance (positiveUnitGraph m hm) ∧
      (∀ a, 0 < (positiveUnitGraph m hm).buying a) ∧
      (∀ a, 0 < (positiveUnitGraph m hm).length a) ∧
      Fintype.card (positiveUnitGraph m hm).Vertex ≤ 14*(positiveUnitGraph m hm).requestCount ∧
      (positiveUnitGraph m hm).resourceCount ≤ 18*(positiveUnitGraph m hm).requestCount := by
  have scope := matchingReplicated_scope m (chosenExponent m) (m*m) (by nlinarith : 0 < m*m)
  have prices := PositivePerturbation.positive_coefficients
    (matchingReplicatedGraph m (chosenExponent m) (m*m) (by nlinarith))
    (unitEpsilon (unitRequestCount m (m*m)))
    (unitEpsilon_positive _ (chosen_unitRequestCount_positive m hm))
  refine ⟨scope.1, scope.2, prices.1, prices.2, ?_, ?_⟩
  · rw [positiveUnitGraph_count]
    exact matchingReplicated_vertices m hm
  · rw [positiveUnitGraph_count]
    exact matchingReplicated_resources m hm

set_option maxHeartbeats 1200000 in
theorem positiveUnitGraph_gap (m : ℕ) (hm : 2 ≤ m) :
    ∃ f : (positiveUnitGraph m hm).toInstance.FractionalSolution,
      (positiveUnitGraph m hm).toInstance.Feasible f ∧
      1 ≤ lpObjective (positiveUnitGraph m hm).toInstance f ∧
      ∀ routing : (positiveUnitGraph m hm).toInstance.IntegralRouting,
        ((m : ℚ)/8-1/4) * lpObjective (positiveUnitGraph m hm).toInstance f ≤
          integralObjective (positiveUnitGraph m hm).toInstance routing := by
  let D := matchingReplicatedGraph m (chosenExponent m) (m*m) (by nlinarith : 0 < m*m)
  let ε := unitEpsilon (unitRequestCount m (m*m))
  have hε : 0 < ε := unitEpsilon_positive _ (chosen_unitRequestCount_positive m hm)
  obtain ⟨f, feasible, atLeastOne, gap⟩ := matchingReplicated_gap m hm
  have count : D.requestCount = unitRequestCount m (m*m) := matchingReplicated_requestCount _ _ _ _
  have extra : ((D.requestCount : ℚ)+1)*D.resourceCount*ε ≤ 1 := by
    rw [count]
    exact unitEpsilon_extra (unitRequestCount m (m*m)) D.resourceCount
      (chosen_unitRequestCount_ge_six m hm) (matchingReplicated_resources m hm)
  have nonneg : (0 : ℚ) ≤ (m : ℚ)/4-1/2 := by
    have mQ : (2 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have result := PositivePerturbation.gap_transfer D ε hε
    (matchingReplicated_scope m (chosenExponent m) (m*m) (by nlinarith)).2.1
    f feasible atLeastOne extra ((m : ℚ)/4-1/2) nonneg gap
  have coefficient : (((m : ℚ)/4-1/2)/2) = (m : ℚ)/8-1/4 := by ring
  rw [coefficient] at result
  exact result

end BuyAtBulkTight.LowerBound.EdgeGap

#print axioms BuyAtBulkTight.LowerBound.EdgeGap.positiveUnitGraph_scope
#print axioms BuyAtBulkTight.LowerBound.EdgeGap.positiveUnitGraph_gap
