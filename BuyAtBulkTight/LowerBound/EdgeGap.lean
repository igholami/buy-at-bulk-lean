import BuyAtBulkTight.LowerBound.FractionalCosts
import BuyAtBulkTight.LowerBound.IntegralLPBridge

/-!
# The logarithmic edge-only LP integrality gap

The theorem compares every integral solution with an explicit feasible
fractional solution in the exact all-simple-path graph LP. It therefore gives
an integrality-gap lower bound without assuming an LP minimizer exists.
-/

namespace BuyAtBulkTight.LowerBound.EdgeGap

open scoped BigOperators
open BuyAtBulk

def gapFactor (m u q : ℕ) : ℚ :=
  (m : ℚ) * (2 : ℚ) ^ u * q / ((4 * (2 : ℚ) ^ u + m) * (q + m))

theorem gapFactor_nonneg (m u q : ℕ) : 0 ≤ gapFactor m u q := by
  dsimp [gapFactor]
  positivity

theorem gapFactor_paper_form (m u q : ℕ) (hq : 0 < q) :
    gapFactor m u q = (m : ℚ) /
      ((4 + (m : ℚ) / (2 : ℚ) ^ u) * (1 + (m : ℚ) / q)) := by
  have hp : (2 : ℚ) ^ u ≠ 0 := by positivity
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have hc : 4 * (2 : ℚ) ^ u + m ≠ 0 := by positivity
  have hd : (q : ℚ) + m ≠ 0 := by positivity
  unfold gapFactor
  field_simp

theorem integral_rental_nonneg (m u q : ℕ) (hq : 0 < q)
    (routing : (graphData m u q hq).toInstance.IntegralRouting) :
    0 ≤ (graphData m u q hq).toInstance.integralRentalCost routing := by
  let I := (graphData m u q hq).toInstance
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg (I.demand_pos i).le
  exact Finset.sum_nonneg fun a ha => I.length_nonneg a

/-- Integral cost lower bound obtained from the complete graph charging
argument. -/
theorem integral_cost_lower (m u q : ℕ) (hq : 2 ≤ q)
    (routing : (graphData m u q (by omega)).toInstance.IntegralRouting) :
    ((2 : ℚ) ^ u * m * (2 : ℚ) ^ m) / (4 * (2 : ℚ) ^ u + m) ≤
      (graphData m u q (by omega)).toInstance.integralBuyingCost routing +
      (graphData m u q (by omega)).toInstance.integralRentalCost routing := by
  have hc := integral_charge m u q hq routing
  have hr := integral_rental_nonneg m u q (by omega) routing
  have hp : (0 : ℚ) < 2 ^ u := by positivity
  have hm : (0 : ℚ) ≤ m := by positivity
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < 4 * 2 ^ u + m)).mpr
  nlinarith

/-- The exhibited fractional solution has positive total cost. -/
theorem uniform_cost_pos (m u q : ℕ) (hq : 0 < q) :
    0 < (graphData m u q hq).toInstance.buyingCost (uniformSolution m u q hq) +
      (graphData m u q hq).toInstance.rentalCost (uniformSolution m u q hq) := by
  rw [uniform_buyingCost]
  exact add_pos_of_pos_of_nonneg (by positivity) (uniform_rentalCost_nonneg m u q hq)

/-- Exact finite lower bound, before choosing `q` and the number of cells. -/
theorem gap_comparison (m u q : ℕ) (hq : 2 ≤ q)
    (routing : (graphData m u q (by omega)).toInstance.IntegralRouting) :
    gapFactor m u q *
      ((graphData m u q (by omega)).toInstance.buyingCost (uniformSolution m u q (by omega)) +
       (graphData m u q (by omega)).toInstance.rentalCost (uniformSolution m u q (by omega))) ≤
      (graphData m u q (by omega)).toInstance.integralBuyingCost routing +
      (graphData m u q (by omega)).toInstance.integralRentalCost routing := by
  have hqp : 0 < q := by omega
  have hfrac : (graphData m u q hqp).toInstance.buyingCost (uniformSolution m u q hqp) +
      (graphData m u q hqp).toInstance.rentalCost (uniformSolution m u q hqp) ≤
      (2 : ℚ) ^ m + (m : ℚ) * (2 : ℚ) ^ m / q := by
    rw [uniform_buyingCost]
    linarith [uniform_rentalCost_le m u q hqp]
  calc
    _ ≤ gapFactor m u q * ((2 : ℚ) ^ m + (m : ℚ) * (2 : ℚ) ^ m / q) :=
      mul_le_mul_of_nonneg_left hfrac (gapFactor_nonneg m u q)
    _ = ((2 : ℚ) ^ u * m * (2 : ℚ) ^ m) / (4 * (2 : ℚ) ^ u + m) := by
      have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hqp
      have hp : (0 : ℚ) < 2 ^ u := by positivity
      have hc : 4 * (2 : ℚ) ^ u + m ≠ 0 := by positivity
      have hd : (q : ℚ) + m ≠ 0 := by positivity
      unfold gapFactor
      field_simp
    _ ≤ _ := integral_cost_lower m u q hq routing

/-- Ratio form against the exhibited feasible fractional solution. The LP
optimum can only be smaller than this fractional cost. -/
theorem integral_to_fractional_ratio (m u q : ℕ) (hq : 2 ≤ q)
    (routing : (graphData m u q (by omega)).toInstance.IntegralRouting) :
    gapFactor m u q ≤
      ((graphData m u q (by omega)).toInstance.integralBuyingCost routing +
       (graphData m u q (by omega)).toInstance.integralRentalCost routing) /
      ((graphData m u q (by omega)).toInstance.buyingCost (uniformSolution m u q (by omega)) +
       (graphData m u q (by omega)).toInstance.rentalCost (uniformSolution m u q (by omega))) := by
  apply (le_div_iff₀ (uniform_cost_pos m u q (by omega))).mpr
  exact gap_comparison m u q hq routing

/-- The graph input is edge-only and has a common sink. -/
theorem graph_scope (m u q : ℕ) (hq : 0 < q) :
    (graphData m u q hq).requestCount = 2 ^ m - 1 ∧
    (∀ a, ∃ e, (graphData m u q hq).location a = Sum.inr e) ∧
    (∃ r, ∀ i, (graphData m u q hq).target i = r) := by
  refine ⟨request_count m, ?_, ?_⟩
  · intro a
    exact ⟨resourceEdge ((resourceCode m u).symm a), rfl⟩
  · exact ⟨Vertex.root, fun _ => rfl⟩

/-- Integral feasibility is supplied by one displayed cell route for every
request; the lower bound is consequently not vacuous. -/
theorem integralRouting_nonempty (m u q : ℕ) (hq : 0 < q) :
    Nonempty (graphData m u q hq).toInstance.IntegralRouting := by
  exact ⟨{
    path := fun i => cellCode m u q hq i ⟨0, by positivity⟩
    allowed_path := fun i => allowed_cellCode m u q hq i ⟨0, by positivity⟩ }⟩

end BuyAtBulkTight.LowerBound.EdgeGap
