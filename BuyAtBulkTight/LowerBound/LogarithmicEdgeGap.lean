import BuyAtBulkTight.LowerBound.EdgeGap
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Parameter choice and the logarithmic lower bound

Choosing the least power of two at least `m²` and `q=m²` yields the explicit
finite bound `log₂(h+1)/4 - 1/2`. This implies the manuscript's
`(1/4-o(1)) log₂(h+1)` statement and keeps the number of cells quadratic in `m`.
-/

namespace BuyAtBulkTight.LowerBound.EdgeGap

open scoped BigOperators
open BuyAtBulk

def chosenExponent (m : ℕ) : ℕ := Nat.clog 2 (m * m)

theorem chosen_cells_lower (m : ℕ) : m * m ≤ 2 ^ chosenExponent m :=
  Nat.le_pow_clog (by decide) _

theorem chosen_cells_upper (m : ℕ) (hm : 2 ≤ m) :
    2 ^ chosenExponent m < 2 * (m * m) := by
  have hn : 1 < m * m := by nlinarith
  have hpred := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
  have hpos : 0 < chosenExponent m :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa using hn)
  have heq : chosenExponent m - 1 + 1 = chosenExponent m := by omega
  have hp : 2 ^ chosenExponent m = 2 * 2 ^ (chosenExponent m - 1) := by
    calc
      2 ^ chosenExponent m = 2 ^ (chosenExponent m - 1 + 1) := congrArg (fun e : ℕ => 2 ^ e) heq.symm
      _ = _ := by rw [pow_succ]; ring
  rw [hp]
  exact Nat.mul_lt_mul_of_pos_left hpred (by decide)

theorem chosen_q_ge_two (m : ℕ) (hm : 2 ≤ m) : 2 ≤ m * m := by nlinarith

/-- A concrete finite estimate stronger than merely an asymptotic
`1/4-o(1)` coefficient. -/
theorem chosen_gapFactor_lower (m : ℕ) (hm : 2 ≤ m) :
    (m : ℚ) / 4 - 1 / 2 ≤ gapFactor m (chosenExponent m) (m * m) := by
  have hmQ : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hp : (m : ℚ) * m ≤ (2 : ℚ) ^ chosenExponent m := by
    exact_mod_cast chosen_cells_lower m
  have hden : (0 : ℚ) < (4 * (2 : ℚ) ^ chosenExponent m + m) * ((m : ℚ) * m + m) := by
    positivity
  unfold gapFactor
  push_cast
  apply (le_div_iff₀ hden).mpr
  have hs : (0 : ℚ) ≤ ((2 : ℚ) ^ chosenExponent m - (m : ℚ) * m) * (4 * (m : ℚ) * m + 8 * m) :=
    mul_nonneg (sub_nonneg.mpr hp) (by positivity)
  have hpoly : (0 : ℚ) ≤ 3 * (m : ℚ) ^ 4 + 9 * (m : ℚ) ^ 3 + 2 * (m : ℚ) * m := by positivity
  nlinarith

theorem log_request_count (m : ℕ) :
    Real.logb 2 (((Fintype.card (Request m) + 1 : ℕ) : ℝ)) = m := by
  have hp : 1 ≤ (2 : ℕ) ^ m := Nat.succ_le_of_lt (by positivity)
  have hc : Fintype.card (Request m) + 1 = 2 ^ m := by rw [request_count]; omega
  rw [hc, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
  norm_num

/-- The new logarithmic lower bound in the complete natural graph LP. -/
theorem chosen_gap_comparison (m : ℕ) (hm : 2 ≤ m)
    (routing : (graphData m (chosenExponent m) (m * m) (by nlinarith)).toInstance.IntegralRouting) :
    ((m : ℚ) / 4 - 1 / 2) *
      ((graphData m (chosenExponent m) (m * m) (by nlinarith)).toInstance.buyingCost
        (uniformSolution m (chosenExponent m) (m * m) (by nlinarith)) +
       (graphData m (chosenExponent m) (m * m) (by nlinarith)).toInstance.rentalCost
        (uniformSolution m (chosenExponent m) (m * m) (by nlinarith))) ≤
      (graphData m (chosenExponent m) (m * m) (by nlinarith)).toInstance.integralBuyingCost routing +
      (graphData m (chosenExponent m) (m * m) (by nlinarith)).toInstance.integralRentalCost routing := by
  have hq := chosen_q_ge_two m hm
  have hpos := uniform_cost_pos m (chosenExponent m) (m * m) (by nlinarith)
  exact (mul_le_mul_of_nonneg_right (chosen_gapFactor_lower m hm) hpos.le).trans
    (gap_comparison m (chosenExponent m) (m * m) hq routing)

/-- Real-logarithm statement matching the asymptotic notation of the paper. -/
theorem logarithmic_gap_comparison (m : ℕ) (hm : 2 ≤ m)
    (routing : (graphData m (chosenExponent m) (m * m) (by nlinarith)).toInstance.IntegralRouting) :
    ((1 / 4 : ℝ) * Real.logb 2 (((Fintype.card (Request m) + 1 : ℕ) : ℝ)) - 1 / 2) *
      (((graphData m (chosenExponent m) (m * m) (by nlinarith)).toInstance.buyingCost
        (uniformSolution m (chosenExponent m) (m * m) (by nlinarith)) +
       (graphData m (chosenExponent m) (m * m) (by nlinarith)).toInstance.rentalCost
        (uniformSolution m (chosenExponent m) (m * m) (by nlinarith)) : ℚ) : ℝ) ≤
      (((graphData m (chosenExponent m) (m * m) (by nlinarith)).toInstance.integralBuyingCost routing +
       (graphData m (chosenExponent m) (m * m) (by nlinarith)).toInstance.integralRentalCost routing : ℚ) : ℝ) := by
  rw [log_request_count]
  have h := chosen_gap_comparison m hm routing
  have hR := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hR ⊢
  nlinarith

/-- A self-contained existential integrality-gap witness with an actual graph,
edge-only resources, a common sink, feasible integral routes, and a positive
feasible fractional solution. -/
theorem edge_gap_exists (m : ℕ) (hm : 2 ≤ m) :
    ∃ D : GraphData,
      D.requestCount = 2 ^ m - 1 ∧
      (∀ a, ∃ e, D.location a = Sum.inr e) ∧
      (∃ r, ∀ i, D.target i = r) ∧
      Nonempty D.toInstance.IntegralRouting ∧
      ∃ f : D.toInstance.FractionalSolution,
        D.toInstance.Feasible f ∧ 0 < D.toInstance.buyingCost f + D.toInstance.rentalCost f ∧
        ∀ routing : D.toInstance.IntegralRouting,
          ((m : ℚ) / 4 - 1 / 2) * (D.toInstance.buyingCost f + D.toInstance.rentalCost f) ≤
            D.toInstance.integralBuyingCost routing + D.toInstance.integralRentalCost routing := by
  have hq : 0 < m * m := by nlinarith
  let D := graphData m (chosenExponent m) (m * m) hq
  obtain ⟨hcount, hedge, hsink⟩ := graph_scope m (chosenExponent m) (m * m) hq
  refine ⟨D, hcount, hedge, hsink, integralRouting_nonempty _ _ _ hq,
    uniformSolution _ _ _ hq, uniform_feasible _ _ _ hq, uniform_cost_pos _ _ _ hq, ?_⟩
  intro routing
  exact chosen_gap_comparison m hm routing

end BuyAtBulkTight.LowerBound.EdgeGap
