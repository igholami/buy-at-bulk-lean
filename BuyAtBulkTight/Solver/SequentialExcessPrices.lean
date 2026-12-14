import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
Scalar complementary-slackness algebra for two parallel resource arcs.
The cheap arc carries min(x,y), and the expensive arc carries (y-x)⁺.
Residual potential inequalities determine a price in [0,beta] and give
the exact work and excess identities used by the flow oracle.
-/

noncomputable section
namespace BuyAtBulkTight.Solver.Sequential

def excessPrice (rental potentialDifference : ℝ) : ℝ :=
  max (potentialDifference-rental) 0

theorem excessPrice_nonnegative (rental potentialDifference : ℝ) :
    0 ≤ excessPrice rental potentialDifference := le_max_right _ _

theorem excessPrice_le_penalty {rental potentialDifference penalty : ℝ}
    (nonnegative : 0 ≤ penalty) (upper : potentialDifference ≤ rental+penalty) :
    excessPrice rental potentialDifference ≤ penalty := by
  unfold excessPrice
  exact max_le (by linarith only [upper]) nonnegative

theorem excessPrice_eq_zero_of_unused_cheap {opening load rental potentialDifference : ℝ}
    (unused : min opening load < opening → potentialDifference ≤ rental)
    (less : load < opening) : excessPrice rental potentialDifference = 0 := by
  have bound := unused (by simpa only [min_eq_right less.le] using less)
  exact max_eq_right (sub_nonpos.mpr bound)

theorem excessPrice_load_identity {opening load rental potentialDifference penalty : ℝ}
    (load_nonnegative : 0 ≤ load) (penalty_nonnegative : 0 ≤ penalty)
    (cheap_used : 0 < min opening load → rental ≤ potentialDifference)
    (expensive_used : 0 < max (load-opening) 0 → rental+penalty ≤ potentialDifference) :
    (rental+excessPrice rental potentialDifference)*load = potentialDifference*load := by
  by_cases zero : load = 0
  · simp only [zero,mul_zero]
  · have positive : 0 < load := lt_of_le_of_ne load_nonnegative (Ne.symm zero)
    have bound : rental ≤ potentialDifference := by
      by_cases cheap : load ≤ opening
      · exact cheap_used (by simpa only [min_eq_right cheap] using positive)
      · have expensive : 0 < max (load-opening) 0 :=
          (sub_pos.mpr (lt_of_not_ge cheap)).trans_le (le_max_left _ _)
        have price_bound := expensive_used expensive
        linarith only [price_bound,penalty_nonnegative]
    unfold excessPrice
    rw [max_eq_left (sub_nonneg.mpr bound)]
    ring

theorem excessPrice_excess_identity {opening load rental potentialDifference penalty : ℝ}
    (penalty_nonnegative : 0 ≤ penalty)
    (cheap_unused : min opening load < opening → potentialDifference ≤ rental)
    (upper : potentialDifference ≤ rental+penalty)
    (expensive_used : 0 < max (load-opening) 0 → rental+penalty ≤ potentialDifference) :
    excessPrice rental potentialDifference*(load-opening) = penalty*max (load-opening) 0 := by
  by_cases expensive : opening < load
  · have positive : 0 < max (load-opening) 0 :=
      (sub_pos.mpr expensive).trans_le (le_max_left _ _)
    have equality := le_antisymm upper (expensive_used positive)
    have price : excessPrice rental potentialDifference = penalty := by
      unfold excessPrice
      rw [equality]
      have difference : rental+penalty-rental = penalty := by ring
      rw [difference,max_eq_left penalty_nonnegative]
    rw [price,max_eq_left (sub_nonneg.mpr expensive.le)]
  · have cheap : load ≤ opening := le_of_not_gt expensive
    by_cases equal : load = opening
    · simp only [equal,sub_self,mul_zero,max_self]
    · have less := lt_of_le_of_ne cheap equal
      rw [excessPrice_eq_zero_of_unused_cheap cheap_unused less,
        max_eq_right (sub_nonpos.mpr cheap),zero_mul,mul_zero]

/-- The exact scalar identities required after the split-resource network's
primal and residual-potential inequalities have been established. -/
theorem excess_price_identities {opening load rental potentialDifference penalty : ℝ}
    (_opening_nonnegative : 0 ≤ opening) (load_nonnegative : 0 ≤ load)
    (penalty_nonnegative : 0 ≤ penalty)
    (cheap_unused : min opening load < opening → potentialDifference ≤ rental)
    (cheap_used : 0 < min opening load → rental ≤ potentialDifference)
    (upper : potentialDifference ≤ rental+penalty)
    (expensive_used : 0 < max (load-opening) 0 → rental+penalty ≤ potentialDifference) :
    0 ≤ excessPrice rental potentialDifference ∧
      excessPrice rental potentialDifference ≤ penalty ∧
      (rental+excessPrice rental potentialDifference)*load = potentialDifference*load ∧
      excessPrice rental potentialDifference*(load-opening) = penalty*max (load-opening) 0 :=
  ⟨excessPrice_nonnegative _ _,excessPrice_le_penalty penalty_nonnegative upper,
    excessPrice_load_identity load_nonnegative penalty_nonnegative cheap_used expensive_used,
    excessPrice_excess_identity penalty_nonnegative cheap_unused upper expensive_used⟩

#print axioms excess_price_identities

end BuyAtBulkTight.Solver.Sequential
