import BuyAtBulkTight.Solver.SequentialParameters
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log

/-!
# Integer evaluation of the paper's binary-logarithmic sweep count

The existing natural-log variant is retained. This module gives the literal
binary-logarithmic formula of Algorithm 4 without evaluating real logarithms
when choosing the number of iterations.
-/

set_option autoImplicit false

namespace BuyAtBulkTight.Solver.Sequential

/-- The paper's iteration count, evaluated entirely with natural arithmetic. -/
def paperSweepCount (M K : ℕ) : ℕ := K ^ 2 * Nat.clog 2 (2 * M)

theorem paperSweepCount_eq (M K : ℕ) :
    paperSweepCount M K = K ^ 2 * ⌈Real.log (2 * (M : ℝ)) / Real.log 2⌉₊ := by
  unfold paperSweepCount
  congr 1
  rw [← Real.natCeil_logb_natCast 2 (2 * M)]
  simp [Real.logb]

theorem paperSweepCount_pos {M K : ℕ} (hM : 0 < M) (hK : 0 < K) :
    0 < paperSweepCount M K := by
  exact Nat.mul_pos (pow_pos hK _) (Nat.clog_pos (by decide) (by omega))

theorem natural_log_le_binary_ceiling {M : ℕ} (hM : 0 < M) :
    Real.log (2 * (M : ℝ)) ≤ (Nat.clog 2 (2 * M) : ℝ) := by
  have bound : 2 * (M : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (2 * M) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2 * M)
  have positive : 0 < 2 * (M : ℝ) := by positivity
  have logBound := Real.log_le_log positive bound
  rw [Real.log_pow] at logBound
  have logTwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  calc
    _ ≤ (Nat.clog 2 (2 * M) : ℝ) * Real.log 2 := logBound
    _ ≤ (Nat.clog 2 (2 * M) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left logTwo (by positivity)
    _ = _ := mul_one _

/-- The literal paper count meets the natural-log horizon used in convergence. -/
theorem paperSweepCount_horizon {M K : ℕ} (hM : 0 < M) (hK : 0 < K) :
    Real.log (2 * (M : ℝ)) ≤ (paperSweepCount M K : ℝ) * ((1 : ℝ) / K) ^ 2 := by
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have identity : (paperSweepCount M K : ℝ) * ((1 : ℝ) / K) ^ 2 =
      (Nat.clog 2 (2 * M) : ℝ) := by
    simp only [paperSweepCount, Nat.cast_mul, Nat.cast_pow]
    field_simp [hk]
  rw [identity]
  exact natural_log_le_binary_ceiling hM

/-- A bit-length upper bound on the count, independent of a real-log evaluator. -/
theorem paperSweepCount_le (M K : ℕ) :
    paperSweepCount M K ≤ K ^ 2 * (Nat.log 2 (2 * M) + 1) := by
  apply Nat.mul_le_mul_left
  exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) (2 * M)).le

end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.paperSweepCount_eq
#print axioms BuyAtBulkTight.Solver.Sequential.paperSweepCount_horizon
