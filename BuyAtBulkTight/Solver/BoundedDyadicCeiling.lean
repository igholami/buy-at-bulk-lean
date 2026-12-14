import BuyAtBulkTight.Solver.SequentialIntegerUpdates
import BuyAtBulkTight.WordRam.Dyadic

/-!
# Cutoff and upward integer rounding without large exponent shifts

The argument `n` is the product of a short input mantissa and the cost
scale. Before shifting left, the exponent is compared with the cutoff's
bit length. Before shifting right, it is compared with the numerator's
bit length. Thus every shift actually evaluated has a bounded exponent.
-/
set_option autoImplicit false
namespace BuyAtBulkTight.Solver.BoundedDyadicCeiling
open BuyAtBulkTight.Solver.Sequential.IntegerUpdates

noncomputable def value (n : ℕ) (e : ℤ) : ℝ := (n : ℝ) * (2 : ℝ) ^ e

/-- `none` deletes a coefficient above the cutoff. Every retained value is
rounded upward exactly, including positive values below one and exact zero. -/
def compute (cap n : ℕ) : ℤ → Option ℕ
  | .ofNat e =>
      if n = 0 then some 0 else
      if cap.size ≤ e then none else
      let x := n * 2 ^ e
      if x ≤ cap then some x else none
  | .negSucc e =>
      if n = 0 then some 0 else
      let x := if n.size ≤ e + 1 then 1 else ceilDiv n (2 ^ (e + 1))
      if x ≤ cap then some x else none

theorem value_nonneg (n : ℕ) (e : ℤ) : 0 ≤ value n e := by
  unfold value
  positivity

theorem value_pos {n : ℕ} (hn : 0 < n) (e : ℤ) : 0 < value n e := by
  unfold value
  positivity

theorem value_negative (n e : ℕ) :
    value n (.negSucc e) = (n : ℝ) / (2 ^ (e + 1) : ℕ) := by
  simp [value, zpow_negSucc, pow_succ, div_eq_mul_inv]

theorem large_positive {cap n e : ℕ} (hn : 0 < n) (large : cap.size ≤ e) :
    cap < n * 2 ^ e := by
  have first := Nat.lt_size_self cap
  have power := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) large
  have factor : 2 ^ e ≤ n * 2 ^ e := by
    have := Nat.mul_le_mul_right (2 ^ e) (show 1 ≤ n by omega)
    simpa only [one_mul] using this
  exact first.trans_le (power.trans factor)

theorem small_negative_ceil {n e : ℕ} (hn : 0 < n) (small : n.size ≤ e + 1) :
    ⌈value n (.negSucc e)⌉₊ = 1 := by
  have power : n < 2 ^ (e + 1) := Nat.size_le.mp small
  have powerR : (n : ℝ) ≤ (2 ^ (e + 1) : ℕ) := by exact_mod_cast power.le
  apply Nat.le_antisymm
  · apply Nat.ceil_le.mpr
    rw [value_negative]
    simpa only [Nat.cast_one] using
      (div_le_one (by positivity : (0 : ℝ) < (2 ^ (e + 1) : ℕ))).mpr powerR
  · exact Nat.succ_le_iff.mpr (Nat.lt_ceil.mpr (by simpa using value_pos hn (.negSucc e)))

/-- Exact agreement with the mathematical ceiling and cutoff. -/
theorem compute_spec (cap n : ℕ) (e : ℤ) :
    compute cap n e = if ⌈value n e⌉₊ ≤ cap then some ⌈value n e⌉₊ else none := by
  cases e with
  | ofNat k =>
    by_cases zero : n = 0
    · simp [compute, value, zero]
    have rounded : ⌈value n (.ofNat k)⌉₊ = n * 2 ^ k := by
      have cast : value n (.ofNat k) = ((n * 2 ^ k : ℕ) : ℝ) := by
        simp [value, Nat.cast_mul, Nat.cast_pow]
      rw [cast, Nat.ceil_natCast]
    rw [rounded]
    by_cases large : cap.size ≤ k
    · have bound := large_positive (Nat.pos_of_ne_zero zero) large
      simp [compute, zero, large, not_le.mpr bound]
    · simp [compute, zero, large]
  | negSucc k =>
    by_cases zero : n = 0
    · simp [compute, value, zero]
    have rounded : ⌈value n (.negSucc k)⌉₊ =
        if n.size ≤ k + 1 then 1 else ceilDiv n (2 ^ (k + 1)) := by
      split_ifs with small
      · exact small_negative_ceil (Nat.pos_of_ne_zero zero) small
      · rw [value_negative]
        exact (ceilDiv_eq_natCeil n (Nat.two_pow_pos _)).symm
    rw [rounded]
    simp only [compute, ite_eq_right zero]

theorem compute_none_iff (cap n : ℕ) (e : ℤ) :
    compute cap n e = none ↔ (cap : ℝ) < value n e := by
  rw [compute_spec]
  split_ifs with within
  · simp only [reduceCtorEq, false_iff]
    exact not_lt_of_ge (Nat.ceil_le.mp within)
  · simp only [true_iff]
    exact lt_of_not_ge (fun h => within (Nat.ceil_le.mpr h))

theorem compute_some_iff (cap n k : ℕ) (e : ℤ) :
    compute cap n e = some k ↔ k = ⌈value n e⌉₊ ∧ value n e ≤ cap := by
  rw [compute_spec]
  split_ifs with within
  · simp only [Option.some.injEq]
    constructor
    · intro equal
      exact ⟨equal.symm, Nat.ceil_le.mp within⟩
    · exact fun h => h.1.symm
  · constructor
    · intro impossible
      cases impossible
    · intro h
      exact False.elim (within (Nat.ceil_le.mpr h.2))

@[simp] theorem compute_zero (cap : ℕ) (e : ℤ) : compute cap 0 e = some 0 := by
  cases e <;> simp [compute]

theorem output_le {cap n k : ℕ} {e : ℤ} (returned : compute cap n e = some k) : k ≤ cap := by
  obtain ⟨equal, within⟩ := (compute_some_iff cap n k e).mp returned
  rw [equal]
  exact Nat.ceil_le.mpr within

theorem output_zero_iff {cap n k : ℕ} {e : ℤ} (returned : compute cap n e = some k) :
    k = 0 ↔ n = 0 := by
  constructor
  · intro zero
    have equal := ((compute_some_iff cap n k e).mp returned).1
    rw [zero] at equal
    by_contra nonzero
    have positive : 0 < ⌈value n e⌉₊ := Nat.lt_ceil.mpr (by
      simpa only [Nat.cast_zero] using (value_pos (Nat.pos_of_ne_zero nonzero) e))
    omega
  · intro zero
    subst n
    exact Option.some.inj (returned.symm.trans (compute_zero cap e))

/-- The positive-exponent multiplication performed after its guard fits
in the sum of the input numerator and cutoff word budgets. -/
theorem positive_intermediate_lt {cap n e wn wc : ℕ}
    (numerator : n < 2 ^ wn) (cutoff : cap < 2 ^ wc) (guard : ¬ cap.size ≤ e) :
    e < wc ∧ n * 2 ^ e < 2 ^ (wn + wc) := by
  have size : cap.size ≤ wc := Nat.size_le.mpr cutoff
  have exponent : e < wc := by omega
  refine ⟨exponent, ?_⟩
  calc
    _ < 2 ^ wn * 2 ^ e := Nat.mul_lt_mul_of_pos_right numerator (Nat.two_pow_pos _)
    _ ≤ 2 ^ wn * 2 ^ wc := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) exponent.le)
    _ = _ := (pow_add 2 wn wc).symm

/-- In the negative branch, the shift and addition used by the integer
ceiling are bounded independently of the original exponent magnitude. -/
theorem negative_intermediate_lt {n e wn : ℕ}
    (numerator : n < 2 ^ wn) (guard : ¬ n.size ≤ e + 1) :
    e + 1 < wn ∧ 2 ^ (e + 1) < 2 ^ wn ∧ n + 2 ^ (e + 1) - 1 < 2 ^ (wn + 1) := by
  have size : n.size ≤ wn := Nat.size_le.mpr numerator
  have exponent : e + 1 < wn := by omega
  have power := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) exponent
  refine ⟨exponent, power, ?_⟩
  rw [pow_succ]
  omega

end BuyAtBulkTight.Solver.BoundedDyadicCeiling

#print axioms BuyAtBulkTight.Solver.BoundedDyadicCeiling.compute_spec
#print axioms BuyAtBulkTight.Solver.BoundedDyadicCeiling.positive_intermediate_lt
#print axioms BuyAtBulkTight.Solver.BoundedDyadicCeiling.negative_intermediate_lt
