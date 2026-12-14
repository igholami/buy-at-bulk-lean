import BuyAtBulkTight.Solver.PriceWeights
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.BigOperators

set_option autoImplicit false

/-! Integer representations of the actual reciprocal-step multiplicative weights. -/
noncomputable section
namespace BuyAtBulkTight.Solver.WeightEncoding
open scoped BigOperators

def integerWeight (k T a : ℕ) : ℕ := (k + 1) ^ a * k ^ (T - a)

theorem integerWeight_pos (k T a : ℕ) (hk : 0 < k) : 0 < integerWeight k T a :=
  Nat.mul_pos (pow_pos (Nat.succ_pos k) _) (pow_pos hk _)

theorem integerWeight_le (k T a : ℕ) (ha : a ≤ T) : integerWeight k T a ≤ (k + 1) ^ T := by
  calc
    _ ≤ (k + 1) ^ a * (k + 1) ^ (T - a) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le ha]

theorem integerWeight_cast (R : Type*) [Field R] [CharZero R]
    (k T a : ℕ) (hk : 0 < k) (ha : a ≤ T) :
    (integerWeight k T a : R) = (k : R) ^ T * (1 + 1 / (k : R)) ^ a := by
  have hkn : (k : R) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hbase : (1 : R) + 1 / (k : R) = ((k : R) + 1) / (k : R) := by
    field_simp
  have hpower : (k : R) ^ T = (k : R) ^ a * (k : R) ^ (T - a) := by
    rw [← pow_add, Nat.add_sub_of_le ha]
  simp only [integerWeight, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [hbase, div_pow, hpower]
  field_simp
  <;> ring

theorem integerWeight_ratio (R : Type*) [Field R] [CharZero R]
    (k T a : ℕ) (hk : 0 < k) (ha : a ≤ T) :
    (integerWeight k T a : R) / (k : R) ^ T = (1 + 1 / (k : R)) ^ a := by
  have hkn : (k : R) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  rw [integerWeight_cast R k T a hk ha]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hkn)

theorem integerWeight_size (k T a : ℕ) (ha : a ≤ T) :
    (integerWeight k T a).size ≤ T * (k + 1).size + 1 := by
  have hp : (k + 1) ^ T ≤ 2 ^ (T * (k + 1).size) := by
    calc
      _ ≤ (2 ^ (k + 1).size) ^ T := Nat.pow_le_pow_left (Nat.lt_size_self _).le _
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  have hs := Nat.size_le_size ((integerWeight_le k T a ha).trans hp)
  rwa [Nat.size_pow] at hs

theorem commonDenominator_size (k T : ℕ) : (k ^ T).size ≤ T * k.size + 1 := by
  have hp : k ^ T ≤ 2 ^ (T * k.size) := by
    calc
      _ ≤ (2 ^ k.size) ^ T := Nat.pow_le_pow_left (Nat.lt_size_self _).le _
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  have hs := Nat.size_le_size hp
  rwa [Nat.size_pow] at hs

variable {h : ℕ}

theorem count_le_rounds (used : ℕ → Fin h → Bool) (t : ℕ) (i : Fin h) :
    PriceWeights.count used t i ≤ t := by
  calc
    _ ≤ ∑ _s ∈ Finset.range t, 1 := by
      apply Finset.sum_le_sum
      intro s _
      split_ifs <;> omega
    _ = _ := by simp

def scaledWeight (k T : ℕ) (used : ℕ → Fin h → Bool) (t : ℕ) (i : Fin h) : ℕ :=
  integerWeight k T (PriceWeights.count used t i)

theorem scaledWeight_pos (k T : ℕ) (hk : 0 < k) (used : ℕ → Fin h → Bool) (t : ℕ) (i : Fin h) :
    0 < scaledWeight k T used t i := integerWeight_pos _ _ _ hk

theorem scaledWeight_le (k T : ℕ) (used : ℕ → Fin h → Bool) (t : ℕ) (ht : t ≤ T) (i : Fin h) :
    scaledWeight k T used t i ≤ (k + 1) ^ T :=
  integerWeight_le k T _ ((count_le_rounds used t i).trans ht)

theorem scaledWeight_size (k T : ℕ) (used : ℕ → Fin h → Bool) (t : ℕ) (ht : t ≤ T) (i : Fin h) :
    (scaledWeight k T used t i).size ≤ T * (k + 1).size + 1 :=
  integerWeight_size k T _ ((count_le_rounds used t i).trans ht)

theorem scaledWeight_real (k T : ℕ) (hk : 0 < k) (used : ℕ → Fin h → Bool)
    (t : ℕ) (ht : t ≤ T) (i : Fin h) :
    (scaledWeight k T used t i : ℝ) =
      (k : ℝ) ^ T * PriceWeights.weight (1 / (k : ℝ)) used t i :=
  integerWeight_cast ℝ k T _ hk ((count_le_rounds used t i).trans ht)

def rationalWeight (k : ℕ) (used : ℕ → Fin h → Bool) (t : ℕ) (i : Fin h) : ℚ :=
  (1 + 1 / (k : ℚ)) ^ PriceWeights.count used t i

@[simp] theorem rationalWeight_cast (k : ℕ) (used : ℕ → Fin h → Bool) (t : ℕ) (i : Fin h) :
    (rationalWeight k used t i : ℝ) = PriceWeights.weight (1 / (k : ℝ)) used t i := by
  simp [rationalWeight, PriceWeights.weight]

theorem scaledWeight_rational (k T : ℕ) (hk : 0 < k) (used : ℕ → Fin h → Bool)
    (t : ℕ) (ht : t ≤ T) (i : Fin h) :
    (scaledWeight k T used t i : ℚ) / (k : ℚ) ^ T = rationalWeight k used t i :=
  integerWeight_ratio ℚ k T _ hk ((count_le_rounds used t i).trans ht)

end BuyAtBulkTight.Solver.WeightEncoding
