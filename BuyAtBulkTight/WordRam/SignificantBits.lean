import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leading significant bits of an arbitrary-precision natural

The definitions retain the leading `precision` bits and record the number
of discarded low bits.  Upward rounding adds a carry exactly when a discarded
bit is nonzero.  No real logarithm, choice, or arithmetic on a desired output
occurs in the computation.  The estimates are the two integer-input steps
of the arbitrary-precision rounding in Section 13 of the tight paper.
-/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

def discardedBits (precision n : ℕ) : ℕ := n.size - precision

def leadingDown (precision n : ℕ) : ℕ := n / 2 ^ discardedBits precision n

def leadingUp (precision n : ℕ) : ℕ :=
  leadingDown precision n + if n % 2 ^ discardedBits precision n = 0 then 0 else 1

def reconstructDown (precision n : ℕ) : ℕ :=
  leadingDown precision n * 2 ^ discardedBits precision n

def reconstructUp (precision n : ℕ) : ℕ :=
  leadingUp precision n * 2 ^ discardedBits precision n

def roundingFactor (precision : ℕ) : ℚ := 1 + 1 / (2 : ℚ) ^ (precision - 1)

theorem leadingDown_eq_shiftRight (precision n : ℕ) :
    leadingDown precision n = n >>> discardedBits precision n := by
  rw [Nat.shiftRight_eq_div_pow]
  rfl

@[simp] theorem discardedBits_zero (precision : ℕ) : discardedBits precision 0 = 0 := by
  simp [discardedBits]

@[simp] theorem leadingDown_zero (precision : ℕ) : leadingDown precision 0 = 0 := by
  simp [leadingDown]

@[simp] theorem leadingUp_zero (precision : ℕ) : leadingUp precision 0 = 0 := by
  simp [leadingUp]

@[simp] theorem reconstructDown_zero (precision : ℕ) : reconstructDown precision 0 = 0 := by
  simp [reconstructDown]

@[simp] theorem reconstructUp_zero (precision : ℕ) : reconstructUp precision 0 = 0 := by
  simp [reconstructUp]

theorem discardedBits_le (precision n : ℕ) : discardedBits precision n ≤ n.size :=
  Nat.sub_le _ _

theorem reconstructDown_le (precision n : ℕ) : reconstructDown precision n ≤ n :=
  Nat.div_mul_le_self _ _

theorem reconstructDown_add_remainder (precision n : ℕ) :
    reconstructDown precision n + n % 2 ^ discardedBits precision n = n := by
  simpa only [reconstructDown, leadingDown, Nat.mul_comm, Nat.add_comm] using
    Nat.mod_add_div n (2 ^ discardedBits precision n)

theorem le_reconstructUp (precision n : ℕ) : n ≤ reconstructUp precision n := by
  have split := reconstructDown_add_remainder precision n
  have small := Nat.mod_lt n (Nat.two_pow_pos (discardedBits precision n))
  unfold reconstructUp leadingUp
  split_ifs with exactBits
  · simp only [Nat.add_zero]
    simpa only [exactBits, Nat.add_zero, reconstructDown] using split.symm.le
  · rw [Nat.add_mul, Nat.one_mul]
    change n ≤ reconstructDown precision n + 2 ^ discardedBits precision n
    omega

theorem reconstructUp_le_add (precision n : ℕ) :
    reconstructUp precision n ≤ n + 2 ^ discardedBits precision n := by
  have lower := reconstructDown_le precision n
  unfold reconstructUp leadingUp
  split_ifs
  · simpa only [Nat.add_zero, reconstructDown] using
      lower.trans (Nat.le_add_right _ _)
  · rw [Nat.add_mul, Nat.one_mul]
    change reconstructDown precision n + 2 ^ discardedBits precision n ≤ _
    omega

theorem exact_of_no_discard (precision n : ℕ) (zero : discardedBits precision n = 0) :
    reconstructDown precision n = n ∧ reconstructUp precision n = n := by
  simp [reconstructDown, reconstructUp, leadingUp, leadingDown, zero, Nat.mod_one]

theorem leadingDown_lt (precision n : ℕ) : leadingDown precision n < 2 ^ precision := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [← pow_add]
  have bound : n.size ≤ precision + discardedBits precision n := by
    unfold discardedBits
    omega
  exact (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) bound)

theorem leadingUp_le (precision n : ℕ) : leadingUp precision n ≤ 2 ^ precision := by
  have bound := leadingDown_lt precision n
  unfold leadingUp
  split_ifs <;> omega

theorem leadingDown_large (precision n : ℕ) (hp : 0 < precision)
    (discard : 0 < discardedBits precision n) :
    2 ^ (precision - 1) ≤ leadingDown precision n := by
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
  rw [← pow_add]
  apply Nat.lt_size.mp
  unfold discardedBits at discard ⊢
  omega

theorem leadingDown_pos (precision n : ℕ) (hp : 0 < precision) (hn : 0 < n) :
    0 < leadingDown precision n := by
  by_cases zero : discardedBits precision n = 0
  · simpa [leadingDown, zero] using hn
  · exact (Nat.two_pow_pos _).trans_le (leadingDown_large precision n hp (by omega))

theorem leadingUp_pos (precision n : ℕ) (hp : 0 < precision) (hn : 0 < n) :
    0 < leadingUp precision n := by
  have positive := leadingDown_pos precision n hp hn
  unfold leadingUp
  omega

theorem reconstructDown_pos (precision n : ℕ) (hp : 0 < precision) (hn : 0 < n) :
    0 < reconstructDown precision n :=
  Nat.mul_pos (leadingDown_pos precision n hp hn) (Nat.two_pow_pos _)

theorem reconstructUp_relative_nat (precision n : ℕ) (hp : 0 < precision) :
    reconstructUp precision n * 2 ^ (precision - 1) ≤ n * (2 ^ (precision - 1) + 1) := by
  by_cases zero : discardedBits precision n = 0
  · rw [(exact_of_no_discard precision n zero).2]
    nlinarith
  · have leading := leadingDown_large precision n hp (by omega)
    have lower := reconstructDown_le precision n
    have error := reconstructUp_le_add precision n
    have step : 2 ^ discardedBits precision n * 2 ^ (precision - 1) ≤ n := by
      calc
        _ ≤ leadingDown precision n * 2 ^ discardedBits precision n := by
          nlinarith [Nat.zero_le (2 ^ discardedBits precision n)]
        _ ≤ n := lower
    have multiplied := Nat.mul_le_mul_right (2 ^ (precision - 1)) error
    nlinarith

theorem reconstructDown_relative_nat (precision n : ℕ) (hp : 0 < precision) :
    n * 2 ^ (precision - 1) ≤
      reconstructDown precision n * (2 ^ (precision - 1) + 1) := by
  by_cases zero : discardedBits precision n = 0
  · rw [(exact_of_no_discard precision n zero).1]
    nlinarith
  · have leading := leadingDown_large precision n hp (by omega)
    have split := reconstructDown_add_remainder precision n
    have small := Nat.mod_lt n (Nat.two_pow_pos (discardedBits precision n))
    have step : 2 ^ discardedBits precision n * 2 ^ (precision - 1) ≤
        reconstructDown precision n := by
      unfold reconstructDown
      nlinarith [Nat.zero_le (2 ^ discardedBits precision n)]
    nlinarith [Nat.zero_le (2 ^ (precision - 1))]

theorem reconstructUp_relative (precision n : ℕ) (hp : 0 < precision) :
    (reconstructUp precision n : ℚ) ≤ roundingFactor precision * n := by
  have bound := reconstructUp_relative_nat precision n hp
  have castBound : (reconstructUp precision n : ℚ) * (2 : ℚ) ^ (precision - 1) ≤
      (n : ℚ) * ((2 : ℚ) ^ (precision - 1) + 1) := by exact_mod_cast bound
  unfold roundingFactor
  have positive : (0 : ℚ) < (2 : ℚ) ^ (precision - 1) := by positivity
  have divided := (le_div_iff₀ positive).mpr castBound
  convert divided using 1
  field_simp

theorem reconstructDown_relative (precision n : ℕ) (hp : 0 < precision) :
    (n : ℚ) ≤ roundingFactor precision * reconstructDown precision n := by
  have bound := reconstructDown_relative_nat precision n hp
  have castBound : (n : ℚ) * (2 : ℚ) ^ (precision - 1) ≤
      (reconstructDown precision n : ℚ) * ((2 : ℚ) ^ (precision - 1) + 1) := by
    exact_mod_cast bound
  unfold roundingFactor
  have positive : (0 : ℚ) < (2 : ℚ) ^ (precision - 1) := by positivity
  have divided := (le_div_iff₀ positive).mpr castBound
  convert divided using 1
  field_simp

end BuyAtBulkTight.WordRam
