import BuyAtBulkTight.WordRam.Dyadic

/-!
# The three-step input rounding of Section 13

Round the numerator's leading bits upward, the denominator's leading bits
downward, and their short quotient upward.  The discarded exponents are
added to the result's stored exponent; they are not expanded by the rounder.
The raw integer interface also covers unreduced input fractions.
-/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

theorem roundingFactor_ge_one (precision : ℕ) : 1 ≤ roundingFactor precision := by
  unfold roundingFactor
  exact le_add_of_nonneg_right (by positivity)

theorem roundingFactor_pos (precision : ℕ) : 0 < roundingFactor precision :=
  (by norm_num : (0 : ℚ) < 1).trans_le (roundingFactor_ge_one precision)

def inputExponent (precision n d : ℕ) : ℤ :=
  (discardedBits precision n : ℤ) - discardedBits precision d

def roundRatio (precision n d : ℕ) : Dyadic :=
  if n = 0 then Dyadic.zero else
    (roundQuotient precision (leadingUp precision n) (leadingDown precision d)).shift
      (inputExponent precision n d)

@[simp] theorem roundRatio_zero (precision d : ℕ) : roundRatio precision 0 d = Dyadic.zero := by
  simp [roundRatio]

theorem inputExponent_value (precision n d : ℕ) :
    (2 : ℚ) ^ inputExponent precision n d =
      (2 : ℚ) ^ discardedBits precision n / (2 : ℚ) ^ discardedBits precision d := by
  simp only [inputExponent, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]

theorem prefix_ratio_shift (precision n d : ℕ) :
    ((leadingUp precision n : ℚ) / leadingDown precision d) *
        (2 : ℚ) ^ inputExponent precision n d =
      (reconstructUp precision n : ℚ) / reconstructDown precision d := by
  rw [inputExponent_value, div_mul_div_comm]
  simp only [reconstructUp, reconstructDown, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem prefix_ratio_bounds (precision n d : ℕ) (hp : 0 < precision) (hd : 0 < d) :
    (n : ℚ) / d ≤ (reconstructUp precision n : ℚ) / reconstructDown precision d ∧
      (reconstructUp precision n : ℚ) / reconstructDown precision d ≤
        roundingFactor precision ^ 2 * ((n : ℚ) / d) := by
  have dpos : (0 : ℚ) < d := by exact_mod_cast hd
  have downPos : (0 : ℚ) < reconstructDown precision d := by
    exact_mod_cast reconstructDown_pos precision d hp hd
  have upLower : (n : ℚ) ≤ reconstructUp precision n := by
    exact_mod_cast le_reconstructUp precision n
  have downUpper : (reconstructDown precision d : ℚ) ≤ d := by
    exact_mod_cast reconstructDown_le precision d
  have upUpper := reconstructUp_relative precision n hp
  have downLower := reconstructDown_relative precision d hp
  have factorPos := roundingFactor_pos precision
  have npos : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  constructor
  · exact (div_le_div_of_nonneg_right upLower dpos.le).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) downPos downUpper)
  · apply (div_le_iff₀ downPos).mpr
    have scaled := mul_le_mul_of_nonneg_left downLower
      (mul_nonneg factorPos.le (div_nonneg npos dpos.le))
    have equal : (roundingFactor precision * ((n : ℚ) / d)) * d =
        roundingFactor precision * n := by field_simp
    rw [equal] at scaled
    exact upUpper.trans (scaled.trans_eq (by ring))

theorem roundRatio_mantissa_bits (precision n d : ℕ) (hp : 0 < precision) (hd : 0 < d) :
    (roundRatio precision n d).mantissa.size ≤ precision := by
  by_cases zero : n = 0
  · simp [zero, Dyadic.zero]
  · simpa only [roundRatio, ite_eq_right zero, Dyadic.shift] using
      roundQuotient_bits precision (leadingUp precision n) (leadingDown precision d) hp
        (leadingUp_pos precision n hp (by omega)) (leadingDown_pos precision d hp hd)

theorem roundRatio_mantissa_pos (precision n d : ℕ) (hp : 0 < precision)
    (hn : 0 < n) (hd : 0 < d) : 0 < (roundRatio precision n d).mantissa := by
  simpa only [roundRatio, ite_eq_right (Nat.ne_of_gt hn), Dyadic.shift] using
    roundQuotient_pos precision (leadingUp precision n) (leadingDown precision d) hp
      (leadingUp_pos precision n hp hn) (leadingDown_pos precision d hp hd)

theorem roundRatio_bounds (precision n d : ℕ) (hp : 0 < precision) (hd : 0 < d) :
    (n : ℚ) / d ≤ (roundRatio precision n d).value ∧
      (roundRatio precision n d).value ≤ roundingFactor precision ^ 3 * ((n : ℚ) / d) := by
  by_cases zero : n = 0
  · simp [zero]
  · have bounds := roundQuotient_bounds precision (leadingUp precision n) (leadingDown precision d)
      hp (leadingUp_pos precision n hp (by omega)) (leadingDown_pos precision d hp hd)
    have prefixBounds := prefix_ratio_bounds precision n d hp hd
    have scalePos : (0 : ℚ) ≤ (2 : ℚ) ^ inputExponent precision n d := by positivity
    have lower := mul_le_mul_of_nonneg_right bounds.1 scalePos
    have upper := mul_le_mul_of_nonneg_right bounds.2 scalePos
    rw [prefix_ratio_shift] at lower
    rw [mul_assoc, prefix_ratio_shift] at upper
    rw [roundRatio, ite_eq_right zero, Dyadic.shift_value]
    refine ⟨prefixBounds.1.trans lower, ?_⟩
    exact upper.trans ((mul_le_mul_of_nonneg_left prefixBounds.2
      (roundingFactor_pos precision).le).trans_eq (by ring))

theorem roundRatio_value_zero_iff (precision n d : ℕ) (hp : 0 < precision) (hd : 0 < d) :
    (roundRatio precision n d).value = 0 ↔ n = 0 := by
  constructor
  · intro zero
    by_contra positive
    exact (ne_of_gt (Dyadic.value_pos _
      (roundRatio_mantissa_pos precision n d hp (by omega) hd))) zero
  · rintro rfl
    simp

def inputPrecision : ℕ := 18

def reciprocalStep : ℕ := 10000

def inputFactor : ℚ := 1 + 1 / (reciprocalStep : ℚ)

theorem eighteen_bit_error : roundingFactor inputPrecision ^ 3 < inputFactor := by
  norm_num [roundingFactor, inputPrecision, inputFactor, reciprocalStep]

/-- The actual Section 13 rounder on raw binary numerator/denominator values. -/
def roundInput (n d : ℕ) : Dyadic := roundRatio inputPrecision n d

theorem roundInput_bounds (n d : ℕ) (hd : 0 < d) :
    (n : ℚ) / d ≤ (roundInput n d).value ∧
      (roundInput n d).value ≤ inputFactor * ((n : ℚ) / d) := by
  have bounds := roundRatio_bounds inputPrecision n d (by decide) hd
  exact ⟨bounds.1, bounds.2.trans
    (mul_le_mul_of_nonneg_right eighteen_bit_error.le (by positivity))⟩

theorem roundInput_strict_upper (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    (roundInput n d).value < inputFactor * ((n : ℚ) / d) := by
  exact (roundRatio_bounds inputPrecision n d (by decide) hd).2.trans_lt
    (mul_lt_mul_of_pos_right eighteen_bit_error (by positivity))

theorem roundInput_bits (n d : ℕ) (hd : 0 < d) : (roundInput n d).mantissa.size ≤ 18 :=
  roundRatio_mantissa_bits inputPrecision n d (by decide) hd

theorem roundInput_zero_iff (n d : ℕ) (hd : 0 < d) :
    (roundInput n d).value = 0 ↔ n = 0 :=
  roundRatio_value_zero_iff inputPrecision n d (by decide) hd

/-- Canonical rational input uses the same integer rounder, with no real approximation. -/
def roundNonnegativeRat (q : ℚ) : Dyadic := roundInput q.num.natAbs q.den

theorem nonnegative_rat_ratio (q : ℚ) (hq : 0 ≤ q) :
    (q.num.natAbs : ℚ) / q.den = q := by
  conv_rhs => rw [← Rat.num_div_den q]
  congr 1
  simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ))
    (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq))

theorem roundNonnegativeRat_bounds (q : ℚ) (hq : 0 ≤ q) :
    q ≤ (roundNonnegativeRat q).value ∧ (roundNonnegativeRat q).value ≤ inputFactor * q := by
  simpa only [roundNonnegativeRat, nonnegative_rat_ratio q hq] using
    roundInput_bounds q.num.natAbs q.den q.den_pos

theorem roundNonnegativeRat_bits (q : ℚ) : (roundNonnegativeRat q).mantissa.size ≤ 18 :=
  roundInput_bits q.num.natAbs q.den q.den_pos

@[simp] theorem roundNonnegativeRat_zero : roundNonnegativeRat 0 = Dyadic.zero := by
  simp [roundNonnegativeRat, roundInput]

theorem roundNonnegativeRat_zero_iff (q : ℚ) (hq : 0 ≤ q) :
    (roundNonnegativeRat q).value = 0 ↔ q = 0 := by
  constructor
  · intro zero
    have lower := (roundNonnegativeRat_bounds q hq).1
    rw [zero] at lower
    exact le_antisymm lower hq
  · rintro rfl
    simp

#print axioms roundInput_bounds
#print axioms roundInput_bits
#print axioms roundInput_zero_iff
#print axioms roundNonnegativeRat_bounds

end BuyAtBulkTight.WordRam
