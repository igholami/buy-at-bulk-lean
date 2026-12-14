import BuyAtBulkTight.WordRam.RentalLabels

/-!
# Fixed-denominator masses in the five-offset periodic grid

Multiplying an eighteen-bit rounded demand by `2^(13*j) * 6^s`,
`s < 5`, produces a dyadic with a mantissa shorter than 29 bits.  Its
actual bucket range forces a lower exponent bound.  The integer numerator
below is therefore an exact encoding over denominator `2^42`.
-/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

def gridPoint (j : ℤ) (s : Fin 5) : Dyadic := ⟨6 ^ s.val, 13 * j⟩

def gridMass (d : Dyadic) (j : ℤ) (s : Fin 5) : Dyadic :=
  ⟨d.mantissa * 6 ^ s.val, d.exponent + 13 * j⟩

theorem gridPoint_pos (j : ℤ) (s : Fin 5) : 0 < (gridPoint j s).value :=
  Dyadic.value_pos _ (pow_pos (by decide) _)

theorem gridMass_value (d : Dyadic) (j : ℤ) (s : Fin 5) :
    (gridMass d j s).value = d.value * (gridPoint j s).value := by
  simp only [gridMass, gridPoint, Dyadic.value, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

theorem offset_lt (s : Fin 5) : 6 ^ s.val < 2 ^ 11 := by
  have bound := Nat.pow_le_pow_right (by decide : 0 < 6) (show s.val ≤ 4 by omega)
  norm_num at bound ⊢
  omega

theorem gridMass_mantissa_lt (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (j : ℤ) (s : Fin 5) : (gridMass d j s).mantissa < 2 ^ 29 := by
  have first := Nat.size_le.mp bits
  have second := offset_lt s
  change d.mantissa * 6 ^ s.val < _
  have product := Nat.mul_lt_mul_of_lt_of_le first second.le (by decide : 0 < 2 ^ 11)
  norm_num at product ⊢
  exact product

/-- The range used at events and in buckets rules out long fractional tails. -/
theorem mass_exponent_lower (d : Dyadic) (mantissa : d.mantissa < 2 ^ 29)
    (n : ℕ) (positive : 0 < n) (lower : (n : ℚ) / 2 ^ 13 < d.value) :
    -42 ≤ d.exponent := by
  by_contra bad
  have exponent : d.exponent ≤ -43 := by omega
  have power := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) exponent
  have mantissa' : (d.mantissa : ℚ) ≤ 2 ^ 29 := by exact_mod_cast mantissa.le
  have bound : d.value ≤ (2 : ℚ) ^ 29 * (2 : ℚ) ^ (-43 : ℤ) :=
    mul_le_mul mantissa' power (zpow_nonneg (by norm_num) _) (by positivity)
  have npos : (1 : ℚ) ≤ n := by exact_mod_cast positive
  norm_num at lower bound
  linarith

/-- Exact numerator over the fixed denominator. Its exponent is nonnegative
whenever the preceding bucket-range invariant holds. -/
def massNumerator42 (d : Dyadic) : ℕ := d.mantissa * 2 ^ (d.exponent + 42).toNat

theorem massNumerator42_value (d : Dyadic) (exponent : -42 ≤ d.exponent) :
    d.value = (massNumerator42 d : ℚ) / 2 ^ 42 := by
  have nonnegative : 0 ≤ d.exponent + 42 := by omega
  have powers : (2 : ℚ) ^ (d.exponent + 42).toNat = (2 : ℚ) ^ d.exponent * 2 ^ 42 := by
    calc
      _ = (2 : ℚ) ^ (d.exponent + 42) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg nonnegative]
      _ = _ := by rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; norm_num
  unfold Dyadic.value massNumerator42
  push_cast
  rw [powers]
  ring

theorem massNumerator42_le (d : Dyadic) (exponent : -42 ≤ d.exponent)
    (n : ℕ) (upper : d.value ≤ 7 * n) : massNumerator42 d ≤ 7 * n * 2 ^ 42 := by
  rw [massNumerator42_value d exponent] at upper
  have bound := (div_le_iff₀ (by norm_num : (0 : ℚ) < 2 ^ 42)).mp upper
  exact_mod_cast bound

theorem massNumerator42_bits (d : Dyadic) (exponent : -42 ≤ d.exponent)
    (n : ℕ) (upper : d.value ≤ 7 * n) : (massNumerator42 d).size ≤ (7 * n).size + 42 := by
  have bound := massNumerator42_le d exponent n upper
  apply Nat.size_le.mpr
  calc
    _ ≤ 7 * n * 2 ^ 42 := bound
    _ < 2 ^ (7 * n).size * 2 ^ 42 := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity)
    _ = _ := by rw [pow_add]

/-- The paper's common denominator and polynomial numerator bound, for the
actual product of a rounded demand and a periodic grid point. -/
theorem gridMass_encoding (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (j : ℤ) (s : Fin 5) (n : ℕ) (positive : 0 < n)
    (lower : (n : ℚ) / 2 ^ 13 < d.value * (gridPoint j s).value)
    (upper : d.value * (gridPoint j s).value ≤ 7 * n) :
    (gridMass d j s).value = (massNumerator42 (gridMass d j s) : ℚ) / 2 ^ 42 ∧
      massNumerator42 (gridMass d j s) ≤ 7 * n * 2 ^ 42 ∧
      (massNumerator42 (gridMass d j s)).size ≤ (7 * n).size + 42 := by
  rw [← gridMass_value] at lower upper
  have exponent := mass_exponent_lower _ (gridMass_mantissa_lt d bits j s) n positive lower
  exact ⟨massNumerator42_value _ exponent, massNumerator42_le _ exponent n upper,
    massNumerator42_bits _ exponent n upper⟩

/-- Substitution of the actual reciprocal step gives the final strict slack. -/
theorem final_accuracy_constant (H : ℚ) (height : 1 ≤ H) :
    (684 / 10 : ℚ) * H * (1 + 6 / reciprocalStep) * inputFactor ^ 3 +
      (1 / (2 * reciprocalStep : ℚ)) * inputFactor ^ 2 < 69 * H := by
  norm_num [inputFactor, reciprocalStep] at *
  linarith

#print axioms gridMass_encoding
#print axioms final_accuracy_constant

end BuyAtBulkTight.WordRam
