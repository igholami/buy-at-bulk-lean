import BuyAtBulkTight.WordRam.PeriodicEventEncoding

/-! Bounded event generation from the stored dyadic fields.  The demand
exponent is used only modulo thirteen.  Every evaluated power of two has an
exponent bounded by the bit length of the integer path numerator plus a fixed
constant; the possibly enormous original demand is never expanded. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

def shortQuotientExponent (n d : ℕ) : ℤ :=
  ((n.size - 1 : ℕ) : ℤ) - (d.size - 1 : ℕ) -
    if n * 2 ^ (d.size - 1) < d * 2 ^ (n.size - 1) then 1 else 0

theorem shortQuotientExponent_eq (n d : ℕ) (denominator : 0 < d) :
    shortQuotientExponent n d = quotientExponent n d := by
  have comparison : (n : ℚ) / d < binaryScale n d ↔
      n * 2 ^ (d.size - 1) < d * 2 ^ (n.size - 1) := by
    rw [binaryScale_eq, div_lt_div_iff₀ (by exact_mod_cast denominator) (by positivity)]
    exact_mod_cast (show n * 2 ^ (d.size - 1) < 2 ^ (n.size - 1) * d ↔
      n * 2 ^ (d.size - 1) < d * 2 ^ (n.size - 1) by rw [mul_comm d])
  unfold shortQuotientExponent quotientExponent
  simp only [comparison, binaryExponent]
  split_ifs <;> omega

/-- A nonnegative encoding of the short quotient exponent, biased by 29. -/
def quotientRank29 (n d : ℕ) : ℕ :=
  (n.size - 1) + 29 - (d.size - 1) -
    if n * 2 ^ (d.size - 1) < d * 2 ^ (n.size - 1) then 1 else 0

theorem quotientRank29_eq (n d : ℕ) (numerator : 0 < n) (denominator : 0 < d)
    (bits : d.size ≤ 29) : (quotientRank29 n d : ℤ) = quotientExponent n d + 29 := by
  rw [← shortQuotientExponent_eq n d denominator]
  have nbits := Nat.size_pos.mpr numerator
  have dbits := Nat.size_pos.mpr denominator
  unfold quotientRank29 shortQuotientExponent
  split_ifs <;> omega

theorem quotientRank29_le (n d : ℕ) (numerator : 0 < n) :
    quotientRank29 n d ≤ n.size + 28 := by
  have nbits := Nat.size_pos.mpr numerator
  unfold quotientRank29
  split_ifs <;> omega

/-- The residue of a signed exponent can be read directly from its packed
signed code, without materializing the represented power of two. -/
def signedResidue13 (code : ℕ) : ℕ :=
  if code % 2 = 0 then (code / 2) % 13 else (13 - (code / 2) % 13) % 13

theorem signedResidue13_lt (code : ℕ) : signedResidue13 code < 13 := by
  unfold signedResidue13
  split_ifs <;> exact Nat.mod_lt _ (by decide)

theorem signedResidue13_code (e : ℤ) :
    signedResidue13 (signedCode e) = (e % 13).toNat := by
  have residueNonnegative := Int.emod_nonneg e (by decide : (13 : ℤ) ≠ 0)
  have residueSmall := Int.emod_lt_of_pos e (by decide : (0 : ℤ) < 13)
  by_cases negative : e < 0
  · have sign := Int.ofNat_natAbs_of_nonpos negative.le
    have parity : (2 * e.natAbs + 1) % 2 ≠ 0 := by omega
    have half : (2 * e.natAbs + 1) / 2 = e.natAbs := by omega
    simp only [signedCode, ite_eq_left negative, signedResidue13, ite_eq_right parity, half]
    omega
  · have sign := Int.natAbs_of_nonneg (le_of_not_gt negative)
    have parity : (2 * e.natAbs) % 2 = 0 := by omega
    have half : (2 * e.natAbs) / 2 = e.natAbs := by omega
    simp only [signedCode, ite_eq_right negative, signedResidue13, parity, ite_true, half]
    omega

def eventMassShift (rank residue : ℕ) : ℕ := rank + 13 - (rank + 36 - residue) % 13

theorem eventMassShift_bounds (rank residue : ℕ) :
    0 < eventMassShift rank residue ∧ eventMassShift rank residue ≤ rank + 13 := by
  have bound := Nat.mod_lt (rank + 36 - residue) (by decide : 0 < 13)
  unfold eventMassShift
  omega

theorem eventMassShift_eq (k e : ℤ) (rank : ℕ) (encoded : (rank : ℤ) = k + 29) :
    (eventMassShift rank (signedResidue13 (signedCode e)) : ℤ) =
      e + 13 * ((k - e) / 13) + 42 := by
  rw [signedResidue13_code]
  have residueNonnegative := Int.emod_nonneg e (by decide : (13 : ℤ) ≠ 0)
  have residueSmall := Int.emod_lt_of_pos e (by decide : (0 : ℤ) < 13)
  unfold eventMassShift
  omega

def eventMantissa (d : Dyadic) (s : Fin 5) : ℕ := d.mantissa * 6 ^ s.val

def eventDenominator (d : Dyadic) (n : ℕ) (s : Fin 5) : ℕ :=
  eventMantissa d s * 2 ^ eventMassShift (quotientRank29 n (eventMantissa d s))
    (signedResidue13 (signedCode d.exponent))

theorem eventMantissa_pos (d : Dyadic) (positive : 0 < d.value) (s : Fin 5) :
    0 < eventMantissa d s := by
  have mantissa : 0 < d.mantissa := by
    by_contra zero
    have equal : d.mantissa = 0 := by omega
    simp [Dyadic.value, equal] at positive
  unfold eventMantissa
  positivity

theorem eventMantissa_bits (d : Dyadic) (bits : d.mantissa.size ≤ 18) (s : Fin 5) :
    (eventMantissa d s).size ≤ 29 := by
  apply Nat.size_le.mpr
  exact gridMass_mantissa_lt d bits 0 s

theorem eventDenominator_shift_bound (d : Dyadic) (n : ℕ) (numerator : 0 < n) (s : Fin 5) :
    eventMassShift (quotientRank29 n (eventMantissa d s))
      (signedResidue13 (signedCode d.exponent)) ≤ n.size + 41 := by
  have shift := (eventMassShift_bounds (quotientRank29 n (eventMantissa d s))
    (signedResidue13 (signedCode d.exponent))).2
  have rank := quotientRank29_le n (eventMantissa d s) numerator
  omega

private theorem rationalExponent_unique (q : ℚ) (positive : 0 < q) (k : ℤ)
    (lower : (2 : ℚ) ^ k ≤ q) (upper : q < (2 : ℚ) ^ (k + 1)) :
    rationalExponent q = k := by
  have bounds := rationalExponent_bounds q positive
  apply le_antisymm
  · by_contra larger
    have powers := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2)
      (show k + 1 ≤ rationalExponent q by omega)
    exact (not_lt_of_ge (powers.trans bounds.1)) upper
  · by_contra smaller
    have powers := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2)
      (show rationalExponent q + 1 ≤ k by omega)
    exact (not_lt_of_ge (powers.trans lower)) bounds.2

theorem rationalExponent_div_power (n m : ℕ) (numerator : 0 < n) (denominator : 0 < m) (e : ℤ) :
    rationalExponent (((n : ℚ) / m) / (2 : ℚ) ^ e) = quotientExponent n m - e := by
  have power : (0 : ℚ) < 2 ^ e := by positivity
  have ratio : (0 : ℚ) < n / m := div_pos (by exact_mod_cast numerator) (by exact_mod_cast denominator)
  have bounds := quotientExponent_bounds n m numerator denominator
  apply rationalExponent_unique _ (div_pos ratio power) _
  · simpa only [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)] using
      div_le_div_of_nonneg_right bounds.1 power.le
  · have bound := div_lt_div_of_pos_right bounds.2 power
    convert bound using 1
    rw [show quotientExponent n m - e + 1 = quotientExponent n m + 1 - e by omega,
      zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
    ring

theorem eventIndex_raw (d : Dyadic) (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n)
    (s : Fin 5) :
    eventIndex ((n : ℚ) / d.value) s = (quotientExponent n (eventMantissa d s) - d.exponent) / 13 := by
  unfold eventIndex periodIndex
  have fraction : ((n : ℚ) / d.value) / (6 : ℚ) ^ s.val =
      ((n : ℚ) / eventMantissa d s) / (2 : ℚ) ^ d.exponent := by
    unfold Dyadic.value eventMantissa
    push_cast
    ring
  rw [fraction, rationalExponent_div_power n (eventMantissa d s) numerator (eventMantissa_pos d positive s)]

/-- The natural-integer construction is exactly the demand/grid mass at the
paper's event, after multiplication by its common denominator. -/
theorem eventDenominator_value (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) (s : Fin 5) :
    (gridMass d (eventIndex ((n : ℚ) / d.value) s) s).value =
      (eventDenominator d n s : ℚ) / 2 ^ 42 := by
  have rank := quotientRank29_eq n (eventMantissa d s) numerator
    (eventMantissa_pos d positive s) (eventMantissa_bits d bits s)
  have exponent := eventMassShift_eq (quotientExponent n (eventMantissa d s)) d.exponent
    (quotientRank29 n (eventMantissa d s)) rank
  rw [← eventIndex_raw d positive n numerator s] at exponent
  have power := congrArg (fun e : ℤ => (2 : ℚ) ^ e) exponent
  simp only [zpow_natCast] at power
  change (eventMantissa d s : ℚ) * 2 ^ (d.exponent + 13 * eventIndex ((n : ℚ) / d.value) s) = _
  simp only [eventDenominator, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [power]
  simp only [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  norm_num
  ring

theorem eventDenominator_pos (d : Dyadic) (positive : 0 < d.value) (n : ℕ) (s : Fin 5) :
    0 < eventDenominator d n s := by
  unfold eventDenominator
  exact Nat.mul_pos (eventMantissa_pos d positive s) (Nat.two_pow_pos _)

theorem eventDenominator_fraction (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) (s : Fin 5) :
    eventShift ((n : ℚ) / d.value) s = ((n * 2 ^ 42 : ℕ) : ℚ) / eventDenominator d n s := by
  have identity := eventShift_identity ((n : ℚ) / d.value) s
  have mass := eventDenominator_value d bits positive n numerator s
  rw [gridMass_value] at mass
  have product : eventShift ((n : ℚ) / d.value) s *
      ((eventDenominator d n s : ℚ) / 2 ^ 42) = n := by
    rw [← mass]
    calc
      _ = d.value * (eventShift ((n : ℚ) / d.value) s *
          (gridPoint (eventIndex ((n : ℚ) / d.value) s) s).value) := by ring
      _ = n := by rw [identity]; field_simp [positive.ne']
  apply (eq_div_iff (by exact_mod_cast (eventDenominator_pos d positive n s).ne')).mpr
  have multiplied := congrArg (fun x : ℚ => x * 2 ^ 42) product
  push_cast
  convert multiplied using 1 <;> field_simp <;> ring

theorem eventDenominator_le (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) (s : Fin 5) :
    eventDenominator d n s ≤ n * 2 ^ 42 := by
  have labelPositive : (0 : ℚ) < n / d.value := div_pos (by exact_mod_cast numerator) positive
  have lower := (eventShift_bounds ((n : ℚ) / d.value) labelPositive s).1
  rw [eventDenominator_fraction d bits positive n numerator s] at lower
  have denominator : (0 : ℚ) < eventDenominator d n s := by
    exact_mod_cast eventDenominator_pos d positive n s
  have result := (le_div_iff₀ denominator).mp lower
  simp only [one_mul] at result
  exact_mod_cast result

#print axioms eventMassShift_eq
#print axioms eventDenominator_value
#print axioms eventDenominator_fraction
#print axioms eventDenominator_shift_bound

end BuyAtBulkTight.WordRam
