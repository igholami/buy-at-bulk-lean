import BuyAtBulkTight.WordRam.InputRounding

/-!
# Encoding the rounded coefficients

The exponent magnitude is linear in the input's numerator/denominator bit
lengths, hence its binary encoding has logarithmic size.  A concrete signed
integer encoding and a packed dyadic encoding are accompanied by inverses.
The resulting code occupies at most `w + 25` bits for the paper's `w`.
-/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

theorem binaryExponent_abs (n d : ℕ) :
    (binaryExponent n d).natAbs ≤ n.size + d.size := by
  have bound := Int.natAbs_sub_le ((n.size - 1 : ℕ) : ℤ) ((d.size - 1 : ℕ) : ℤ)
  simp only [Int.natAbs_natCast] at bound
  change _ ≤ _ at bound
  unfold binaryExponent
  omega

theorem quotientExponent_abs (n d : ℕ) :
    (quotientExponent n d).natAbs ≤ n.size + d.size + 1 := by
  have bound := binaryExponent_abs n d
  unfold quotientExponent
  split_ifs
  · have triangle := Int.natAbs_sub_le (binaryExponent n d) 1
    simpa only [Int.natAbs_one] using triangle.trans (Nat.add_le_add_right bound 1)
  · omega

theorem quantumExponent_abs (precision n d : ℕ) :
    (quantumExponent precision n d).natAbs ≤ n.size + d.size + precision + 1 := by
  have bound := quotientExponent_abs n d
  have triangle := Int.natAbs_sub_le (quotientExponent n d) ((precision - 1 : ℕ) : ℤ)
  simp only [Int.natAbs_natCast] at triangle
  unfold quantumExponent
  omega

theorem roundQuotient_exponent_abs (precision n d : ℕ) :
    (roundQuotient precision n d).exponent.natAbs ≤ n.size + d.size + precision + 2 := by
  have bound := quantumExponent_abs precision n d
  have normalized := Dyadic.normalize_exponent_bound precision
    (quotientMantissa precision n d) (quantumExponent precision n d)
  change (roundQuotient precision n d).exponent.natAbs ≤ _ at normalized
  omega

theorem leadingUp_bits (precision n : ℕ) : (leadingUp precision n).size ≤ precision + 1 := by
  have bound := Nat.size_le_size (leadingUp_le precision n)
  simpa only [Nat.size_pow] using bound

theorem leadingDown_bits (precision n : ℕ) : (leadingDown precision n).size ≤ precision :=
  Nat.size_le.mpr (leadingDown_lt precision n)

theorem inputExponent_abs (precision n d : ℕ) :
    (inputExponent precision n d).natAbs ≤ n.size + d.size := by
  have triangle := Int.natAbs_sub_le (discardedBits precision n : ℤ)
    (discardedBits precision d : ℤ)
  simp only [Int.natAbs_natCast] at triangle
  have first := discardedBits_le precision n
  have second := discardedBits_le precision d
  unfold inputExponent
  omega

theorem roundRatio_exponent_abs (precision n d : ℕ) :
    (roundRatio precision n d).exponent.natAbs ≤ n.size + d.size + 3 * precision + 3 := by
  by_cases zero : n = 0
  · simp [zero, Dyadic.zero]
  · have short := roundQuotient_exponent_abs precision (leadingUp precision n) (leadingDown precision d)
    have numerator := leadingUp_bits precision n
    have denominator := leadingDown_bits precision d
    have input := inputExponent_abs precision n d
    have triangle := Int.natAbs_add_le
      (roundQuotient precision (leadingUp precision n) (leadingDown precision d)).exponent
      (inputExponent precision n d)
    simp only [roundRatio, ite_eq_right zero, Dyadic.shift]
    omega

theorem roundInput_exponent_abs (n d : ℕ) :
    (roundInput n d).exponent.natAbs ≤ n.size + d.size + 57 := by
  simpa only [roundInput, inputPrecision] using roundRatio_exponent_abs 18 n d

/-- The word parameter from Theorem 21, with `problemSize = h*r`. -/
def wordLength (inputBits problemSize : ℕ) : ℕ := Nat.clog 2 (2 + inputBits + problemSize)

theorem roundInput_exponent_lt (n d inputBits problemSize : ℕ)
    (inputBound : n.size + d.size ≤ inputBits) :
    (roundInput n d).exponent.natAbs < 2 ^ (wordLength inputBits problemSize + 6) := by
  have exponent := roundInput_exponent_abs n d
  have words := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2 + inputBits + problemSize)
  change 2 + inputBits + problemSize ≤ 2 ^ wordLength inputBits problemSize at words
  calc
    _ ≤ inputBits + 57 := by omega
    _ < 64 * (2 + inputBits + problemSize) := by omega
    _ ≤ 64 * 2 ^ wordLength inputBits problemSize := Nat.mul_le_mul_left 64 words
    _ = _ := by rw [pow_add]; norm_num; ring

theorem roundInput_exponent_bits (n d inputBits problemSize : ℕ)
    (inputBound : n.size + d.size ≤ inputBits) :
    (roundInput n d).exponent.natAbs.size ≤ wordLength inputBits problemSize + 6 :=
  Nat.size_le.mpr (roundInput_exponent_lt n d inputBits problemSize inputBound)

def signedCode (z : ℤ) : ℕ :=
  if z < 0 then 2 * z.natAbs + 1 else 2 * z.natAbs

def signedDecode (code : ℕ) : ℤ :=
  if code % 2 = 0 then (code / 2 : ℕ) else -((code / 2 : ℕ) : ℤ)

theorem signedDecode_code (z : ℤ) : signedDecode (signedCode z) = z := by
  by_cases negative : z < 0
  · have parity : (2 * z.natAbs + 1) % 2 ≠ 0 := by omega
    have half : (2 * z.natAbs + 1) / 2 = z.natAbs := by omega
    simp only [signedCode, ite_eq_left negative, signedDecode, ite_eq_right parity, half]
    rw [Int.ofNat_natAbs_of_nonpos negative.le, neg_neg]
  · have parity : (2 * z.natAbs) % 2 = 0 := by omega
    have half : (2 * z.natAbs) / 2 = z.natAbs := by omega
    simp only [signedCode, ite_eq_right negative, signedDecode, ite_eq_left parity, half]
    exact Int.natAbs_of_nonneg (le_of_not_gt negative)

theorem signedCode_le (z : ℤ) : signedCode z ≤ 2 * z.natAbs + 1 := by
  unfold signedCode
  split_ifs <;> omega

namespace Dyadic

/-- Pack the 18-bit mantissa below the signed exponent. -/
def encode18 (d : Dyadic) : ℕ := d.mantissa + 2 ^ 18 * signedCode d.exponent

def decode18 (code : ℕ) : Dyadic := ⟨code % 2 ^ 18, signedDecode (code / 2 ^ 18)⟩

theorem decode18_encode18 (d : Dyadic) (mantissa : d.mantissa < 2 ^ 18) :
    decode18 (encode18 d) = d := by
  have modulus : (d.mantissa + 2 ^ 18 * signedCode d.exponent) % 2 ^ 18 = d.mantissa := by
    omega
  have division : (d.mantissa + 2 ^ 18 * signedCode d.exponent) / 2 ^ 18 = signedCode d.exponent := by
    omega
  simp only [decode18, encode18, modulus, division, signedDecode_code]

theorem encode18_lt (d : Dyadic) (mantissa : d.mantissa < 2 ^ 18)
    (b : ℕ) (exponent : d.exponent.natAbs < 2 ^ b) :
    d.encode18 < 2 ^ (b + 19) := by
  have signed := signedCode_le d.exponent
  have bound : signedCode d.exponent < 2 ^ (b + 1) := by
    rw [pow_succ]
    omega
  unfold encode18
  have product : 2 ^ (b + 19) = 2 ^ 18 * 2 ^ (b + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [product]
  nlinarith

end Dyadic

theorem roundInput_code_bits (n d inputBits problemSize : ℕ) (hd : 0 < d)
    (inputBound : n.size + d.size ≤ inputBits) :
    (roundInput n d).encode18.size ≤ wordLength inputBits problemSize + 25 := by
  have mantissa := Nat.size_le.mp (roundInput_bits n d hd)
  have bound := Dyadic.encode18_lt (roundInput n d) mantissa
    (wordLength inputBits problemSize + 6) (roundInput_exponent_lt n d inputBits problemSize inputBound)
  apply Nat.size_le.mpr
  exact bound

theorem roundInput_code_roundtrip (n d : ℕ) (hd : 0 < d) :
    Dyadic.decode18 (roundInput n d).encode18 = roundInput n d :=
  Dyadic.decode18_encode18 _ (Nat.size_le.mp (roundInput_bits n d hd))

#print axioms roundInput_exponent_bits
#print axioms roundInput_code_bits
#print axioms roundInput_code_roundtrip

end BuyAtBulkTight.WordRam
