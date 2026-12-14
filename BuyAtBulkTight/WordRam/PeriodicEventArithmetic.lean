import BuyAtBulkTight.WordRam.PeriodicEventEncoding

/-! Integer arithmetic for the actual periodic grid.  The current weighted
bucket masses share denominator `2^42`.  Comparing complete shift objectives
therefore uses bounded integer cross products, even when the input exponents
or the ratios between demands are arbitrarily large. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open scoped BigOperators

def periodicMassNumerator (d : Dyadic) (n : ℕ) (shift : ℚ) : ℕ :=
  if n = 0 then 0 else
    let c := periodicChoice ((n : ℚ) / d.value) shift
    massNumerator42 (gridMass d c.1 c.2)

theorem periodicMassNumerator_le (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (shift : ℚ)
    (lower : 1 ≤ shift) (upper : shift < 8192) :
    periodicMassNumerator d n shift ≤ 7 * n * 2 ^ 42 := by
  by_cases zero : n = 0
  · simp [periodicMassNumerator, zero]
  · simpa only [periodicMassNumerator, ite_eq_right zero] using
      (periodicChoice_mass_encoding d bits positive n (Nat.pos_of_ne_zero zero)
        shift lower upper).2.1

theorem weighted_periodicRound_eq (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (shift : ℚ)
    (lower : 1 ≤ shift) (upper : shift < 8192) :
    d.value * periodicRound ((n : ℚ) / d.value) shift =
      shift * (periodicMassNumerator d n shift : ℚ) / 2 ^ 42 := by
  by_cases zero : n = 0
  · simp [periodicMassNumerator, zero]
  · have numerator : 0 < n := Nat.pos_of_ne_zero zero
    have labelPositive : (0 : ℚ) < n / d.value := div_pos (by exact_mod_cast numerator) positive
    have encoding := (periodicChoice_mass_encoding d bits positive n numerator shift lower upper).1
    rw [gridMass_value] at encoding
    simp only [periodicRound, ite_eq_left labelPositive]
    simp only [periodicMassNumerator, ite_eq_right zero]
    calc
      _ = shift * (d.value * (gridPoint (periodicChoice ((n : ℚ) / d.value) shift).1
          (periodicChoice ((n : ℚ) / d.value) shift).2).value) := by ring
      _ = _ := by rw [encoding]; ring

def periodicTotalNumerator {I : Type*} [Fintype I] (d : I → Dyadic) (n : I → ℕ) (shift : ℚ) : ℕ :=
  ∑ i, periodicMassNumerator (d i) (n i) shift

theorem periodicTotalNumerator_le {I : Type*} [Fintype I] (d : I → Dyadic) (n : I → ℕ)
    (bits : ∀ i, (d i).mantissa.size ≤ 18) (positive : ∀ i, 0 < (d i).value)
    (B : ℕ) (bounded : ∀ i, n i ≤ B) (shift : ℚ) (lower : 1 ≤ shift) (upper : shift < 8192) :
    periodicTotalNumerator d n shift ≤ 7 * Fintype.card I * B * 2 ^ 42 := by
  calc
    _ ≤ ∑ _i : I, 7 * B * 2 ^ 42 := Finset.sum_le_sum fun i _ =>
      (periodicMassNumerator_le (d i) (bits i) (positive i) (n i) shift lower upper).trans
        (by gcongr; exact bounded i)
    _ = _ := by simp; ring

theorem periodic_weighted_sum_eq {I : Type*} [Fintype I] (d : I → Dyadic) (n : I → ℕ)
    (bits : ∀ i, (d i).mantissa.size ≤ 18) (positive : ∀ i, 0 < (d i).value)
    (shift : ℚ) (lower : 1 ≤ shift) (upper : shift < 8192) :
    (∑ i, (d i).value * periodicRound ((n i : ℚ) / (d i).value) shift) =
      shift * (periodicTotalNumerator d n shift : ℚ) / 2 ^ 42 := by
  simp only [periodicTotalNumerator, Nat.cast_sum, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [div_eq_mul_inv] using
    weighted_periodicRound_eq (d i) (bits i) (positive i) (n i) shift lower upper

theorem fraction_cost_le_iff (p q total p' q' total' : ℕ) (denominator : 0 < q)
    (denominator' : 0 < q') :
    ((p : ℚ) / q * total / 2 ^ 42 ≤ (p' : ℚ) / q' * total' / 2 ^ 42) ↔
      p * total * q' ≤ p' * total' * q := by
  have first : (0 : ℚ) < q := by exact_mod_cast denominator
  have second : (0 : ℚ) < q' := by exact_mod_cast denominator'
  rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 2 ^ 42)]
  rw [show (p : ℚ) / q * total = (p * total : ℚ) / q by ring,
    show (p' : ℚ) / q' * total' = (p' * total' : ℚ) / q' by ring]
  rw [div_le_div_iff₀ first second]
  exact_mod_cast Iff.rfl

theorem event_cost_product_le (h B p total q : ℕ)
    (numerator : p ≤ B * 2 ^ 42) (mass : total ≤ 7 * h * B * 2 ^ 42)
    (denominator : q ≤ 7 * B * 2 ^ 42) :
    p * total * q ≤ 49 * h * B ^ 3 * 2 ^ 126 := by
  calc
    _ ≤ (B * 2 ^ 42) * (7 * h * B * 2 ^ 42) * (7 * B * 2 ^ 42) :=
      Nat.mul_le_mul (Nat.mul_le_mul numerator mass) denominator
    _ = _ := by ring

theorem event_cost_product_lt_word (h B p total q k b : ℕ)
    (requests : h < 2 ^ k) (labels : B < 2 ^ b)
    (numerator : p ≤ B * 2 ^ 42) (mass : total ≤ 7 * h * B * 2 ^ 42)
    (denominator : q ≤ 7 * B * 2 ^ 42) :
    p * total * q < 2 ^ (k + 3 * b + 132) := by
  calc
    _ ≤ 49 * h * B ^ 3 * 2 ^ 126 := event_cost_product_le h B p total q numerator mass denominator
    _ ≤ 49 * 2 ^ k * (2 ^ b) ^ 3 * 2 ^ 126 := by gcongr
    _ < 64 * 2 ^ k * (2 ^ b) ^ 3 * 2 ^ 126 := by gcongr; norm_num
    _ = _ := by
      rw [← pow_mul]
      have powers : (2 : ℕ) ^ (k + 3 * b + 132) = 2 ^ k * 2 ^ (b * 3) * 2 ^ 132 := by
        rw [show k + 3 * b + 132 = k + b * 3 + 132 by omega, pow_add, pow_add]
      rw [powers]
      norm_num
      ring

/-- Multiplying by the square of a common denominator bound gives an integer
key that retains the exact order of all represented event fractions. -/
def fractionKey (C p q : ℕ) : ℕ := p * C ^ 2 / q

private theorem fractionKey_strict (C p q p' q' : ℕ)
    (positive : 0 < q) (positive' : 0 < q') (bounded : q ≤ C) (bounded' : q' ≤ C)
    (strict : p * q' < p' * q) :
    fractionKey C p q < fractionKey C p' q' := by
  have first := Nat.div_mul_le_self (p * C ^ 2) q
  have second : p' * C ^ 2 < (p' * C ^ 2 / q' + 1) * q' := by
    have remainder := Nat.mod_lt (p' * C ^ 2) positive'
    have identity := Nat.div_add_mod (p' * C ^ 2) q'
    nlinarith only [remainder, identity]
  have caps : q * q' ≤ C ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul bounded bounded'
  have gap := Nat.mul_le_mul_right (C ^ 2) (show p * q' + 1 ≤ p' * q by omega)
  by_contra reverse
  have reverse' : p' * C ^ 2 / q' ≤ p * C ^ 2 / q := by
    simpa only [fractionKey, not_lt] using reverse
  have second' := second.trans_le (Nat.mul_le_mul_right q' (Nat.add_le_add_right reverse' 1))
  have low := Nat.mul_le_mul_right q' first
  have high := Nat.mul_lt_mul_of_pos_right second' positive
  nlinarith only [low, high, gap, caps]

theorem fractionKey_lt_iff (C p q p' q' : ℕ)
    (positive : 0 < q) (positive' : 0 < q') (bounded : q ≤ C) (bounded' : q' ≤ C) :
    fractionKey C p q < fractionKey C p' q' ↔ (p : ℚ) / q < (p' : ℚ) / q' := by
  have first : (0 : ℚ) < q := by exact_mod_cast positive
  have second : (0 : ℚ) < q' := by exact_mod_cast positive'
  rw [div_lt_div_iff₀ first second]
  constructor
  · intro less
    by_contra contrary
    have opposite : p' * q ≤ p * q' := by
      exact_mod_cast le_of_not_gt contrary
    rcases lt_or_eq_of_le opposite with strict | equal
    · have reverse := fractionKey_strict C p' q' p q positive' positive bounded' bounded strict
      omega
    · have equalFractions : p * C ^ 2 / q = p' * C ^ 2 / q' := by
        calc
          _ = (p * C ^ 2 * q') / (q * q') := (Nat.mul_div_mul_right _ _ positive').symm
          _ = (p' * C ^ 2 * q) / (q' * q) := by
            congr 1
            · nlinarith only [congrArg (fun x : ℕ => x * C ^ 2) equal]
            · ring
          _ = _ := Nat.mul_div_mul_right _ _ positive
      exact (ne_of_lt less) equalFractions
  · intro less
    apply fractionKey_strict C p q p' q' positive positive' bounded bounded'
    exact_mod_cast less

theorem fractionKey_le_iff (C p q p' q' : ℕ)
    (positive : 0 < q) (positive' : 0 < q') (bounded : q ≤ C) (bounded' : q' ≤ C) :
    fractionKey C p q ≤ fractionKey C p' q' ↔ (p : ℚ) / q ≤ (p' : ℚ) / q' := by
  simpa only [not_lt] using not_congr
    (fractionKey_lt_iff C p' q' p q positive' positive bounded' bounded)

theorem fractionKey_eq_iff (C p q p' q' : ℕ)
    (positive : 0 < q) (positive' : 0 < q') (bounded : q ≤ C) (bounded' : q' ≤ C) :
    fractionKey C p q = fractionKey C p' q' ↔ (p : ℚ) / q = (p' : ℚ) / q' := by
  constructor
  · intro equal
    apply le_antisymm
    · exact (fractionKey_le_iff C p q p' q' positive positive' bounded bounded').mp equal.le
    · exact (fractionKey_le_iff C p' q' p q positive' positive bounded' bounded).mp equal.ge
  · intro equal
    apply le_antisymm
    · exact (fractionKey_le_iff C p q p' q' positive positive' bounded bounded').mpr equal.le
    · exact (fractionKey_le_iff C p' q' p q positive' positive bounded' bounded).mpr equal.ge

theorem fractionKey_range (C p q : ℕ) (positive : 0 < q) (bounded : q ≤ C)
    (shift : (p : ℚ) / q < 8192) : fractionKey C p q < 8192 * C ^ 2 := by
  have qpos : (0 : ℚ) < q := by exact_mod_cast positive
  have numerator : p < 8192 * q := by
    have bound := (div_lt_iff₀ qpos).mp shift
    exact_mod_cast bound
  have cap : 0 < C ^ 2 := pow_pos (positive.trans_le bounded) 2
  apply (Nat.div_lt_iff_lt_mul positive).mpr
  have result := Nat.mul_lt_mul_of_pos_right numerator cap
  nlinarith only [result]

theorem fractionKey_intermediate_le (B C p : ℕ)
    (numerator : p ≤ B * 2 ^ 42) (denominator : C ≤ 7 * B * 2 ^ 42) :
    p * C ^ 2 ≤ 49 * B ^ 3 * 2 ^ 126 := by
  have bound := event_cost_product_le 1 B p C C numerator (by simpa using denominator) denominator
  simpa only [one_mul, mul_one, pow_two, mul_assoc] using bound

#print axioms periodic_weighted_sum_eq
#print axioms event_cost_product_lt_word
#print axioms fractionKey_lt_iff

end BuyAtBulkTight.WordRam
