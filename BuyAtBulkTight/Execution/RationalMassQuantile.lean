import BuyAtBulkTight.Execution.OrderedQuantile

/-!
# Exact rational meaning of the searched integer masses

For unit rational flow, denominator clearing gives total integer mass exactly
equal to the common denominator. Multiplication by the retention denominator
therefore turns the rational target into a positive integer target without
rounding. The resulting first cumulative index has the literal rational lower
and strict lower-tail inequalities.
-/

namespace BuyAtBulkTight.Execution.ExactRational

def Fraction.ofRat (q : ℚ) (_hq : 0 ≤ q) : Fraction :=
  ⟨q.num.natAbs, q.den, q.den_pos⟩

theorem Fraction.ofRat_value (q : ℚ) (hq : 0 ≤ q) : (Fraction.ofRat q hq).value = q := by
  change (q.num.natAbs : ℚ) / q.den = q
  conv_rhs => rw [← Rat.num_div_den q]
  congr 1
  simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ))
    (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq))

theorem Fraction.value_pos_iff (q : Fraction) : 0 < q.value ↔ 0 < q.numerator := by
  have hd : (0 : ℚ) < q.denominator := by exact_mod_cast q.positive
  rw [Fraction.value, lt_div_iff₀ hd, zero_mul]
  exact Nat.cast_pos

theorem Fraction.value_le_one_iff (q : Fraction) : q.value ≤ 1 ↔ q.numerator ≤ q.denominator := by
  have hd : (0 : ℚ) < q.denominator := by exact_mod_cast q.positive
  rw [Fraction.value, div_le_iff₀ hd, one_mul]
  exact Nat.cast_le

theorem scaledList_sum_cast (qs : List Fraction) :
    ((scaledList qs).sum : ℚ) = commonDenominator qs * (qs.map Fraction.value).sum := by
  rw [Nat.cast_list_sum, scaledList, List.map_map, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  exact scaled_cast hq

theorem scaledList_sum_unit (qs : List Fraction) (hunit : (qs.map Fraction.value).sum = 1) :
    (scaledList qs).sum = commonDenominator qs := by
  have hh := scaledList_sum_cast qs
  rw [hunit, mul_one] at hh
  exact_mod_cast hh

theorem scaled_getD_cast {qs : List Fraction} {i : Nat} (hi : i < qs.length) :
    ((scaledList qs).getD i 0 : ℚ) = commonDenominator qs * (qs.getD i default).value := by
  rw [List.getD_eq_getElem (scaledList qs) 0 (by simpa using hi),
    List.getD_eq_getElem qs default hi]
  simp only [scaledList, List.getElem_map]
  exact scaled_cast (List.getElem_mem hi)

theorem gatheredMass_sum_cast (masses : List Fraction) (ids : List Nat) (factor : Nat)
    (hvalid : ∀ i ∈ ids, i < masses.length) :
    ((gatheredValues (scaledList masses) ids factor).sum : ℚ) =
      (commonDenominator masses : ℚ) * factor * (ids.map fun i => (masses.getD i default).value).sum := by
  rw [Nat.cast_list_sum, gatheredValues, List.map_map, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  change (((scaledList masses).getD i 0 * factor : Nat) : ℚ) = _
  rw [Nat.cast_mul, scaled_getD_cast (hvalid i hi)]
  ring

def rationalMassTarget (masses : List Fraction) (retention : Fraction) : Nat :=
  retention.numerator * commonDenominator masses

theorem rationalMassTarget_positive (masses : List Fraction) (retention : Fraction)
    (hpos : 0 < retention.value) : 0 < rationalMassTarget masses retention :=
  Nat.mul_pos ((Fraction.value_pos_iff retention).mp hpos) (commonDenominator_pos masses)

theorem ordered_rational_mass_total (lengths masses : List Fraction) (retention : Fraction)
    (hlen : masses.length = lengths.length) (hunit : (masses.map Fraction.value).sum = 1) :
    (gatheredValues (scaledList masses) (recordOrder lengths) retention.denominator).sum =
      commonDenominator masses * retention.denominator := by
  rw [gatheredValues_sum_perm retention.denominator]
  · rw [scaledList_sum_unit masses hunit]
  · simpa only [scaledList_length, hlen] using recordOrder_perm lengths

theorem rationalMassTarget_le_total (lengths masses : List Fraction) (retention : Fraction)
    (hlen : masses.length = lengths.length) (hunit : (masses.map Fraction.value).sum = 1)
    (hret : retention.value ≤ 1) :
    rationalMassTarget masses retention ≤
      (gatheredValues (scaledList masses) (recordOrder lengths) retention.denominator).sum := by
  rw [ordered_rational_mass_total lengths masses retention hlen hunit]
  simpa only [rationalMassTarget, Nat.mul_comm] using
    Nat.mul_le_mul_left (commonDenominator masses) ((Fraction.value_le_one_iff retention).mp hret)

structure RationalListQuantile (ids : List Nat) (masses lengths : List Fraction)
    (retention : Fraction) (cutoff : ℚ) : Prop where
  attained : ∃ i ∈ ids, (lengths.getD i default).value = cutoff
  mass_ge : retention.value ≤
    ((ids.filter fun i => (lengths.getD i default).value ≤ cutoff).map
      fun i => (masses.getD i default).value).sum
  mass_lt : ((ids.filter fun i => (lengths.getD i default).value < cutoff).map
      fun i => (masses.getD i default).value).sum < retention.value

theorem searched_rational_quantile (lengths masses : List Fraction) (retention : Fraction)
    (hlen : masses.length = lengths.length) {position : Nat}
    (hfirst : FirstMassIndex
      (gatheredValues (scaledList masses) (recordOrder lengths) retention.denominator)
      (rationalMassTarget masses retention) position) :
    RationalListQuantile (recordOrder lengths) masses lengths retention
      ((lengths.getD ((recordOrder lengths)[position]'(by simpa using hfirst.valid)) default).value) := by
  let weight := fun i => (scaledList masses).getD i 0 * retention.denominator
  let label := fun i => (lengths.getD i default).value
  let cutoff := label ((recordOrder lengths)[position]'(by simpa using hfirst.valid))
  have hq := sorted_first_mass_quantile weight label (recordOrder_sorted lengths) hfirst
  have hD : (0 : ℚ) < commonDenominator masses := by exact_mod_cast commonDenominator_pos masses
  have hr : (0 : ℚ) < retention.denominator := by exact_mod_cast retention.positive
  have hvalid : ∀ i ∈ recordOrder lengths, i < masses.length := by
    intro i hi
    rw [hlen]
    exact recordOrder_mem.mp hi
  refine ⟨hq.attained, ?_, ?_⟩
  · have hh : (rationalMassTarget masses retention : ℚ) ≤
        (listMass ((recordOrder lengths).filter fun i => label i ≤ cutoff) weight : ℚ) := by
      exact_mod_cast hq.mass_ge
    change (rationalMassTarget masses retention : ℚ) ≤
      ((gatheredValues (scaledList masses) ((recordOrder lengths).filter fun i => label i ≤ cutoff) retention.denominator).sum : ℚ) at hh
    rw [gatheredMass_sum_cast masses _ retention.denominator
      (fun i hi => hvalid i (List.mem_filter.mp hi).1)] at hh
    simp only [rationalMassTarget, Nat.cast_mul] at hh
    rw [mul_comm (retention.numerator : ℚ) (commonDenominator masses), mul_assoc] at hh
    have hc := (mul_le_mul_iff_right₀ hD).mp hh
    apply (div_le_iff₀ hr).mpr
    simpa only [mul_comm] using hc
  · have hh : (listMass ((recordOrder lengths).filter fun i => label i < cutoff) weight : ℚ) <
        (rationalMassTarget masses retention : ℚ) := by exact_mod_cast hq.mass_lt
    change ((gatheredValues (scaledList masses) ((recordOrder lengths).filter fun i => label i < cutoff) retention.denominator).sum : ℚ) <
      (rationalMassTarget masses retention : ℚ) at hh
    rw [gatheredMass_sum_cast masses _ retention.denominator
      (fun i hi => hvalid i (List.mem_filter.mp hi).1)] at hh
    simp only [rationalMassTarget, Nat.cast_mul] at hh
    rw [mul_comm (retention.numerator : ℚ) (commonDenominator masses), mul_assoc] at hh
    have hc := (mul_lt_mul_iff_right₀ hD).mp hh
    apply (lt_div_iff₀ hr).mpr
    simpa only [mul_comm] using hc

end BuyAtBulkTight.Execution.ExactRational
