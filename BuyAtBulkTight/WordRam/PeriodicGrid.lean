import BuyAtBulkTight.WordRam.GridMassEncoding

/-!
# Computable rounding to the five-offset periodic grid

The period is `2^13` and its offsets are `1, 6, 36, 216, 1296`.
The binary exponent determines a period directly.  Six comparisons then
select the first grid point above the input, retaining equality at the
left endpoint and retaining zero exactly.
-/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

def rationalExponent (q : ℚ) : ℤ := quotientExponent q.num.natAbs q.den

theorem rationalExponent_bounds (q : ℚ) (positive : 0 < q) :
    (2 : ℚ) ^ rationalExponent q ≤ q ∧ q < (2 : ℚ) ^ (rationalExponent q + 1) := by
  have numerator : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr positive.ne')
  have bound := quotientExponent_bounds q.num.natAbs q.den numerator q.pos
  rw [nonnegative_rat_ratio q positive.le] at bound
  refine ⟨bound.1, ?_⟩
  simpa only [rationalExponent, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, mul_comm]
    using bound.2

def periodIndex (q : ℚ) : ℤ := rationalExponent q / 13

def periodBase (q : ℚ) : ℚ := (2 : ℚ) ^ (13 * periodIndex q)

theorem periodBase_pos (q : ℚ) : 0 < periodBase q := zpow_pos (by norm_num) _

theorem next_period (j : ℤ) :
    (2 : ℚ) ^ (13 * (j + 1)) = 8192 * (2 : ℚ) ^ (13 * j) := by
  rw [show 13 * (j + 1) = 13 * j + 13 by ring,
    zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  norm_num
  ring

theorem periodBase_bounds (q : ℚ) (positive : 0 < q) :
    periodBase q ≤ q ∧ q < 8192 * periodBase q := by
  have exponent := rationalExponent_bounds q positive
  have lower : 13 * periodIndex q ≤ rationalExponent q := by unfold periodIndex; omega
  have upper : rationalExponent q + 1 ≤ 13 * (periodIndex q + 1) := by unfold periodIndex; omega
  constructor
  · exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) lower).trans exponent.1
  · apply exponent.2.trans_le
    have powers := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) upper
    rwa [next_period] at powers

def periodCeiling (t : ℚ) : ℕ :=
  if t ≤ 1 then 1 else if t ≤ 6 then 6 else if t ≤ 36 then 36 else
    if t ≤ 216 then 216 else if t ≤ 1296 then 1296 else 8192

theorem periodCeiling_bounds (t : ℚ) (lower : 1 ≤ t) (upper : t < 8192) :
    t ≤ (periodCeiling t : ℚ) ∧ (periodCeiling t : ℚ) < 7 * t := by
  unfold periodCeiling
  split_ifs <;> push_cast <;> constructor <;> linarith

/-- Integer period and one of the five permitted offsets, with no search over
an unbounded exponent range. -/
def ceilingChoice (j : ℤ) (t : ℚ) : ℤ × Fin 5 :=
  if t ≤ 1 then (j, 0) else if t ≤ 6 then (j, 1) else if t ≤ 36 then (j, 2) else
    if t ≤ 216 then (j, 3) else if t ≤ 1296 then (j, 4) else (j + 1, 0)

theorem ceilingChoice_value (j : ℤ) (t : ℚ) :
    (gridPoint (ceilingChoice j t).1 (ceilingChoice j t).2).value =
      (2 : ℚ) ^ (13 * j) * periodCeiling t := by
  unfold ceilingChoice periodCeiling
  split_ifs <;> norm_num [gridPoint, Dyadic.value, next_period] <;> ring

def periodicChoice (U shift : ℚ) : ℤ × Fin 5 :=
  ceilingChoice (periodIndex (U / shift)) ((U / shift) / periodBase (U / shift))

def periodicRound (U shift : ℚ) : ℚ :=
  if 0 < U then
    shift * (gridPoint (periodicChoice U shift).1 (periodicChoice U shift).2).value
  else 0

@[simp] theorem periodicRound_zero (shift : ℚ) : periodicRound 0 shift = 0 := by
  simp [periodicRound]

theorem periodicRound_formula (U shift : ℚ) (positive : 0 < U) :
    periodicRound U shift = shift * periodBase (U / shift) *
      periodCeiling ((U / shift) / periodBase (U / shift)) := by
  rw [periodicRound, ite_eq_left positive, periodicChoice, ceilingChoice_value]
  exact (mul_assoc _ _ _).symm

/-- The computation rounds upward, with strict inflation below seven. -/
theorem periodicRound_bounds (U shift : ℚ) (positive : 0 < U) (shiftPositive : 0 < shift) :
    U ≤ periodicRound U shift ∧ periodicRound U shift < 7 * U := by
  have basePositive := periodBase_pos (U / shift)
  have period := periodBase_bounds (U / shift) (div_pos positive shiftPositive)
  have threshold : 1 ≤ (U / shift) / periodBase (U / shift) ∧
      (U / shift) / periodBase (U / shift) < 8192 := by
    constructor
    · exact (le_div_iff₀ basePositive).mpr (by simpa using period.1)
    · exact (div_lt_iff₀ basePositive).mpr period.2
  have ceiling := periodCeiling_bounds _ threshold.1 threshold.2
  have scalePositive : 0 < shift * periodBase (U / shift) := mul_pos shiftPositive basePositive
  have identity : (shift * periodBase (U / shift)) * ((U / shift) / periodBase (U / shift)) = U := by
    field_simp
  rw [periodicRound_formula U shift positive]
  constructor
  · simpa only [identity] using mul_le_mul_of_nonneg_left ceiling.1 scalePositive.le
  · have bound := mul_lt_mul_of_pos_left ceiling.2 scalePositive
    calc
      _ < (shift * periodBase (U / shift)) * (7 * ((U / shift) / periodBase (U / shift))) := bound
      _ = 7 * ((shift * periodBase (U / shift)) * ((U / shift) / periodBase (U / shift))) := by ring
      _ = 7 * U := congrArg (fun x : ℚ => 7 * x) identity

/-- The two consecutive ratios: four sixes and the wraparound `512/81`. -/
theorem periodic_gap_ratios :
    (6 : ℚ) ≤ 512 / 81 ∧ (512 / 81 : ℚ) < 7 ∧ (6 : ℚ) ^ 4 * (512 / 81) = 2 ^ 13 := by
  norm_num

def eventIndex (U : ℚ) (s : Fin 5) : ℤ := periodIndex (U / (6 : ℚ) ^ s.val)

def eventShift (U : ℚ) (s : Fin 5) : ℚ := U / (gridPoint (eventIndex U s) s).value

theorem eventShift_bounds (U : ℚ) (positive : 0 < U) (s : Fin 5) :
    1 ≤ eventShift U s ∧ eventShift U s < 8192 := by
  have offsetPositive : (0 : ℚ) < 6 ^ s.val := by positivity
  have bounds := periodBase_bounds (U / (6 : ℚ) ^ s.val) (div_pos positive offsetPositive)
  have first := (le_div_iff₀ offsetPositive).mp bounds.1
  have second := (div_lt_iff₀ offsetPositive).mp bounds.2
  have pointPositive := gridPoint_pos (eventIndex U s) s
  constructor
  · apply (le_div_iff₀ pointPositive).mpr
    simpa only [one_mul, gridPoint, Dyadic.value, Nat.cast_pow, Nat.cast_ofNat,
      eventIndex, periodBase, mul_comm] using first
  · apply (div_lt_iff₀ pointPositive).mpr
    convert second using 1
    simp only [gridPoint, Dyadic.value, Nat.cast_pow, Nat.cast_ofNat, eventIndex, periodBase]
    ring

@[simp] theorem eventShift_identity (U : ℚ) (s : Fin 5) :
    eventShift U s * (gridPoint (eventIndex U s) s).value = U := by
  exact div_mul_cancel₀ _ (ne_of_gt (gridPoint_pos _ _))

/-- Actual positive rounded buckets satisfy the range needed for the common
denominator; neither side of that range is an additional input premise. -/
theorem periodicChoice_mass_range (d : Dyadic) (demandPositive : 0 < d.value)
    (n : ℕ) (positive : 0 < n) (shift : ℚ) (lowerShift : 1 ≤ shift) (upperShift : shift < 8192) :
    (n : ℚ) / 2 ^ 13 <
        d.value * (gridPoint (periodicChoice ((n : ℚ) / d.value) shift).1
          (periodicChoice ((n : ℚ) / d.value) shift).2).value ∧
      d.value * (gridPoint (periodicChoice ((n : ℚ) / d.value) shift).1
          (periodicChoice ((n : ℚ) / d.value) shift).2).value ≤ 7 * n := by
  let U : ℚ := n / d.value
  let g : ℚ := (gridPoint (periodicChoice U shift).1 (periodicChoice U shift).2).value
  have upos : 0 < U := div_pos (by exact_mod_cast positive) demandPositive
  have gpos : 0 < g := gridPoint_pos _ _
  have bounds := periodicRound_bounds U shift upos (lt_of_lt_of_le zero_lt_one lowerShift)
  have formula : periodicRound U shift = shift * g := by simp [periodicRound, upos, g]
  rw [formula] at bounds
  have identity : d.value * U = n := mul_div_cancel₀ _ demandPositive.ne'
  have massPositive : 0 < d.value * g := mul_pos demandPositive gpos
  change (n : ℚ) / 2 ^ 13 < d.value * g ∧ d.value * g ≤ 7 * n
  constructor
  · apply (div_lt_iff₀ (by norm_num : (0 : ℚ) < 2 ^ 13)).mpr
    have first := mul_le_mul_of_nonneg_left bounds.1 demandPositive.le
    have last := mul_lt_mul_of_pos_right upperShift massPositive
    norm_num
    nlinarith
  · have first := mul_le_mul_of_nonneg_right lowerShift gpos.le
    have last := mul_lt_mul_of_pos_left bounds.2 demandPositive
    nlinarith

theorem periodicChoice_mass_encoding (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (demandPositive : 0 < d.value) (n : ℕ) (positive : 0 < n)
    (shift : ℚ) (lowerShift : 1 ≤ shift) (upperShift : shift < 8192) :
    let c := periodicChoice ((n : ℚ) / d.value) shift
    (gridMass d c.1 c.2).value = (massNumerator42 (gridMass d c.1 c.2) : ℚ) / 2 ^ 42 ∧
      massNumerator42 (gridMass d c.1 c.2) ≤ 7 * n * 2 ^ 42 ∧
      (massNumerator42 (gridMass d c.1 c.2)).size ≤ (7 * n).size + 42 := by
  have bounds := periodicChoice_mass_range d demandPositive n positive shift lowerShift upperShift
  exact gridMass_encoding d bits _ _ n positive bounds.1 bounds.2

#print axioms periodicRound_bounds
#print axioms eventShift_bounds
#print axioms periodicChoice_mass_encoding

end BuyAtBulkTight.WordRam
