import BuyAtBulkTight.WordRam.PeriodicEventArithmetic
import BuyAtBulkTight.WordRam.PeriodicStepFunction

/-! Integer decrements for a periodic-shift sweep.  Six consecutive grid
masses supply the five jumps.  Their common-denominator numerators give exact
natural subtraction, including the lower bucket at an event tie. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open scoped BigOperators

def boundaryMass (d : Dyadic) (n j : ℕ) : Dyadic :=
  let k := cycleBaseIndex ((n : ℚ) / d.value) + j
  gridMass d (k / 5) (gridOffset k)

def boundaryNumerator (d : Dyadic) (n j : ℕ) : ℕ := massNumerator42 (boundaryMass d n j)

theorem boundaryMass_value (d : Dyadic) (n j : ℕ) :
    (boundaryMass d n j).value = d.value * cyclePoint ((n : ℚ) / d.value) j :=
  gridMass_value _ _ _

theorem cyclePoint_five_lt (U : ℚ) (positive : 0 < U) : cyclePoint U 5 < 7 * U := by
  have top := (cyclePoint_top U positive).1
  have gap : gridGapRatio (cycleBaseIndex U + 4) < (7 : ℚ) := by
    unfold gridGapRatio
    split_ifs <;> norm_num
  calc
    _ = gridGapRatio (cycleBaseIndex U + 4) * cyclePoint U 4 := cyclePoint_gap U 4
    _ < 7 * cyclePoint U 4 := mul_lt_mul_of_pos_right gap (cyclePoint_pos U 4)
    _ ≤ 7 * U := mul_le_mul_of_nonneg_left top (by norm_num)

theorem boundaryMass_bounds (d : Dyadic) (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n)
    (j : ℕ) (index : j ≤ 5) :
    (n : ℚ) / 2 ^ 13 < (boundaryMass d n j).value ∧ (boundaryMass d n j).value ≤ 7 * n := by
  let U : ℚ := n / d.value
  have labelPositive : 0 < U := div_pos (by exact_mod_cast numerator) positive
  have start := (cycleMass_bounds d positive n numerator (0 : Fin 5)).1
  rw [cycleMass_value] at start
  have first := (cyclePoint_mono U).monotone (show 0 ≤ j from Nat.zero_le _)
  have last := (cyclePoint_mono U).monotone index
  have top := cyclePoint_five_lt U labelPositive
  have identity : d.value * U = n := mul_div_cancel₀ _ positive.ne'
  rw [boundaryMass_value]
  constructor
  · exact start.trans_le (mul_le_mul_of_nonneg_left first positive.le)
  · have bound := mul_le_mul_of_nonneg_left (last.trans top.le) positive.le
    nlinarith only [bound, identity]

theorem boundaryNumerator_encoding (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) (j : ℕ) (index : j ≤ 5) :
    (boundaryMass d n j).value = (boundaryNumerator d n j : ℚ) / 2 ^ 42 ∧
      boundaryNumerator d n j ≤ 7 * n * 2 ^ 42 := by
  have bounds := boundaryMass_bounds d positive n numerator j index
  rw [boundaryMass_value] at bounds
  have encoded := gridMass_encoding d bits
    ((cycleBaseIndex ((n : ℚ) / d.value) + j) / 5)
    (gridOffset (cycleBaseIndex ((n : ℚ) / d.value) + j)) n numerator bounds.1 bounds.2
  exact ⟨encoded.1, encoded.2.1⟩

theorem boundaryNumerator_mono (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) (j k : ℕ)
    (order : j ≤ k) (index : k ≤ 5) : boundaryNumerator d n j ≤ boundaryNumerator d n k := by
  have first := (boundaryNumerator_encoding d bits positive n numerator j (order.trans index)).1
  have second := (boundaryNumerator_encoding d bits positive n numerator k index).1
  have monotone := mul_le_mul_of_nonneg_left ((cyclePoint_mono ((n : ℚ) / d.value)).monotone order)
    positive.le
  rw [← boundaryMass_value, ← boundaryMass_value, first, second,
    div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 2 ^ 42)] at monotone
  exact_mod_cast monotone

def eventDecrement (d : Dyadic) (n : ℕ) (i : Fin 5) : ℕ :=
  boundaryNumerator d n (i.val + 1) - boundaryNumerator d n i.val

theorem eventDecrement_value (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) (i : Fin 5) :
    (eventDecrement d n i : ℚ) / 2 ^ 42 = d.value * cycleIncrement ((n : ℚ) / d.value) i := by
  have first := (boundaryNumerator_encoding d bits positive n numerator i.val (by omega)).1
  have second := (boundaryNumerator_encoding d bits positive n numerator (i.val + 1) (by omega)).1
  have order := boundaryNumerator_mono d bits positive n numerator i.val (i.val + 1) (by omega) (by omega)
  rw [eventDecrement, Nat.cast_sub order, sub_div, ← first, ← second,
    boundaryMass_value, boundaryMass_value, cycleIncrement]
  ring

def integerCycleStep (d : Dyadic) (n : ℕ) (shift : ℚ) : ℕ :=
  boundaryNumerator d n 0 + ∑ i : Fin 5,
    if shift < cycleEvent ((n : ℚ) / d.value) i then eventDecrement d n i else 0

theorem integerCycleStep_value (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) (shift : ℚ) :
    (integerCycleStep d n shift : ℚ) / 2 ^ 42 = d.value * cycleStep ((n : ℚ) / d.value) shift := by
  have base := (boundaryNumerator_encoding d bits positive n numerator 0 (by omega)).1
  rw [boundaryMass_value] at base
  simp only [integerCycleStep, Nat.cast_add, Nat.cast_sum, apply_ite, Nat.cast_zero,
    div_eq_mul_inv, add_mul, Finset.sum_mul, cycleStep, mul_add, Finset.mul_sum]
  congr 1
  · simpa only [div_eq_mul_inv] using base.symm
  · apply Finset.sum_congr rfl
    intro i _
    split_ifs
    · simpa only [div_eq_mul_inv] using eventDecrement_value d bits positive n numerator i
    · simp

theorem integerCycleStep_actual (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) (shift : ℚ)
    (lower : 1 ≤ shift) (upper : shift < 8192) :
    d.value * periodicRound ((n : ℚ) / d.value) shift =
      shift * (integerCycleStep d n shift : ℚ) / 2 ^ 42 := by
  have labelPositive : (0 : ℚ) < n / d.value := div_pos (by exact_mod_cast numerator) positive
  rw [periodicRound_step _ _ labelPositive lower upper]
  calc
    _ = shift * (d.value * cycleStep ((n : ℚ) / d.value) shift) := by ring
    _ = _ := by rw [← integerCycleStep_value d bits positive n numerator shift]; ring

theorem eventDecrement_sum (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) :
    boundaryNumerator d n 0 + (∑ i : Fin 5, eventDecrement d n i) = boundaryNumerator d n 5 := by
  have consecutive (j : ℕ) (index : j < 5) : boundaryNumerator d n j ≤ boundaryNumerator d n (j + 1) :=
    boundaryNumerator_mono d bits positive n numerator j (j + 1) (by omega) (by omega)
  have h0 := consecutive 0 (by decide)
  have h1 := consecutive 1 (by decide)
  have h2 := consecutive 2 (by decide)
  have h3 := consecutive 3 (by decide)
  have h4 := consecutive 4 (by decide)
  norm_num at h0 h1 h2 h3 h4
  norm_num [eventDecrement, Fin.sum_univ_succ]
  omega

#print axioms integerCycleStep_actual
#print axioms eventDecrement_sum

end BuyAtBulkTight.WordRam
