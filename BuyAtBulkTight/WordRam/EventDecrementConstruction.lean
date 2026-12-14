import BuyAtBulkTight.WordRam.EventMassConstruction
import BuyAtBulkTight.WordRam.PeriodicIntegerSteps

/-! The five offsets can be generated independently in constant many bounded
integer operations after their event denominators are known.  Their drop
values are exactly the natural decrements of the periodic step function. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

def cycleOffset (U : ℚ) (i : Fin 5) : Fin 5 := gridOffset (cycleBaseIndex U + i.val)

theorem cycleOffset_injective (U : ℚ) : Function.Injective (cycleOffset U) := by
  intro i j equal
  have value := congrArg Fin.val equal
  have first := i.isLt
  have second := j.isLt
  apply Fin.ext
  unfold cycleOffset gridOffset at value
  dsimp only at value
  omega

theorem cycleOffset_bijective (U : ℚ) : Function.Bijective (cycleOffset U) :=
  Finite.injective_iff_bijective.mp (cycleOffset_injective U)

theorem eventDenominator_cycle (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) (i : Fin 5) :
    eventDenominator d n (cycleOffset ((n : ℚ) / d.value) i) = boundaryNumerator d n i.val := by
  let U : ℚ := n / d.value
  have labelPositive : 0 < U := div_pos (by exact_mod_cast numerator) positive
  have eventEquality := cycleEvent_eq_eventShift U labelPositive i
  change cycleEvent U i = eventShift U (cycleOffset U i) at eventEquality
  have first := cycleEvent_identity U i
  have second := eventShift_identity U (cycleOffset U i)
  rw [← eventEquality] at second
  have points : cyclePoint U i.val = (gridPoint (eventIndex U (cycleOffset U i)) (cycleOffset U i)).value :=
    mul_left_cancel₀ (zero_lt_one.trans_le (cycleEvent_bounds U labelPositive i).1).ne'
      (first.trans second.symm)
  have eventEncoding := eventDenominator_value d bits positive n numerator (cycleOffset U i)
  have boundaryEncoding := (boundaryNumerator_encoding d bits positive n numerator i.val (by omega)).1
  rw [gridMass_value, ← points] at eventEncoding
  rw [boundaryMass_value] at boundaryEncoding
  have equal := (div_left_inj' (by norm_num : (2 : ℚ) ^ 42 ≠ 0)).mp
    (eventEncoding.symm.trans boundaryEncoding)
  exact_mod_cast equal

def offsetDecrement (denominator : ℕ) (s : Fin 5) : ℕ :=
  if s.val = 4 then (denominator / 81) * 431 else denominator * 5

theorem eventDenominator_divisible (d : Dyadic) (n : ℕ) (s : Fin 5) (last : s.val = 4) :
    81 ∣ eventDenominator d n s := by
  unfold eventDenominator eventMantissa
  rw [last]
  refine ⟨d.mantissa * 16 * 2 ^ eventMassShift (quotientRank29 n (d.mantissa * 6 ^ 4))
    (signedResidue13 (signedCode d.exponent)), ?_⟩
  ring

theorem offsetDecrement_value (denominator : ℕ) (s : Fin 5)
    (divisible : s.val = 4 → 81 ∣ denominator) :
    (offsetDecrement denominator s : ℚ) =
      ((if s.val = 4 then (512 / 81 : ℚ) else 6) - 1) * denominator := by
  by_cases last : s.val = 4
  · have identity := congrArg (fun x : ℕ => (x : ℚ)) (Nat.div_mul_cancel (divisible last))
    push_cast at identity
    simp only [offsetDecrement, ite_eq_left last, Nat.cast_mul]
    norm_num at identity ⊢
    nlinarith only [identity]
  · simp only [offsetDecrement, ite_eq_right last, Nat.cast_mul]
    norm_num
    ring

def directDecrement (d : Dyadic) (n : ℕ) (s : Fin 5) : ℕ :=
  offsetDecrement (eventDenominator d n s) s

theorem cycleOffset_gap (U : ℚ) (i : Fin 5) :
    (if (cycleOffset U i).val = 4 then (512 / 81 : ℚ) else 6) =
      gridGapRatio (cycleBaseIndex U + i.val) := by
  have remainder : (cycleOffset U i).val = 4 ↔ (cycleBaseIndex U + i.val) % 5 = 4 := by
    unfold cycleOffset gridOffset
    dsimp only
    omega
  simp only [remainder, gridGapRatio]

theorem directDecrement_cycle (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) (i : Fin 5) :
    directDecrement d n (cycleOffset ((n : ℚ) / d.value) i) = eventDecrement d n i := by
  let U : ℚ := n / d.value
  have first := offsetDecrement_value (eventDenominator d n (cycleOffset U i)) (cycleOffset U i)
    (eventDenominator_divisible d n (cycleOffset U i))
  rw [cycleOffset_gap] at first
  have base := (boundaryNumerator_encoding d bits positive n numerator i.val (by omega)).1
  rw [boundaryMass_value] at base
  have value : (directDecrement d n (cycleOffset U i) : ℚ) / 2 ^ 42 =
      d.value * cycleIncrement U i := by
    change (offsetDecrement (eventDenominator d n (cycleOffset U i)) (cycleOffset U i) : ℚ) / 2 ^ 42 = _
    rw [first, mul_div_assoc, eventDenominator_cycle d bits positive n numerator i,
      ← base, cycleIncrement_formula]
    ring
  have equal := value.trans (eventDecrement_value d bits positive n numerator i).symm
  have castEqual := (div_left_inj' (by norm_num : (2 : ℚ) ^ 42 ≠ 0)).mp equal
  exact_mod_cast castEqual

theorem directDecrement_le (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) (s : Fin 5) :
    directDecrement d n s ≤ 6 * n * 2 ^ 42 := by
  have denBound := eventDenominator_le d bits positive n numerator s
  have value := offsetDecrement_value (eventDenominator d n s) s (eventDenominator_divisible d n s)
  have ratio : ((if s.val = 4 then (512 / 81 : ℚ) else 6) - 1) ≤ 6 := by
    split_ifs <;> norm_num
  have bound := mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg (eventDenominator d n s) : (0 : ℚ) ≤ _)
  rw [← value] at bound
  have integral : offsetDecrement (eventDenominator d n s) s ≤ 6 * eventDenominator d n s := by
    exact_mod_cast bound
  change offsetDecrement (eventDenominator d n s) s ≤ _
  exact integral.trans (by nlinarith only [denBound])

#print axioms eventDenominator_cycle
#print axioms directDecrement_cycle
#print axioms directDecrement_le

end BuyAtBulkTight.WordRam
