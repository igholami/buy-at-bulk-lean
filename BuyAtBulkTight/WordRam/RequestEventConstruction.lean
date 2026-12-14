import BuyAtBulkTight.WordRam.GeneratedPeriodicEvents
import BuyAtBulkTight.WordRam.EventTableLoopProgram

/-! Bounded arithmetic and prefix minima for the five-record request producer. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

theorem requestEventWorking_bound (n b w : ℕ) (numerator : n < 2 ^ b)
    (width : 2 ^ (100 + 2 * b) < 2 ^ w) :
    8192 < 2 ^ w ∧ n * 2 ^ 42 * 431 < 2 ^ w := by
  have lift (a : ℕ) (bound : a ≤ 100 + 2 * b) : 2 ^ a < 2 ^ w :=
    (Nat.pow_le_pow_right (by decide) bound).trans_lt width
  constructor
  · exact lift 13 (by omega)
  · have scaled := Nat.mul_lt_mul_of_pos_right numerator (Nat.two_pow_pos 42)
    have product := Nat.mul_lt_mul_of_lt_of_le scaled (by decide : 431 ≤ 512) (by decide : 0 < 512)
    apply product.trans_le
    have same : 2 ^ b * 2 ^ 42 * 512 = 2 ^ (b + 51) := by
      rw [show b + 51 = b + 42 + 9 by omega, pow_add, pow_add]
      norm_num
    rw [same]
    exact (lift _ (by omega)).le

def positiveEventBase (d : Dyadic) (n i : ℕ) : ℕ :=
  ((List.ofFn (eventDenominator d n)).take i).foldl min (n * 2 ^ 42)

@[simp] theorem positiveEventBase_zero (d : Dyadic) (n : ℕ) :
    positiveEventBase d n 0 = n * 2 ^ 42 := rfl

theorem positiveEventBase_succ (d : Dyadic) (n i : ℕ) (index : i < 5) :
    positiveEventBase d n (i + 1) = min (positiveEventBase d n i) (eventDenominator d n ⟨i, index⟩) := by
  unfold positiveEventBase
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using index)]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_ofFn]

private theorem foldMin_le (xs : List ℕ) (initial : ℕ) : xs.foldl min initial ≤ initial := by
  induction xs generalizing initial with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih (min initial x)).trans (min_le_left _ _)

theorem positiveEventBase_le (d : Dyadic) (n i : ℕ) : positiveEventBase d n i ≤ n * 2 ^ 42 :=
  foldMin_le _ _

private theorem foldMin_five (f : Fin 5 → ℕ) (initial : ℕ) (bound : f 0 ≤ initial) :
    (List.ofFn f).foldl min initial = minFive f := by
  change min (min (min (min (min initial (f 0)) (f 1)) (f 2)) (f 3)) (f 4) = _
  rw [min_eq_right bound]
  simp only [minFive, min_assoc]

theorem positiveEventBase_finish (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) :
    positiveEventBase d n 5 = requestBaseMass d n := by
  unfold positiveEventBase
  rw [List.take_of_length_le (by simp)]
  rw [requestBaseMass, ite_eq_right numerator.ne']
  exact foldMin_five _ _ (eventDenominator_le d bits positive n numerator 0)

theorem eventTableMinimum_actual (d : Dyadic) (n i : ℕ) :
    eventTableMinimum (2 ^ 42 * n) (eventDenominator d n) i = positiveEventBase d n i := by
  simp only [eventTableMinimum, positiveEventBase, Nat.mul_comm n (2 ^ 42)]

theorem requestEvents_numerators_pos (d : Dyadic) (n : ℕ) (positive : 0 < n) :
    (requestEvents d n).map ShiftEvent.numerator = List.replicate 5 (2 ^ 42 * n) := by
  simp only [requestEvents, List.map_ofFn, Function.comp_def, requestEvent,
    ite_eq_right positive.ne', Nat.mul_comm n (2 ^ 42), List.ofFn_const]

theorem requestEvents_denominators_pos (d : Dyadic) (n : ℕ) (positive : 0 < n) :
    (requestEvents d n).map ShiftEvent.denominator = List.ofFn (eventDenominator d n) := by
  simp only [requestEvents, List.map_ofFn, Function.comp_def, requestEvent, ite_eq_right positive.ne']

theorem requestEvents_decrements_pos (d : Dyadic) (n : ℕ) (positive : 0 < n) :
    (requestEvents d n).map ShiftEvent.decrement = List.ofFn (directDecrement d n) := by
  simp only [requestEvents, List.map_ofFn, Function.comp_def, requestEvent, ite_eq_right positive.ne']


#print axioms requestEventWorking_bound
#print axioms positiveEventBase_finish
#print axioms eventTableMinimum_actual

end BuyAtBulkTight.WordRam
