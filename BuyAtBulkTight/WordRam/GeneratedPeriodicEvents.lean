import BuyAtBulkTight.WordRam.EventDecrementConstruction
import BuyAtBulkTight.WordRam.EventSweepSelection

/-! The actual five bounded integer records for one rounded demand and one
integer path numerator.  Zero labels produce harmless records at shift one.
The base mass is the minimum of five computed denominators, so its definition
does not evaluate an unbounded dyadic power or a rational normalization. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open scoped BigOperators

def minFive (f : Fin 5 → ℕ) : ℕ := min (f 0) (min (f 1) (min (f 2) (min (f 3) (f 4))))

theorem minFive_le (f : Fin 5 → ℕ) (s : Fin 5) : minFive f ≤ f s := by
  fin_cases s <;> simp [minFive, min_le_iff]

theorem le_minFive (f : Fin 5 → ℕ) (n : ℕ) (lower : ∀ s, n ≤ f s) : n ≤ minFive f :=
  le_min (lower 0) (le_min (lower 1) (le_min (lower 2) (le_min (lower 3) (lower 4))))

def requestBaseMass (d : Dyadic) (n : ℕ) : ℕ :=
  if n = 0 then 0 else minFive (eventDenominator d n)

def requestEvent (d : Dyadic) (n : ℕ) (s : Fin 5) : ShiftEvent :=
  if n = 0 then ⟨1, 1, 0⟩ else
    ⟨n * 2 ^ 42, eventDenominator d n s, directDecrement d n s⟩

def requestEvents (d : Dyadic) (n : ℕ) : List ShiftEvent := List.ofFn (requestEvent d n)

@[simp] theorem requestEvents_length (d : Dyadic) (n : ℕ) : (requestEvents d n).length = 5 := by
  simp [requestEvents]

theorem requestBaseMass_eq (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) :
    requestBaseMass d n = boundaryNumerator d n 0 := by
  rw [requestBaseMass, ite_eq_right numerator.ne']
  apply le_antisymm
  · have bound := minFive_le (eventDenominator d n) (cycleOffset ((n : ℚ) / d.value) 0)
    simpa only [eventDenominator_cycle d bits positive n numerator, Fin.val_zero] using bound
  · apply le_minFive
    intro s
    obtain ⟨i, rfl⟩ := (cycleOffset_bijective ((n : ℚ) / d.value)).2 s
    rw [eventDenominator_cycle d bits positive n numerator]
    exact boundaryNumerator_mono d bits positive n numerator 0 i.val (Nat.zero_le _) (by omega)

theorem requestEvent_shift (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) (s : Fin 5) :
    (requestEvent d n s).shift = eventShift ((n : ℚ) / d.value) s := by
  simp only [requestEvent, ite_eq_right numerator.ne', ShiftEvent.shift]
  exact (eventDenominator_fraction d bits positive n numerator s).symm

theorem requestEvent_cycle (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) (i : Fin 5) :
    (requestEvent d n (cycleOffset ((n : ℚ) / d.value) i)).shift =
      cycleEvent ((n : ℚ) / d.value) i := by
  rw [requestEvent_shift d bits positive n numerator]
  exact (cycleEvent_eq_eventShift _ (div_pos (by exact_mod_cast numerator) positive) i).symm

theorem requestEvent_bounds (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (s : Fin 5) :
    (requestEvent d n s).numerator ≤ max 1 (n * 2 ^ 42) ∧
      0 < (requestEvent d n s).denominator ∧
      (requestEvent d n s).denominator ≤ max 1 (n * 2 ^ 42) ∧
      1 ≤ (requestEvent d n s).shift ∧ (requestEvent d n s).shift < 8192 := by
  by_cases zero : n = 0
  · simp [requestEvent, zero, ShiftEvent.shift]
  · have numerator : 0 < n := Nat.pos_of_ne_zero zero
    have bounds := eventShift_bounds ((n : ℚ) / d.value)
      (div_pos (by exact_mod_cast numerator) positive) s
    have shift := requestEvent_shift d bits positive n numerator s
    refine ⟨?_, ?_, ?_, by rw [shift]; exact bounds.1, by rw [shift]; exact bounds.2⟩
    · simpa only [requestEvent, ite_eq_right zero] using le_max_right 1 (n * 2 ^ 42)
    · simpa only [requestEvent, ite_eq_right zero] using eventDenominator_pos d positive n s
    · simpa only [requestEvent, ite_eq_right zero] using
        (eventDenominator_le d bits positive n numerator s).trans (le_max_right 1 _)

theorem requestEvents_drop_sum (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) :
    eventDropSum (requestEvents d n) = ∑ i : Fin 5, eventDecrement d n i := by
  simp only [eventDropSum, requestEvents, List.map_ofFn, List.sum_ofFn, requestEvent,
    Function.comp_apply, ite_eq_right numerator.ne']
  exact (Fintype.sum_bijective (cycleOffset ((n : ℚ) / d.value))
    (cycleOffset_bijective _) (eventDecrement d n) (directDecrement d n)
    (fun i => (directDecrement_cycle d bits positive n numerator i).symm)).symm

theorem requestEvents_initial (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) :
    requestBaseMass d n + eventDropSum (requestEvents d n) = boundaryNumerator d n 5 := by
  rw [requestBaseMass_eq d bits positive n numerator, requestEvents_drop_sum d bits positive n numerator]
  exact eventDecrement_sum d bits positive n numerator

theorem requestEvents_initial_le (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) :
    requestBaseMass d n + eventDropSum (requestEvents d n) ≤ 7 * n * 2 ^ 42 := by
  by_cases zero : n = 0
  · simp [requestBaseMass, eventDropSum, requestEvents, requestEvent, zero]
  · rw [requestEvents_initial d bits positive n (Nat.pos_of_ne_zero zero)]
    exact (boundaryNumerator_encoding d bits positive n (Nat.pos_of_ne_zero zero) 5 le_rfl).2

theorem requestEvents_remaining (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (numerator : 0 < n) (shift : ℚ) :
    requestBaseMass d n + remainingDrops (requestEvents d n) shift = integerCycleStep d n shift := by
  rw [requestBaseMass_eq d bits positive n numerator]
  unfold integerCycleStep
  congr 1
  simp only [remainingDrops, requestEvents, List.map_ofFn, List.sum_ofFn]
  apply Eq.symm
  refine Fintype.sum_bijective (cycleOffset ((n : ℚ) / d.value)) (cycleOffset_bijective _)
    (fun i => if shift < cycleEvent ((n : ℚ) / d.value) i then eventDecrement d n i else 0)
    (fun s => if shift < (requestEvent d n s).shift then (requestEvent d n s).decrement else 0) ?_
  intro i
  rw [requestEvent_cycle d bits positive n numerator]
  simp only [requestEvent, ite_eq_right numerator.ne', directDecrement_cycle d bits positive n numerator]

theorem requestEvents_actual (d : Dyadic) (bits : d.mantissa.size ≤ 18)
    (positive : 0 < d.value) (n : ℕ) (shift : ℚ) (lower : 1 ≤ shift) (upper : shift < 8192) :
    eventStepObjective (requestBaseMass d n) (requestEvents d n) shift =
      d.value * periodicRound ((n : ℚ) / d.value) shift := by
  by_cases zero : n = 0
  · simp [eventStepObjective, requestBaseMass, remainingDrops, requestEvents, requestEvent,
      zero, periodicRound]
  · unfold eventStepObjective
    rw [requestEvents_remaining d bits positive n (Nat.pos_of_ne_zero zero) shift]
    exact (integerCycleStep_actual d bits positive n (Nat.pos_of_ne_zero zero) shift lower upper).symm

#print axioms requestEvents_actual
#print axioms requestEvents_initial_le

end BuyAtBulkTight.WordRam
