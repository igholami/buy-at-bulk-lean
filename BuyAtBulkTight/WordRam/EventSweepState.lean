import BuyAtBulkTight.WordRam.EventSweepOptimality

/-! The four-word accumulator of the event-array scan.  Its fold is proved
equal to the sample-selection function, and every prefix preserves the
integer bounds needed by the verified cross-product comparison. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

structure SweepState where
  total : ℕ
  best : ShiftSample
deriving DecidableEq, Repr

def sweepStateStep (state : SweepState) (event : ShiftEvent) : SweepState :=
  let next := state.total - event.decrement
  let candidate := event.sample next
  ⟨next, if candidate.numerator * candidate.mass * state.best.denominator ≤
      state.best.numerator * state.best.mass * candidate.denominator then candidate else state.best⟩

theorem sweepStateFold_best (events : List ShiftEvent) (total : ℕ) (best : ShiftSample) :
    (events.foldl sweepStateStep ⟨total, best⟩).best =
      minimumSamples best (scanEventSamples total events) := by
  induction events generalizing total best with
  | nil => rfl
  | cons event rest ih =>
    simp only [List.foldl_cons, sweepStateStep, scanEventSamples, minimumSamples]
    exact ih _ _

theorem sweepStateFold_total (events : List ShiftEvent) (total : ℕ) (best : ShiftSample) :
    (events.foldl sweepStateStep ⟨total, best⟩).total = total - eventDropSum events := by
  induction events generalizing total best with
  | nil => simp [eventDropSum]
  | cons event rest ih =>
    simp only [List.foldl_cons, sweepStateStep]
    rw [ih]
    simp only [eventDropSum, List.map_cons, List.sum_cons, Nat.sub_sub]

def SweepBounded (P Q T : ℕ) (state : SweepState) : Prop :=
  state.total ≤ T ∧ state.best.numerator ≤ P ∧ 0 < state.best.denominator ∧
    state.best.denominator ≤ Q ∧ state.best.mass ≤ T

theorem sweepStateStep_bounded (P Q T : ℕ) (state : SweepState) (event : ShiftEvent)
    (before : SweepBounded P Q T state)
    (numerator : event.numerator ≤ P) (positive : 0 < event.denominator) (denominator : event.denominator ≤ Q) :
    SweepBounded P Q T (sweepStateStep state event) := by
  have next : state.total - event.decrement ≤ T := (Nat.sub_le _ _).trans before.1
  change SweepBounded P Q T
    ⟨state.total - event.decrement,
      if event.numerator * (state.total - event.decrement) * state.best.denominator ≤
          state.best.numerator * state.best.mass * event.denominator then
        ⟨event.numerator, event.denominator, state.total - event.decrement⟩ else state.best⟩
  by_cases chosen : event.numerator * (state.total - event.decrement) * state.best.denominator ≤
      state.best.numerator * state.best.mass * event.denominator
  · rw [if_pos chosen]
    exact ⟨next, numerator, positive, denominator, next⟩
  · rw [if_neg chosen]
    exact ⟨next, before.2⟩

theorem sweepStateFold_bounded (P Q T : ℕ) (events : List ShiftEvent) (state : SweepState)
    (initial : SweepBounded P Q T state)
    (entries : ∀ event ∈ events, event.numerator ≤ P ∧ 0 < event.denominator ∧ event.denominator ≤ Q) :
    SweepBounded P Q T (events.foldl sweepStateStep state) := by
  induction events generalizing state with
  | nil => exact initial
  | cons event rest ih =>
    have entry := entries event List.mem_cons_self
    exact ih (sweepStateStep state event)
      (sweepStateStep_bounded P Q T state event initial entry.1 entry.2.1 entry.2.2)
      (fun next member => entries next (List.mem_cons_of_mem _ member))

def sweepStateAt (total : ℕ) (events : List ShiftEvent) (i : ℕ) : SweepState :=
  (events.take i).foldl sweepStateStep ⟨total, ⟨1, 1, total⟩⟩

@[simp] theorem sweepStateAt_zero (total : ℕ) (events : List ShiftEvent) :
    sweepStateAt total events 0 = ⟨total, ⟨1, 1, total⟩⟩ := rfl

theorem sweepStateAt_succ (total : ℕ) (events : List ShiftEvent) (i : ℕ) (index : i < events.length) :
    sweepStateAt total events (i + 1) = sweepStateStep (sweepStateAt total events i) events[i] := by
  unfold sweepStateAt
  rw [List.take_add_one, List.getElem?_eq_getElem index]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem sweepStateAt_bounded (P Q T total : ℕ) (events : List ShiftEvent)
    (numeratorOne : 1 ≤ P) (denominatorOne : 1 ≤ Q) (mass : total ≤ T)
    (entries : ∀ event ∈ events, event.numerator ≤ P ∧ 0 < event.denominator ∧ event.denominator ≤ Q)
    (i : ℕ) : SweepBounded P Q T (sweepStateAt total events i) :=
  sweepStateFold_bounded P Q T (events.take i) _ ⟨mass, numeratorOne, by norm_num, denominatorOne, mass⟩
    (fun event member => entries event (List.mem_of_mem_take member))

theorem sweepStateAt_finish (base : ℕ) (events : List ShiftEvent) :
    (sweepStateAt (base + eventDropSum events) events events.length).best = sweepChoice base events := by
  unfold sweepStateAt
  rw [List.take_length, sweepStateFold_best]
  rfl

#print axioms sweepStateAt_bounded
#print axioms sweepStateAt_finish

end BuyAtBulkTight.WordRam
