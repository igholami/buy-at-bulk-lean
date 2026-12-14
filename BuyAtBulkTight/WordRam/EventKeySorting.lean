import BuyAtBulkTight.WordRam.GeneratedEventAveraging
import BuyAtBulkTight.Execution.OccurrenceKeys

/-! Sorting periodic events by bounded integer keys and retaining their
payload positions.  The sorted natural-key array is exactly the one produced
by the verified occurrence-index encoder and merge sort. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open BuyAtBulkTight.Execution
open scoped BigOperators

def eventKeys (cap : ℕ) (events : List ShiftEvent) : List ℕ :=
  events.map fun event => fractionKey cap event.numerator event.denominator

def eventAtKey (events : List ShiftEvent) (key : ℕ) : ShiftEvent :=
  events.getD (key % (events.length + 1)) ⟨0, 1, 0⟩

def sortedEvents (cap : ℕ) (events : List ShiftEvent) : List ShiftEvent :=
  (OccurrenceKeys.sorted (eventKeys cap events)).map (eventAtKey events)

theorem eventAtKey_index (events : List ShiftEvent) (label i : ℕ) (index : i < events.length) :
    eventAtKey events (OccurrenceKeys.key events.length label i) = events[i] := by
  rw [eventAtKey, OccurrenceKeys.key_mod index.le, List.getD_eq_getElem _ _ index]

theorem eventKeys_getD (cap : ℕ) (events : List ShiftEvent) (i : ℕ) (index : i < events.length) :
    (eventKeys cap events).getD i 0 = fractionKey cap events[i].numerator events[i].denominator := by
  rw [List.getD_eq_getElem _ _ (by simpa [eventKeys] using index)]
  simp only [eventKeys, List.getElem_map]

theorem eventAtKey_raw (cap : ℕ) (events : List ShiftEvent) :
    (OccurrenceKeys.raw (eventKeys cap events)).map (eventAtKey events) = events := by
  apply List.ext_getElem
  · simp [eventKeys]
  · intro i left right
    rw [List.getElem_map, OccurrenceKeys.raw_getElem (by simpa [eventKeys] using right)]
    simp only [eventKeys, List.length_map, List.getElem_map]
    exact eventAtKey_index events _ i right

theorem sortedEvents_perm (cap : ℕ) (events : List ShiftEvent) :
    (sortedEvents cap events).Perm events := by
  have permutation := (List.mergeSort_perm (OccurrenceKeys.raw (eventKeys cap events)) (· ≤ ·)).map
    (eventAtKey events)
  rw [eventAtKey_raw] at permutation
  exact permutation

theorem sortedEventKey_origin (cap : ℕ) (events : List ShiftEvent) (key : ℕ)
    (member : key ∈ OccurrenceKeys.sorted (eventKeys cap events)) :
    ∃ i, i < events.length ∧
      key = OccurrenceKeys.key events.length
        (fractionKey cap (events.getD i ⟨0, 1, 0⟩).numerator (events.getD i ⟨0, 1, 0⟩).denominator) i := by
  obtain ⟨i, index, equal⟩ := OccurrenceKeys.sorted_mem.mp member
  have index' : i < events.length := by simpa [eventKeys] using index
  refine ⟨i, index', ?_⟩
  rw [eventKeys_getD cap events i index'] at equal
  simpa only [eventKeys, List.length_map, List.getD_eq_getElem _ _ index'] using equal.symm

theorem sortedEventKey_index (cap : ℕ) (events : List ShiftEvent) (key : ℕ)
    (member : key ∈ OccurrenceKeys.sorted (eventKeys cap events)) :
    key % (events.length + 1) < events.length := by
  obtain ⟨i, index, rfl⟩ := sortedEventKey_origin cap events key member
  rwa [OccurrenceKeys.key_mod index.le]

theorem sortedEventKey_div (cap : ℕ) (events : List ShiftEvent) (key : ℕ)
    (member : key ∈ OccurrenceKeys.sorted (eventKeys cap events)) :
    key / (events.length + 1) =
      fractionKey cap (eventAtKey events key).numerator (eventAtKey events key).denominator := by
  obtain ⟨i, index, rfl⟩ := sortedEventKey_origin cap events key member
  rw [OccurrenceKeys.key_div index.le, eventAtKey_index events _ i index,
    List.getD_eq_getElem _ _ index]

theorem sortedEvents_pairwise (cap : ℕ) (events : List ShiftEvent)
    (denominators : ∀ event ∈ events, 0 < event.denominator ∧ event.denominator ≤ cap) :
    (sortedEvents cap events).Pairwise (fun first second => first.shift ≤ second.shift) := by
  apply List.pairwise_map.mpr
  refine (OccurrenceKeys.sorted_pairwise (eventKeys cap events)).imp_of_mem ?_
  intro first second firstMember secondMember order
  have firstIndex := sortedEventKey_index cap events first firstMember
  have secondIndex := sortedEventKey_index cap events second secondMember
  have firstBound := denominators (eventAtKey events first) (by
    unfold eventAtKey; rw [List.getD_eq_getElem _ _ firstIndex]; exact List.getElem_mem firstIndex)
  have secondBound := denominators (eventAtKey events second) (by
    unfold eventAtKey; rw [List.getD_eq_getElem _ _ secondIndex]; exact List.getElem_mem secondIndex)
  apply (fractionKey_le_iff cap _ _ _ _ firstBound.1 secondBound.1 firstBound.2 secondBound.2).mp
  rw [← sortedEventKey_div cap events first firstMember,
    ← sortedEventKey_div cap events second secondMember]
  exact Nat.div_le_div_right order

def sortedPeriodicShift {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ) (cap : ℕ) : ℚ :=
  (sweepChoice (periodicBaseMass d n) (sortedEvents cap (periodicEvents d n))).shift

theorem sortedPeriodicShift_good {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (bits : ∀ i, (d i).mantissa.size ≤ 18) (positive : ∀ i, 0 < (d i).value)
    (cap : ℕ) (bounded : ∀ i, max 1 (n i * 2 ^ 42) ≤ cap) :
    1 ≤ sortedPeriodicShift d n cap ∧ sortedPeriodicShift d n cap < 8192 ∧
      (∑ i, (d i).value * periodicRound ((n i : ℚ) / (d i).value) (sortedPeriodicShift d n cap)) ≤
        (45 / 16 : ℚ) * ∑ i, (n i : ℚ) := by
  apply periodicSweep_good d n bits positive _ (sortedEvents_perm cap _)
  apply sortedEvents_pairwise
  intro event member
  obtain ⟨i, s, rfl⟩ := periodicEvents_origin d n event member
  have bounds := requestEvent_bounds (d i) (bits i) (positive i) (n i) s
  exact ⟨bounds.2.1, bounds.2.2.1.trans (bounded i)⟩

#print axioms sortedEvents_perm
#print axioms sortedEvents_pairwise
#print axioms sortedPeriodicShift_good

end BuyAtBulkTight.WordRam
