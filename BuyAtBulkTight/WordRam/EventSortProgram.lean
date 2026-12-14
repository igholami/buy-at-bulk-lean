import BuyAtBulkTight.WordRam.EventKeyArrayProgram
import BuyAtBulkTight.WordRam.EventGatherProgram
import BuyAtBulkTight.Execution.SparseOccurrenceIndexMachine

/-! A closed event sorting program: compute fraction keys, encode their
positions, run the verified merge sort, and gather all three event fields.
The cost includes every pass and the actual recursive sorter. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep
open BuyAtBulkTight.Execution

structure EventSortBuffers where
  keys : List ℕ
  index : List ℕ
  temporary : List ℕ
  numerators : List ℕ
  denominators : List ℕ
  decrements : List ℕ

def EventSortBuffers.Sized (buffer : EventSortBuffers) (n : ℕ) : Prop :=
  buffer.keys.length = n ∧ buffer.index.length = n ∧ buffer.temporary.length = n ∧
    buffer.numerators.length = n ∧ buffer.denominators.length = n ∧ buffer.decrements.length = n

wram_def sortEventArrays (keys sorter gather : ℕ)
    (cap, pn, pq, pd, count, pk, pi, pt, on, oq, od) {
  result := keys(cap, pn, pq, count, pk)
  result := sorter(pk, count, pi, pt)
  result := gather(pi, pn, pq, pd, count, on, oq, od)
  return 0
}

def sortEventArraysSpec (w cap maximum : ℕ) : Spec (List ShiftEvent × EventSortBuffers) where
  pre := fun (events, buffer) args =>
    ⨆ (pn : ℕ) (pq : ℕ) (pd : ℕ) (pk : ℕ) (pi : ℕ) (pt : ℕ) (on : ℕ) (oq : ℕ) (od : ℕ),
    ⌜args = [cap, pn, pq, pd, events.length, pk, pi, pt, on, oq, od] ∧
      buffer.Sized events.length ∧ events.length + 1 < 2 ^ w ∧ 2 < 2 ^ w ∧ cap ^ 2 < 2 ^ w ∧
      (∀ event ∈ events, 0 < event.denominator ∧ event.numerator * cap ^ 2 < 2 ^ w) ∧
      (∀ key ∈ eventKeys cap events, key ≤ maximum) ∧
      (maximum + 1) * (events.length + 1) < 2 ^ w⌝ *
      Assn.list pn (events.map ShiftEvent.numerator) * Assn.list pq (events.map ShiftEvent.denominator) *
      Assn.list pd (events.map ShiftEvent.decrement) *
      Assn.list pk buffer.keys * Assn.list pi buffer.index * Assn.list pt buffer.temporary *
      Assn.list on buffer.numerators * Assn.list oq buffer.denominators * Assn.list od buffer.decrements
  post := fun (events, _) args value =>
    ⨆ (pn : ℕ) (pq : ℕ) (pd : ℕ) (pk : ℕ) (pi : ℕ) (pt : ℕ) (on : ℕ) (oq : ℕ) (od : ℕ)
      (temporary : List ℕ),
    ⌜args = [cap, pn, pq, pd, events.length, pk, pi, pt, on, oq, od] ∧
      value = 0 ∧ temporary.length = events.length⌝ *
      Assn.list pn (events.map ShiftEvent.numerator) * Assn.list pq (events.map ShiftEvent.denominator) *
      Assn.list pd (events.map ShiftEvent.decrement) *
      Assn.list pk (eventKeys cap events) * Assn.list pi (OccurrenceKeys.sorted (eventKeys cap events)) *
      Assn.list pt temporary *
      Assn.list on ((sortedEvents cap events).map ShiftEvent.numerator) *
      Assn.list oq ((sortedEvents cap events).map ShiftEvent.denominator) *
      Assn.list od ((sortedEvents cap events).map ShiftEvent.decrement)

def eventSortCost (n : ℕ) : ℕ := 400 * n + 500 + Std.msortCost 43 17 n

theorem sortEventArrays_meets {w cap maximum : ℕ} {program : Program} {f keys keyer sorter gather : ℕ}
    (placed : program.procs[f]? = some (sortEventArrays keys sorter gather))
    (keysPlaced : program.procs[keys]? = some (formEventKeys keyer))
    (keyPlaced : program.procs[keyer]? = some eventKey)
    (gatherPlaced : program.procs[gather]? = some gatherEventArrays)
    (sortCorrect : Meets w program sorter ((OccurrenceKeys.sortedSpec w).withCost
      fun x _ => 30 * x.1.length + 50 + Std.msortCost 43 17 x.1.length)) :
    Meets w program f ((sortEventArraysSpec w cap maximum).withCost fun x _ => eventSortCost x.1.length) := by
  have keysCorrect := formEventKeys_meets (w := w) (cap := cap) keysPlaced keyPlaced
  have gatherCorrect := gatherEventArrays_meets (w := w) (cap := cap) gatherPlaced
  sep_enter ⟨events, buffer⟩
  have sized : buffer.Sized events.length := by assumption
  rcases sized with ⟨keysLength, indexLength, temporaryLength, nLength, qLength, dLength⟩
  have keyLength : (eventKeys cap events).length = events.length := by simp [eventKeys]
  sep_step from (events, buffer.keys)
  sep_step from (eventKeys cap events, buffer.index, buffer.temporary, maximum)
  sep_step from (events, buffer.numerators, buffer.denominators, buffer.decrements)
  sep_run
  all_goals simp only [eventSortCost, keyLength]
  all_goals omega

def eventSortProgram : Program :=
  ⟨[sortEventArrays 1 3 8, formEventKeys 2, eventKey,
    OccurrenceKeys.sortOccurrences 4 5, OccurrenceKeys.encodeKeys,
    Std.msort 6 7 5, Std.merge, Std.copy, gatherEventArrays]⟩

theorem eventSortProgram_meets (w cap maximum : ℕ) :
    Meets w eventSortProgram 0
      ((sortEventArraysSpec w cap maximum).withCost fun x _ => eventSortCost x.1.length) := by
  have mergeCorrect : Meets w eventSortProgram 6 ((Std.mergeSpec w).withCost
      fun x _ => 43 * (x.1.length + x.2.1.length + 1)) :=
    (Std.merge_meets (w := w) (p := eventSortProgram) (f := 6) (by rfl)).withCost_mono
      (fun x _ => by omega)
  have copyCorrect : Meets w eventSortProgram 7 ((Std.copySpec w).withCost
      fun x _ => 17 * (x.1.length + 1)) :=
    (Std.copy_meets (w := w) (p := eventSortProgram) (f := 7) (by rfl)).withCost_mono
      (fun x _ => by omega)
  have mergeSortCorrect := Std.msort_meets (w := w) (p := eventSortProgram) (f := 5)
    (mg := 6) (cp := 7) (Km := 43) (Kc := 17) (by rfl) mergeCorrect copyCorrect
  have indexCorrect := OccurrenceKeys.sortOccurrences_meets (w := w) (program := eventSortProgram)
    (proc := 3) (encoder := 4) (sorter := 5) (by rfl) (by rfl) mergeSortCorrect
  exact sortEventArrays_meets (program := eventSortProgram) (f := 0) (keys := 1) (keyer := 2)
    (sorter := 3) (gather := 8) (by rfl) (by rfl) (by rfl) (by rfl) indexCorrect

theorem eventSortProgram_meetsO (w cap maximum : ℕ) :
    MeetsO w eventSortProgram 0 (sortEventArraysSpec w cap maximum)
      (fun x _ => x.1.length * Nat.clog 2 x.1.length + x.1.length + 1) := by
  refine MeetsO.of_meets (eventSortProgram_meets w cap maximum) ⟨2000, fun xa => ?_⟩
  simp only [eventSortCost, Std.msortCost]
  omega

theorem eventSortProgram_deterministic : eventSortProgram.IsDeterministic := by
  simp [eventSortProgram, Program.IsDeterministic, sortEventArrays, formEventKeys, eventKey,
    OccurrenceKeys.sortOccurrences, OccurrenceKeys.encodeKeys, Std.msort, Std.merge, Std.copy,
    gatherEventArrays, forRange, forUp, Stmt.NoRand]

#print axioms eventSortProgram_meets
#print axioms eventSortProgram_deterministic

end BuyAtBulkTight.WordRam
