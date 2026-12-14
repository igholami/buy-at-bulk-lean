import BuyAtBulkTight.WordRam.EventSortProgram
import BuyAtBulkTight.WordRam.EventSweepProgram

/-! The event keys are computed, sorted, and gathered before the same program
scans their payloads and writes the selected fraction.  The single execution
uses the same owned memory throughout; every called procedure is included. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep
open BuyAtBulkTight.Execution

wram_def sortAndSweep (sorter sweep : ℕ)
    (cap, pn, pq, pd, count, total, pk, pi, pt, on, oq, od, output) {
  result := sorter(cap, pn, pq, pd, count, pk, pi, pt, on, oq, od)
  result := sweep(on, oq, od, count, total, output)
  return 0
}

def sortAndSweepSpec (w cap maximum T : ℕ) :
    Spec (ℕ × List ShiftEvent × EventSortBuffers × List ℕ) where
  pre := fun (base, events, buffer, old) args =>
    ⨆ (pn : ℕ) (pq : ℕ) (pd : ℕ) (pk : ℕ) (pi : ℕ) (pt : ℕ) (on : ℕ) (oq : ℕ) (od : ℕ) (output : ℕ),
    ⌜args = [cap, pn, pq, pd, events.length, base + eventDropSum events, pk, pi, pt, on, oq, od, output] ∧
      buffer.Sized events.length ∧ old.length = 3 ∧
      events.length + 1 < 2 ^ w ∧ 2 < 2 ^ w ∧ 1 ≤ cap ∧
      cap ^ 2 < 2 ^ w ∧ cap ^ 3 < 2 ^ w ∧ cap * T * cap < 2 ^ w ∧
      base + eventDropSum events ≤ T ∧
      (∀ event ∈ events, event.numerator ≤ cap ∧ 0 < event.denominator ∧ event.denominator ≤ cap) ∧
      (∀ key ∈ eventKeys cap events, key ≤ maximum) ∧
      (maximum + 1) * (events.length + 1) < 2 ^ w⌝ *
      Assn.list pn (events.map ShiftEvent.numerator) * Assn.list pq (events.map ShiftEvent.denominator) *
      Assn.list pd (events.map ShiftEvent.decrement) *
      Assn.list pk buffer.keys * Assn.list pi buffer.index * Assn.list pt buffer.temporary *
      Assn.list on buffer.numerators * Assn.list oq buffer.denominators * Assn.list od buffer.decrements *
      Assn.list output old
  post := fun (base, events, _, _) args value =>
    ⨆ (pn : ℕ) (pq : ℕ) (pd : ℕ) (pk : ℕ) (pi : ℕ) (pt : ℕ) (on : ℕ) (oq : ℕ) (od : ℕ) (output : ℕ)
      (temporary : List ℕ),
    ⌜args = [cap, pn, pq, pd, events.length, base + eventDropSum events, pk, pi, pt, on, oq, od, output] ∧
      value = 0 ∧ temporary.length = events.length⌝ *
      Assn.list pn (events.map ShiftEvent.numerator) * Assn.list pq (events.map ShiftEvent.denominator) *
      Assn.list pd (events.map ShiftEvent.decrement) *
      Assn.list pk (eventKeys cap events) * Assn.list pi (OccurrenceKeys.sorted (eventKeys cap events)) *
      Assn.list pt temporary *
      Assn.list on ((sortedEvents cap events).map ShiftEvent.numerator) *
      Assn.list oq ((sortedEvents cap events).map ShiftEvent.denominator) *
      Assn.list od ((sortedEvents cap events).map ShiftEvent.decrement) *
      Assn.list output [(sweepChoice base (sortedEvents cap events)).numerator,
        (sweepChoice base (sortedEvents cap events)).denominator,
        (sweepChoice base (sortedEvents cap events)).mass]

def sortedSweepCost (n : ℕ) : ℕ := eventSortCost n + 400 * n + 500

theorem sortAndSweep_meets {w cap maximum T : ℕ} {program : Program} {f sorter sweep compare : ℕ}
    (placed : program.procs[f]? = some (sortAndSweep sorter sweep))
    (sortCorrect : Meets w program sorter
      ((sortEventArraysSpec w cap maximum).withCost fun x _ => eventSortCost x.1.length))
    (sweepPlaced : program.procs[sweep]? = some (sweepEventArrays compare))
    (comparePlaced : program.procs[compare]? = some eventCostLe) :
    Meets w program f ((sortAndSweepSpec w cap maximum T).withCost fun x _ => sortedSweepCost x.2.1.length) := by
  have sweepCorrect := sweepEventArrays_meets (w := w) (P := cap) (Q := cap) (T := T)
    sweepPlaced comparePlaced
  sep_enter ⟨base, events, buffer, old⟩
  have sized : buffer.Sized events.length := by assumption
  have entries : ∀ event ∈ events, event.numerator ≤ cap ∧ 0 < event.denominator ∧ event.denominator ≤ cap :=
    by assumption
  have cube : cap ^ 3 < 2 ^ w := by assumption
  have keyProducts : ∀ event ∈ events, 0 < event.denominator ∧ event.numerator * cap ^ 2 < 2 ^ w := by
    intro event member
    have bound := entries event member
    exact ⟨bound.2.1, (Nat.mul_le_mul_right (cap ^ 2) bound.1).trans_lt (by simpa [pow_succ, Nat.mul_comm] using cube)⟩
  have sortedLength := (sortedEvents_perm cap events).length_eq
  have sortedDrops : eventDropSum (sortedEvents cap events) = eventDropSum events :=
    ((sortedEvents_perm cap events).map ShiftEvent.decrement).sum_eq
  have sortedEntries : ∀ event ∈ sortedEvents cap events,
      event.numerator ≤ cap ∧ 0 < event.denominator ∧ event.denominator ≤ cap :=
    fun event member => entries event ((sortedEvents_perm cap events).mem_iff.mp member)
  sep_step from (events, buffer)
  sep_step from (base, sortedEvents cap events, old)
  sep_run
  all_goals simp only [sortedSweepCost, sortedLength, sortedDrops]
  all_goals omega

def sortedSweepProgram : Program :=
  ⟨[sortAndSweep 1 10, sortEventArrays 2 4 9, formEventKeys 3, eventKey,
    OccurrenceKeys.sortOccurrences 5 6, OccurrenceKeys.encodeKeys,
    Std.msort 7 8 6, Std.merge, Std.copy, gatherEventArrays,
    sweepEventArrays 11, eventCostLe]⟩

theorem sortedSweepProgram_meets (w cap maximum T : ℕ) :
    Meets w sortedSweepProgram 0
      ((sortAndSweepSpec w cap maximum T).withCost fun x _ => sortedSweepCost x.2.1.length) := by
  have mergeCorrect : Meets w sortedSweepProgram 7 ((Std.mergeSpec w).withCost
      fun x _ => 43 * (x.1.length + x.2.1.length + 1)) :=
    (Std.merge_meets (w := w) (p := sortedSweepProgram) (f := 7) (by rfl)).withCost_mono (fun x _ => by omega)
  have copyCorrect : Meets w sortedSweepProgram 8 ((Std.copySpec w).withCost
      fun x _ => 17 * (x.1.length + 1)) :=
    (Std.copy_meets (w := w) (p := sortedSweepProgram) (f := 8) (by rfl)).withCost_mono (fun x _ => by omega)
  have mergeSortCorrect := Std.msort_meets (w := w) (p := sortedSweepProgram) (f := 6)
    (mg := 7) (cp := 8) (Km := 43) (Kc := 17) (by rfl) mergeCorrect copyCorrect
  have indexCorrect := OccurrenceKeys.sortOccurrences_meets (w := w) (program := sortedSweepProgram)
    (proc := 4) (encoder := 5) (sorter := 6) (by rfl) (by rfl) mergeSortCorrect
  have sortCorrect := sortEventArrays_meets (w := w) (cap := cap) (maximum := maximum)
    (program := sortedSweepProgram) (f := 1) (keys := 2) (keyer := 3) (sorter := 4) (gather := 9)
    (by rfl) (by rfl) (by rfl) (by rfl) indexCorrect
  exact sortAndSweep_meets (program := sortedSweepProgram) (f := 0) (sorter := 1) (sweep := 10)
    (compare := 11) (by rfl) sortCorrect (by rfl) (by rfl)

theorem sortedSweepProgram_meetsO (w cap maximum T : ℕ) :
    MeetsO w sortedSweepProgram 0 (sortAndSweepSpec w cap maximum T)
      (fun x _ => x.2.1.length * Nat.clog 2 x.2.1.length + x.2.1.length + 1) := by
  refine MeetsO.of_meets (sortedSweepProgram_meets w cap maximum T) ⟨2000, fun xa => ?_⟩
  simp only [sortedSweepCost, eventSortCost, Std.msortCost]
  omega

theorem sortedSweepProgram_deterministic : sortedSweepProgram.IsDeterministic := by
  simp [sortedSweepProgram, Program.IsDeterministic, sortAndSweep, sortEventArrays, formEventKeys, eventKey,
    OccurrenceKeys.sortOccurrences, OccurrenceKeys.encodeKeys, Std.msort, Std.merge, Std.copy,
    gatherEventArrays, sweepEventArrays, eventCostLe, forRange, forUp, Stmt.NoRand]

#print axioms sortedSweepProgram_meets
#print axioms sortedSweepProgram_deterministic

end BuyAtBulkTight.WordRam
