import BuyAtBulkTight.WordRam.EventRecordArrayProgram
import BuyAtBulkTight.WordRam.SortedSweepProgram

/-! Generate, sort, and sweep the actual periodic event records in one memory.
The initial mass is returned by the record producer, rather than supplied to
the entry point.  The only mathematical inputs are encoded demands and integer
path numerators. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep
open BuyAtBulkTight.Execution

wram_def generateAndSweep (producer selector : ℕ)
    (codes, numerators, count, cap, pn, pq, pd, pk, pi, pt, on, oq, od, output) {
  total := producer(codes, numerators, count, pn, pq, pd)
  result := selector(cap, pn, pq, pd, 5 * count, total, pk, pi, pt, on, oq, od, output)
  return 0
}

def generateAndSweepSpec (w b h cap maximum T : ℕ) :
    Spec ((Fin h → Dyadic) × (Fin h → ℕ) × List ℕ × List ℕ × List ℕ × EventSortBuffers × List ℕ) where
  pre := fun (d, n, oldn, oldq, oldd, buffer, old) args =>
    ⨆ (codes : ℕ) (numerators : ℕ) (pn : ℕ) (pq : ℕ) (pd : ℕ) (pk : ℕ) (pi : ℕ) (pt : ℕ)
      (on : ℕ) (oq : ℕ) (od : ℕ) (output : ℕ),
    ⌜args = [codes, numerators, h, cap, pn, pq, pd, pk, pi, pt, on, oq, od, output] ∧
      oldn.length = 5 * h ∧ oldq.length = 5 * h ∧ oldd.length = 5 * h ∧
      buffer.Sized (5 * h) ∧ old.length = 3 ∧
      (∀ i, (d i).mantissa.size ≤ 18 ∧ 0 < (d i).value ∧ n i < 2 ^ b) ∧
      2 ^ (100 + 2 * b) < 2 ^ w ∧ 5 * h + 1 < 2 ^ w ∧ 2 < 2 ^ w ∧
      1 ≤ cap ∧ cap ^ 2 < 2 ^ w ∧ cap ^ 3 < 2 ^ w ∧ cap * T * cap < 2 ^ w ∧ T < 2 ^ w ∧
      periodicBaseMass d n + eventDropSum (periodicEvents d n) ≤ T ∧
      (∀ event ∈ periodicEvents d n,
        event.numerator ≤ cap ∧ 0 < event.denominator ∧ event.denominator ≤ cap) ∧
      (∀ key ∈ eventKeys cap (periodicEvents d n), key ≤ maximum) ∧
      (maximum + 1) * (5 * h + 1) < 2 ^ w⌝ *
      Assn.list codes (List.ofFn fun i => (d i).encode18) * Assn.list numerators (List.ofFn n) *
      Assn.list pn oldn * Assn.list pq oldq * Assn.list pd oldd *
      Assn.list pk buffer.keys * Assn.list pi buffer.index * Assn.list pt buffer.temporary *
      Assn.list on buffer.numerators * Assn.list oq buffer.denominators * Assn.list od buffer.decrements *
      Assn.list output old
  post := fun (d, n, _, _, _, _, _) args value =>
    ⨆ (codes : ℕ) (numerators : ℕ) (pn : ℕ) (pq : ℕ) (pd : ℕ) (pk : ℕ) (pi : ℕ) (pt : ℕ)
      (on : ℕ) (oq : ℕ) (od : ℕ) (output : ℕ) (temporary : List ℕ),
    ⌜args = [codes, numerators, h, cap, pn, pq, pd, pk, pi, pt, on, oq, od, output] ∧
      value = 0 ∧ temporary.length = 5 * h⌝ *
      Assn.list codes (List.ofFn fun i => (d i).encode18) * Assn.list numerators (List.ofFn n) *
      Assn.list pn ((periodicEvents d n).map ShiftEvent.numerator) *
      Assn.list pq ((periodicEvents d n).map ShiftEvent.denominator) *
      Assn.list pd ((periodicEvents d n).map ShiftEvent.decrement) *
      Assn.list pk (eventKeys cap (periodicEvents d n)) *
      Assn.list pi (OccurrenceKeys.sorted (eventKeys cap (periodicEvents d n))) *
      Assn.list pt temporary *
      Assn.list on ((sortedEvents cap (periodicEvents d n)).map ShiftEvent.numerator) *
      Assn.list oq ((sortedEvents cap (periodicEvents d n)).map ShiftEvent.denominator) *
      Assn.list od ((sortedEvents cap (periodicEvents d n)).map ShiftEvent.decrement) *
      Assn.list output
        [(sweepChoice (periodicBaseMass d n) (sortedEvents cap (periodicEvents d n))).numerator,
          (sweepChoice (periodicBaseMass d n) (sortedEvents cap (periodicEvents d n))).denominator,
          (sweepChoice (periodicBaseMass d n) (sortedEvents cap (periodicEvents d n))).mass]

def eventSelectionCost (b h : ℕ) : ℕ :=
  eventRecordArrayCost b h + sortedSweepCost (5 * h) + 500

theorem generateAndSweep_meets {w b h cap maximum T : ℕ} {program : Program}
    {f producer selector : ℕ}
    (placed : program.procs[f]? = some (generateAndSweep producer selector))
    (producerCorrect : Meets w program producer
      ((writeEventRecordArraysSpec w b h T).withCost fun _ _ => eventRecordArrayCost b h))
    (selectorCorrect : Meets w program selector
      ((sortAndSweepSpec w cap maximum T).withCost fun x _ => sortedSweepCost x.2.1.length)) :
    Meets w program f
      ((generateAndSweepSpec w b h cap maximum T).withCost fun _ _ => eventSelectionCost b h) := by
  sep_enter ⟨d, n, oldn, oldq, oldd, buffer, old⟩
  have recordLength := periodicEvents_length d n
  have width : 2 ^ (100 + 2 * b) < 2 ^ w := by assumption
  have fiveWord : 5 < 2 ^ w :=
    (by decide : 5 < (2 : ℕ) ^ 3).trans_le
      ((Nat.pow_le_pow_right (by decide) (show 3 ≤ 100 + 2 * b by omega)).trans width.le)
  sep_step from (d, n, oldn, oldq, oldd)
  sep_step from (periodicBaseMass d n, periodicEvents d n, buffer, old)
  sep_run
  all_goals try simp only [eventSelectionCost, recordLength]
  all_goals first | assumption | omega

theorem generateAndSweep_noRand (producer selector : ℕ) :
    (generateAndSweep producer selector).NoRand := by
  simp [generateAndSweep, Stmt.NoRand]

def eventSelectionProgram : Program :=
  ⟨[generateAndSweep 1 13, writeEventRecordArrays 2 12, writeRequestEvents 3 11,
    writePositiveEvents 4, writeEventTable 5, writePositiveEvent 6,
    makeEventDenominator 7 8 9, exponentResidue, shortRank 10, expandEventMass,
    Std.bitLength, writeZeroEvents, Std.sum,
    sortAndSweep 14 23, sortEventArrays 15 17 22, formEventKeys 16, eventKey,
    OccurrenceKeys.sortOccurrences 18 19, OccurrenceKeys.encodeKeys,
    Std.msort 20 21 19, Std.merge, Std.copy, gatherEventArrays,
    sweepEventArrays 24, eventCostLe]⟩

theorem eventSelectionProgram_meets (w b h cap maximum T : ℕ) :
    Meets w eventSelectionProgram 0
      ((generateAndSweepSpec w b h cap maximum T).withCost fun _ _ => eventSelectionCost b h) := by
  have generatorCorrect := makeEventDenominator_meets (w := w) (b := b) (p := eventSelectionProgram)
    (f := 6) (res := 7) (rk := 8) (expand := 9) (bl := 10)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  have stepCorrect := writePositiveEvent_meets (w := w) (b := b) (p := eventSelectionProgram)
    (f := 5) (generator := 6) (by rfl) generatorCorrect
  have positiveCorrect := writePositiveEvents_meets (w := w) (b := b) (p := eventSelectionProgram)
    (f := 3) (tableWriter := 4) (writer := 5) (by rfl) (by rfl) stepCorrect
  have writerCorrect := writeRequestEvents_meets (w := w) (b := b) (p := eventSelectionProgram)
    (f := 2) (positive := 3) (emptyWriter := 11) (by rfl) positiveCorrect (by rfl)
  have producerCorrect := writeEventRecordArrays_meets (w := w) (b := b) (h := h) (T := T)
    (p := eventSelectionProgram) (f := 1) (writer := 2) (summer := 12)
    (by rfl) writerCorrect (by rfl)
  have mergeCorrect : Meets w eventSelectionProgram 20 ((Std.mergeSpec w).withCost
      fun x _ => 43 * (x.1.length + x.2.1.length + 1)) :=
    (Std.merge_meets (w := w) (p := eventSelectionProgram) (f := 20) (by rfl)).withCost_mono
      (fun x _ => by omega)
  have copyCorrect : Meets w eventSelectionProgram 21 ((Std.copySpec w).withCost
      fun x _ => 17 * (x.1.length + 1)) :=
    (Std.copy_meets (w := w) (p := eventSelectionProgram) (f := 21) (by rfl)).withCost_mono
      (fun x _ => by omega)
  have mergeSortCorrect := Std.msort_meets (w := w) (p := eventSelectionProgram) (f := 19)
    (mg := 20) (cp := 21) (Km := 43) (Kc := 17) (by rfl) mergeCorrect copyCorrect
  have indexCorrect := OccurrenceKeys.sortOccurrences_meets (w := w) (program := eventSelectionProgram)
    (proc := 17) (encoder := 18) (sorter := 19) (by rfl) (by rfl) mergeSortCorrect
  have sortCorrect := sortEventArrays_meets (w := w) (cap := cap) (maximum := maximum)
    (program := eventSelectionProgram) (f := 14) (keys := 15) (keyer := 16) (sorter := 17) (gather := 22)
    (by rfl) (by rfl) (by rfl) (by rfl) indexCorrect
  have selectorCorrect := sortAndSweep_meets (w := w) (cap := cap) (maximum := maximum) (T := T)
    (program := eventSelectionProgram) (f := 13) (sorter := 14) (sweep := 23) (compare := 24)
    (by rfl) sortCorrect (by rfl) (by rfl)
  exact generateAndSweep_meets (program := eventSelectionProgram) (f := 0)
    (producer := 1) (selector := 13) (by rfl) producerCorrect selectorCorrect

theorem eventSelectionProgram_meetsO (w b h cap maximum T : ℕ) :
    MeetsO w eventSelectionProgram 0 (generateAndSweepSpec w b h cap maximum T)
      (fun _ _ => h * (b + 1) + (5 * h) * Nat.clog 2 (5 * h) + 1) := by
  refine MeetsO.of_meets (eventSelectionProgram_meets w b h cap maximum T) ?_
  unfold eventSelectionCost eventRecordArrayCost sortedSweepCost eventSortCost Std.msortCost
  wram_dominated

theorem eventSelectionProgram_deterministic : eventSelectionProgram.IsDeterministic := by
  simp [eventSelectionProgram, Program.IsDeterministic, generateAndSweep, writeEventRecordArrays,
    writeRequestEvents, writePositiveEvents, writeEventTable, writePositiveEvent, makeEventDenominator,
    exponentResidue, shortRank, expandEventMass, Std.bitLength, writeZeroEvents, Std.sum,
    sortAndSweep, sortEventArrays, formEventKeys, eventKey, OccurrenceKeys.sortOccurrences,
    OccurrenceKeys.encodeKeys, Std.msort, Std.merge, Std.copy, gatherEventArrays,
    sweepEventArrays, eventCostLe, Stmt.NoRand, forRange, forUp]

#print axioms eventSelectionProgram_meets
#print axioms eventSelectionProgram_deterministic

end BuyAtBulkTight.WordRam
