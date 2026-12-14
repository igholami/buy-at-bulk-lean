import BuyAtBulkTight.WordRam.EventKeySorting
import BuyAtBulkTight.External.WordRAM.Std.Array

/-! Gather the three event payload arrays in the order of the actual sorted
packed keys.  Each key contains its original position modulo `N+1`; the
verified permutation lemma ensures that every gathered address is valid. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep
open BuyAtBulkTight.Execution

wram_def gatherEventArrays (pk, pn, pq, pd, count, on, oq, od) {
  stride := count + 1
  for i in 0 .. count {
    position := mem[pk + i] % stride
    mem[on + i] := mem[pn + position]
    mem[oq + i] := mem[pq + position]
    mem[od + i] := mem[pd + position]
    position := 0
  }
  return 0
}

def gatherEventArraysSpec (w cap : ℕ) : Spec (List ShiftEvent × List ℕ × List ℕ × List ℕ) where
  pre := fun (events, oldn, oldq, oldd) args =>
    ⨆ (pk : ℕ) (pn : ℕ) (pq : ℕ) (pd : ℕ) (on : ℕ) (oq : ℕ) (od : ℕ),
    ⌜args = [pk, pn, pq, pd, events.length, on, oq, od] ∧
      oldn.length = events.length ∧ oldq.length = events.length ∧ oldd.length = events.length ∧
      events.length + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pk (OccurrenceKeys.sorted (eventKeys cap events)) *
      Assn.list pn (events.map ShiftEvent.numerator) * Assn.list pq (events.map ShiftEvent.denominator) *
      Assn.list pd (events.map ShiftEvent.decrement) *
      Assn.list on oldn * Assn.list oq oldq * Assn.list od oldd
  post := fun (events, _, _, _) args value =>
    ⨆ (pk : ℕ) (pn : ℕ) (pq : ℕ) (pd : ℕ) (on : ℕ) (oq : ℕ) (od : ℕ),
    ⌜args = [pk, pn, pq, pd, events.length, on, oq, od] ∧ value = 0⌝ *
      Assn.list pk (OccurrenceKeys.sorted (eventKeys cap events)) *
      Assn.list pn (events.map ShiftEvent.numerator) * Assn.list pq (events.map ShiftEvent.denominator) *
      Assn.list pd (events.map ShiftEvent.decrement) *
      Assn.list on ((sortedEvents cap events).map ShiftEvent.numerator) *
      Assn.list oq ((sortedEvents cap events).map ShiftEvent.denominator) *
      Assn.list od ((sortedEvents cap events).map ShiftEvent.decrement)

theorem gatherEventArrays_meets {w cap : ℕ} {program : Program} {f : ℕ}
    (placed : program.procs[f]? = some gatherEventArrays) :
    Meets w program f ((gatherEventArraysSpec w cap).withCost fun x _ => 150 * x.1.length + 100) := by
  sep_enter ⟨events, oldn, oldq, oldd⟩
  have nLength : oldn.length = events.length := by assumption
  have qLength : oldq.length = events.length := by assumption
  have dLength : oldd.length = events.length := by assumption
  have sortedLength := (sortedEvents_perm cap events).length_eq
  have keyLength : (OccurrenceKeys.sorted (eventKeys cap events)).length = events.length := by
    simp [eventKeys]
  sep_step
  sep_for fun i => ⟨[pk, pn, pq, pd, events.length, on, oq, od, events.length + 1, i, 0],
    i ≤ events.length, 80 * (events.length - i) + 20,
    [Assn.list pk (OccurrenceKeys.sorted (eventKeys cap events)),
      Assn.list pn (events.map ShiftEvent.numerator), Assn.list pq (events.map ShiftEvent.denominator),
      Assn.list pd (events.map ShiftEvent.decrement),
      Assn.list on (((sortedEvents cap events).map ShiftEvent.numerator).take i ++ oldn.drop i),
      Assn.list oq (((sortedEvents cap events).map ShiftEvent.denominator).take i ++ oldq.drop i),
      Assn.list od (((sortedEvents cap events).map ShiftEvent.decrement).take i ++ oldd.drop i)]⟩
  · have keyIndex : (OccurrenceKeys.sorted (eventKeys cap events))[i]'(by omega) %
        (events.length + 1) < events.length :=
      sortedEventKey_index cap events _ (List.getElem_mem (by omega))
    have nBuffer : (((sortedEvents cap events).map ShiftEvent.numerator).take i ++ oldn.drop i).length =
        events.length := by simp only [List.length_append, List.length_take, List.length_map,
          sortedLength, List.length_drop, nLength]; omega
    have qBuffer : (((sortedEvents cap events).map ShiftEvent.denominator).take i ++ oldq.drop i).length =
        events.length := by simp only [List.length_append, List.length_take, List.length_map,
          sortedLength, List.length_drop, qLength]; omega
    have dBuffer : (((sortedEvents cap events).map ShiftEvent.decrement).take i ++ oldd.drop i).length =
        events.length := by simp only [List.length_append, List.length_take, List.length_map,
          sortedLength, List.length_drop, dLength]; omega
    sep_run
    all_goals
      apply Std.set_take_append_drop (by simpa [sortedLength] using hhi)
        (by simp [sortedLength, nLength, qLength, dLength])
      simp_all only [sortedEvents, List.getElem_map, eventAtKey, List.getD_eq_getElem _ _ keyIndex]
  · sep_run
    all_goals rw [List.take_of_length_le (by simp [sortedLength]),
      List.drop_of_length_le (by omega), List.append_nil]

theorem gatherEventArrays_meetsO {w cap : ℕ} {program : Program} {f : ℕ}
    (placed : program.procs[f]? = some gatherEventArrays) :
    MeetsO w program f (gatherEventArraysSpec w cap) (fun x _ => x.1.length + 1) :=
  MeetsO.of_meets (gatherEventArrays_meets placed) (by wram_dominated)

theorem gatherEventArrays_noRand : gatherEventArrays.NoRand := by decide

#print axioms gatherEventArrays_meets

end BuyAtBulkTight.WordRam
