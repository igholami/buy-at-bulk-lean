import BuyAtBulkTight.WordRam.EventKeySorting
import BuyAtBulkTight.WordRam.EventArithmeticProgram

/-! A linear pass computes the exact sortable integer key of every event from
its numerator and denominator arrays.  All keys are written to owned memory;
the following sort therefore receives the computed keys themselves. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def formEventKeys (keyer : ℕ) (cap, pn, pq, count, destination) {
  for i in 0 .. count {
    value := keyer(cap, mem[pn + i], mem[pq + i])
    mem[destination + i] := value
    value := 0
  }
  return 0
}

def formEventKeysSpec (w cap : ℕ) : Spec (List ShiftEvent × List ℕ) where
  pre := fun (events, old) args => ⨆ (pn : ℕ) (pq : ℕ) (destination : ℕ),
    ⌜args = [cap, pn, pq, events.length, destination] ∧ old.length = events.length ∧
      events.length < 2 ^ w ∧ 2 < 2 ^ w ∧ cap ^ 2 < 2 ^ w ∧
      (∀ event ∈ events, 0 < event.denominator ∧ event.numerator * cap ^ 2 < 2 ^ w)⌝ *
      Assn.list pn (events.map ShiftEvent.numerator) * Assn.list pq (events.map ShiftEvent.denominator) *
      Assn.list destination old
  post := fun (events, _) args value => ⨆ (pn : ℕ) (pq : ℕ) (destination : ℕ),
    ⌜args = [cap, pn, pq, events.length, destination] ∧ value = 0⌝ *
      Assn.list pn (events.map ShiftEvent.numerator) * Assn.list pq (events.map ShiftEvent.denominator) *
      Assn.list destination (eventKeys cap events)

theorem formEventKeys_meets {w cap : ℕ} {program : Program} {f keyer : ℕ}
    (placed : program.procs[f]? = some (formEventKeys keyer))
    (keyPlaced : program.procs[keyer]? = some eventKey) :
    Meets w program f ((formEventKeysSpec w cap).withCost fun x _ => 200 * x.1.length + 100) := by
  have keyCorrect := eventKey_meets (w := w) keyPlaced
  sep_enter ⟨events, old⟩
  have oldLength : old.length = events.length := by assumption
  have entries : ∀ event ∈ events, 0 < event.denominator ∧ event.numerator * cap ^ 2 < 2 ^ w :=
    by assumption
  sep_for fun i => ⟨[cap, pn, pq, events.length, destination, i, 0], i ≤ events.length,
    150 * (events.length - i) + 20,
    [Assn.list pn (events.map ShiftEvent.numerator), Assn.list pq (events.map ShiftEvent.denominator),
      Assn.list destination ((eventKeys cap events).take i ++ old.drop i)]⟩
  · have entry := entries events[i] (List.getElem_mem hhi)
    have bufferLength : ((eventKeys cap events).take i ++ old.drop i).length = events.length := by
      simp only [eventKeys, List.length_append, List.length_take, List.length_map, List.length_drop, oldLength]
      omega
    sep_step from (cap, events[i].numerator, events[i].denominator)
    sep_run
    exact Std.set_take_append_drop (by simpa [eventKeys] using hhi)
      (by simp [eventKeys, oldLength]) (by simpa [eventKeys] using hvalue.symm)
  · sep_run
    rw [List.take_of_length_le (by simp [eventKeys]), List.drop_of_length_le (by omega), List.append_nil]

theorem formEventKeys_meetsO {w cap : ℕ} {program : Program} {f keyer : ℕ}
    (placed : program.procs[f]? = some (formEventKeys keyer))
    (keyPlaced : program.procs[keyer]? = some eventKey) :
    MeetsO w program f (formEventKeysSpec w cap) (fun x _ => x.1.length + 1) :=
  MeetsO.of_meets (formEventKeys_meets placed keyPlaced) (by wram_dominated)

theorem formEventKeys_noRand (keyer : ℕ) : (formEventKeys keyer).NoRand := by
  simp [formEventKeys, Stmt.NoRand, forRange, forUp]

#print axioms formEventKeys_meets

end BuyAtBulkTight.WordRam
