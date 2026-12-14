import BuyAtBulkTight.WordRam.EventRecordStepProgram
import BuyAtBulkTight.External.WordRAM.Std.Array

/-! A bounded five-record producer.  Its loop invokes the verified scalar
record writer and updates the offset.  The zero branch writes harmless
shift-one records, retaining a zero initial contribution exactly. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def writePositiveEvents (tableWriter : ℕ) (n, code, pn, pq, pd) {
  result := tableWriter(n, code, pn, pq, pd)
  return result
}

wram_def writeZeroEvents (pn, pq, pd) {
  mem[pn] := 1
  mem[pn + 1] := 1
  mem[pn + 2] := 1
  mem[pn + 3] := 1
  mem[pn + 4] := 1
  mem[pq] := 1
  mem[pq + 1] := 1
  mem[pq + 2] := 1
  mem[pq + 3] := 1
  mem[pq + 4] := 1
  mem[pd] := 0
  mem[pd + 1] := 0
  mem[pd + 2] := 0
  mem[pd + 3] := 0
  mem[pd + 4] := 0
  return 0
}

wram_def writeRequestEvents (positive emptyWriter : ℕ) (n, code, pn, pq, pd) {
  if n {
    result := positive(n, code, pn, pq, pd)
    return result
  } else {
    result := emptyWriter(pn, pq, pd)
    return result
  }
}


def writeRequestEventsSpec (w b : ℕ) : Spec (Dyadic × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (d, n, oldn, oldq, oldd) args => ⨆ (pn : ℕ) (pq : ℕ) (pd : ℕ),
    ⌜args = [n, d.encode18, pn, pq, pd] ∧ d.mantissa.size ≤ 18 ∧ 0 < d.value ∧
      n < 2 ^ b ∧ 2 ^ (100 + 2 * b) < 2 ^ w ∧
      oldn.length = 5 ∧ oldq.length = 5 ∧ oldd.length = 5⌝ *
      Assn.list pn oldn * Assn.list pq oldq * Assn.list pd oldd
  post := fun (d, n, _, _, _) args value => ⨆ (pn : ℕ) (pq : ℕ) (pd : ℕ),
    ⌜args = [n, d.encode18, pn, pq, pd] ∧ value = requestBaseMass d n⌝ *
      Assn.list pn ((requestEvents d n).map ShiftEvent.numerator) *
      Assn.list pq ((requestEvents d n).map ShiftEvent.denominator) *
      Assn.list pd ((requestEvents d n).map ShiftEvent.decrement)


private theorem list_eq_five (xs : List ℕ) (length : xs.length = 5) :
    xs = [xs[0]'(by omega), xs[1]'(by omega), xs[2]'(by omega), xs[3]'(by omega), xs[4]'(by omega)] := by
  apply List.ext_getElem
  · simpa using length
  · intro i left right
    have range : i < 5 := by omega
    interval_cases i <;> rfl


def writeZeroEventsSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (oldn, oldq, oldd) args => ⨆ (pn : ℕ) (pq : ℕ) (pd : ℕ),
    ⌜args = [pn, pq, pd] ∧ oldn.length = 5 ∧ oldq.length = 5 ∧ oldd.length = 5 ∧ 5 < 2 ^ w⌝ *
      Assn.list pn oldn * Assn.list pq oldq * Assn.list pd oldd
  post := fun _ args value => ⨆ (pn : ℕ) (pq : ℕ) (pd : ℕ),
    ⌜args = [pn, pq, pd] ∧ value = 0⌝ * Assn.list pn [1,1,1,1,1] *
      Assn.list pq [1,1,1,1,1] * Assn.list pd [0,0,0,0,0]

theorem writeZeroEvents_meets {w : ℕ} {p : Program} {f : ℕ}
    (placed : p.procs[f]? = some writeZeroEvents) :
    Meets w p f ((writeZeroEventsSpec w).withCost fun _ _ => 200) := by
  sep_enter ⟨oldn, oldq, oldd⟩
  have nLength : oldn.length = 5 := by assumption
  have qLength : oldq.length = 5 := by assumption
  have dLength : oldd.length = 5 := by assumption
  sep_run
  all_goals first
    | (rw [list_eq_five oldn nLength]; rfl)
    | (rw [list_eq_five oldq qLength]; rfl)
    | (rw [list_eq_five oldd dLength]; rfl)


def writePositiveEventsSpec (w b : ℕ) : Spec (Dyadic × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (d, n, oldn, oldq, oldd) args =>
    ⌜0 < n⌝ * (writeRequestEventsSpec w b).pre (d, n, oldn, oldq, oldd) args
  post := (writeRequestEventsSpec w b).post


theorem writePositiveEvents_meets {w b : ℕ} {p : Program} {f tableWriter writer : ℕ}
    (placed : p.procs[f]? = some (writePositiveEvents tableWriter))
    (tablePlaced : p.procs[tableWriter]? = some (writeEventTable writer))
    (writerCorrect : Meets w p writer
      ((writePositiveEventSpec w b).withCost fun _ _ => 12 * b + 1080)) :
    Meets w p f ((writePositiveEventsSpec w b).withCost fun _ _ => 60 * b + 6000) := by
  sep_enter ⟨d, n, oldn, oldq, oldd⟩
  have npos : 0 < n := h
  have bits : d.mantissa.size ≤ 18 := h_1
  have positive : 0 < d.value := h_2
  have numerator : n < 2 ^ b := h_3
  have width : 2 ^ (100 + 2 * b) < 2 ^ w := h_4
  have bounds := requestEventWorking_bound n b w numerator width
  have largeWord : 8192 < 2 ^ w := bounds.1
  have numeratorBound : 2 ^ 42 * n < 2 ^ w := by
    rw [Nat.mul_comm]
    exact (Nat.le_mul_of_pos_right _ (by decide : 0 < 431)).trans_lt bounds.2
  clear bounds
  have scaleWord : 2 ^ 42 < 2 ^ w :=
    (Nat.le_mul_of_pos_right _ npos).trans_lt numeratorBound
  have tableStepCorrect := writePositiveEvent_table_meets writerCorrect d n bits positive npos numerator width
  have tableCorrect := writeEventTable_meets (b := b) tablePlaced tableStepCorrect
  have finish := eventTableMinimum_actual d n 5
  rw [positiveEventBase_finish d bits positive n npos] at finish
  have nRows := requestEvents_numerators_pos d n npos
  have qRows := requestEvents_denominators_pos d n npos
  have dRows := requestEvents_decrements_pos d n npos
  dsimp only [Spec.withCost, writePositiveEventsSpec, writeRequestEventsSpec]
  rw [nRows, qRows, dRows, ← finish]
  sep_step from (oldn, oldq, oldd)
  sep_run


theorem writeRequestEvents_meets {w b : ℕ} {p : Program} {f positive emptyWriter : ℕ}
    (placed : p.procs[f]? = some (writeRequestEvents positive emptyWriter))
    (positiveCorrect : Meets w p positive ((writePositiveEventsSpec w b).withCost fun _ _ => 60 * b + 6000))
    (zeroPlaced : p.procs[emptyWriter]? = some writeZeroEvents) :
    Meets w p f ((writeRequestEventsSpec w b).withCost fun _ _ => 60 * b + 6500) := by
  have zeroCorrect := writeZeroEvents_meets (w := w) zeroPlaced
  sep_enter ⟨d, n, oldn, oldq, oldd⟩
  have numerator : n < 2 ^ b := by assumption
  have width : 2 ^ (100 + 2 * b) < 2 ^ w := by assumption
  have bounds := requestEventWorking_bound n b w numerator width
  sep_run
  all_goals simp_all only [requestBaseMass, requestEvents, requestEvent, List.ofFn_succ,
    List.ofFn_zero, List.map_cons, List.map_nil, ite_true]


def requestEventProgram : Program :=
  ⟨[writeRequestEvents 1 9, writePositiveEvents 2, writeEventTable 3, writePositiveEvent 4,
    makeEventDenominator 5 6 7, exponentResidue, shortRank 8, expandEventMass,
    Std.bitLength, writeZeroEvents]⟩

theorem requestEventProgram_meets (w b : ℕ) :
    Meets w requestEventProgram 0 ((writeRequestEventsSpec w b).withCost fun _ _ => 60 * b + 6500) := by
  have generatorCorrect := makeEventDenominator_meets (w := w) (b := b) (p := requestEventProgram)
    (f := 4) (res := 5) (rk := 6) (expand := 7) (bl := 8)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  have stepCorrect := writePositiveEvent_meets (w := w) (b := b) (p := requestEventProgram)
    (f := 3) (generator := 4) (by rfl) generatorCorrect
  have positiveCorrect := writePositiveEvents_meets (w := w) (b := b) (p := requestEventProgram)
    (f := 1) (tableWriter := 2) (writer := 3) (by rfl) (by rfl) stepCorrect
  exact writeRequestEvents_meets (p := requestEventProgram) (f := 0) (positive := 1) (emptyWriter := 9)
    (by rfl) positiveCorrect (by rfl)

theorem requestEventProgram_meetsO (w b : ℕ) :
    MeetsO w requestEventProgram 0 (writeRequestEventsSpec w b) (fun _ _ => b + 1) :=
  MeetsO.of_meets (requestEventProgram_meets w b) (by wram_dominated)

theorem requestEventProgram_deterministic : requestEventProgram.IsDeterministic := by
  simp [requestEventProgram, Program.IsDeterministic, writeRequestEvents, writePositiveEvents,
    writeEventTable, writePositiveEvent, makeEventDenominator, exponentResidue, shortRank, expandEventMass,
    Std.bitLength, writeZeroEvents, Stmt.NoRand, forRange, forUp]

#print axioms writeRequestEvents_meets
#print axioms requestEventProgram_meets
#print axioms requestEventProgram_deterministic

end BuyAtBulkTight.WordRam
