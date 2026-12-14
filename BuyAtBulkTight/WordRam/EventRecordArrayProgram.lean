import BuyAtBulkTight.WordRam.RequestEventProgram
import BuyAtBulkTight.WordRam.EventRecordPrefix

/-! Construct every request's five actual event records in memory, accumulate
the base masses returned by the verified writer, and sum the written drops.
The returned initial mass is computed by these instructions. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

private theorem split_event_list (a : ℕ) (xs : List ℕ) (n : ℕ) (within : n ≤ xs.length) :
    Assn.list a xs = Assn.list a (xs.take n) * Assn.list (a + n) (xs.drop n) := by
  conv_lhs => rw [← List.take_append_drop n xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left within]

private theorem append_event_prefix {h : ℕ} (a : ℕ) (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (i : ℕ) (index : i < h) (field : ShiftEvent → ℕ) :
    Assn.list a ((eventRecordPrefix d n i).map field) *
      Assn.list (a + 5 * i) ((requestEvents (d ⟨i, index⟩) (n ⟨i, index⟩)).map field) =
    Assn.list a ((eventRecordPrefix d n (i + 1)).map field) := by
  rw [eventRecordPrefix_succ d n i index, List.map_append, Assn.list_append,
    List.length_map, eventRecordPrefix_length d n i index.le]

private theorem split_event_prefix {h : ℕ} (a : ℕ) (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (i : ℕ) (index : i ≤ h) (field : ShiftEvent → ℕ) (old : List ℕ) :
    Assn.list a ((eventRecordPrefix d n i).map field ++ old.drop (5 * i)) =
      Assn.list a ((eventRecordPrefix d n i).map field) * Assn.list (a + 5 * i) (old.drop (5 * i)) := by
  rw [Assn.list_append, List.length_map, eventRecordPrefix_length d n i index]

wram_def writeEventRecordArrays (writer summer : ℕ) (codes, numerators, count, pn, pq, pd) {
  total := 0
  for i in 0 .. count {
    base := writer(mem[numerators + i], mem[codes + i], pn + 5 * i, pq + 5 * i, pd + 5 * i)
    total := total + base
    base := 0
  }
  drops := summer(pd, 5 * count)
  return total + drops
}

def writeEventRecordArraysSpec (w b h T : ℕ) :
    Spec ((Fin h → Dyadic) × (Fin h → ℕ) × List ℕ × List ℕ × List ℕ) where
  pre := fun (d, n, oldn, oldq, oldd) args => ⨆ (codes : ℕ) (numerators : ℕ) (pn : ℕ) (pq : ℕ) (pd : ℕ),
    ⌜args = [codes, numerators, h, pn, pq, pd] ∧
      oldn.length = 5 * h ∧ oldq.length = 5 * h ∧ oldd.length = 5 * h ∧
      (∀ i, (d i).mantissa.size ≤ 18 ∧ 0 < (d i).value ∧ n i < 2 ^ b) ∧
      2 ^ (100 + 2 * b) < 2 ^ w ∧ 5 * h < 2 ^ w ∧ T < 2 ^ w ∧
      periodicBaseMass d n + eventDropSum (periodicEvents d n) ≤ T⌝ *
      Assn.list codes (List.ofFn fun i => (d i).encode18) * Assn.list numerators (List.ofFn n) *
      Assn.list pn oldn * Assn.list pq oldq * Assn.list pd oldd
  post := fun (d, n, _, _, _) args value => ⨆ (codes : ℕ) (numerators : ℕ) (pn : ℕ) (pq : ℕ) (pd : ℕ),
    ⌜args = [codes, numerators, h, pn, pq, pd] ∧
      value = periodicBaseMass d n + eventDropSum (periodicEvents d n)⌝ *
      Assn.list codes (List.ofFn fun i => (d i).encode18) * Assn.list numerators (List.ofFn n) *
      Assn.list pn ((periodicEvents d n).map ShiftEvent.numerator) *
      Assn.list pq ((periodicEvents d n).map ShiftEvent.denominator) *
      Assn.list pd ((periodicEvents d n).map ShiftEvent.decrement)

def eventRecordArrayCost (b h : ℕ) : ℕ := h * (7000 + 60 * b) + 1000

theorem writeEventRecordArrays_meets {w b h T : ℕ} {p : Program} {f writer summer : ℕ}
    (placed : p.procs[f]? = some (writeEventRecordArrays writer summer))
    (writerCorrect : Meets w p writer ((writeRequestEventsSpec w b).withCost fun _ _ => 60 * b + 6500))
    (sumPlaced : p.procs[summer]? = some Std.sum) :
    Meets w p f ((writeEventRecordArraysSpec w b h T).withCost fun _ _ => eventRecordArrayCost b h) := by
  have sumCorrect := Std.sum_meets (w := w) sumPlaced
  sep_enter ⟨d, n, oldn, oldq, oldd⟩
  have nLength : oldn.length = 5 * h := by assumption
  have qLength : oldq.length = 5 * h := by assumption
  have dLength : oldd.length = 5 * h := by assumption
  have entries : ∀ i, (d i).mantissa.size ≤ 18 ∧ 0 < (d i).value ∧ n i < 2 ^ b := by assumption
  have width : 2 ^ (100 + 2 * b) < 2 ^ w := by assumption
  have totalBound : periodicBaseMass d n + eventDropSum (periodicEvents d n) ≤ T := by assumption
  have totalWord : T < 2 ^ w := by assumption
  have oneWord : 1 < 2 ^ w :=
    (by norm_num : 1 < (2 : ℕ) ^ 1).trans_le
      ((Nat.pow_le_pow_right (by decide) (show 1 ≤ 100 + 2 * b by omega)).trans width.le)
  have fiveWord : 5 < 2 ^ w :=
    (by decide : 5 < (2 : ℕ) ^ 3).trans_le
      ((Nat.pow_le_pow_right (by decide) (show 3 ≤ 100 + 2 * b by omega)).trans width.le)
  have baseBound (i : ℕ) : eventBasePrefix d n i ≤ T :=
    (eventBasePrefix_le d n i).trans (by omega)
  have dropWord : ((periodicEvents d n).map ShiftEvent.decrement).sum < 2 ^ w := by
    change eventDropSum (periodicEvents d n) < 2 ^ w
    omega
  have initialWord : periodicBaseMass d n + ((periodicEvents d n).map ShiftEvent.decrement).sum <
      2 ^ w := totalBound.trans_lt totalWord
  have codeLength : (List.ofFn fun i => (d i).encode18).length = h := List.length_ofFn
  have numeratorLength : (List.ofFn n).length = h := List.length_ofFn
  have eventLength : ((periodicEvents d n).map ShiftEvent.decrement).length = 5 * h := by
    rw [List.length_map, periodicEvents_length]
  have budget : h * (6800 + 60 * b) + 150 * h + 100 + 9 * h + 11 ≤ eventRecordArrayCost b h := by
    unfold eventRecordArrayCost
    nlinarith
  have budgetInt : (h : ℤ) * (6800 + 60 * (b : ℤ)) + 150 * (h : ℤ) + 100 + 9 * (h : ℤ) + 11 ≤
      (eventRecordArrayCost b h : ℤ) := by
    exact_mod_cast budget
  sep_step
  sep_for fun i => ⟨[codes, numerators, h, pn, pq, pd, eventBasePrefix d n i, i, 0, 0], i ≤ h,
    (h - i) * (6800 + 60 * b) + 150 * h + 100,
    [Assn.list codes (List.ofFn fun j => (d j).encode18), Assn.list numerators (List.ofFn n),
      Assn.list pn ((eventRecordPrefix d n i).map ShiftEvent.numerator ++ oldn.drop (5 * i)),
      Assn.list pq ((eventRecordPrefix d n i).map ShiftEvent.denominator ++ oldq.drop (5 * i)),
      Assn.list pd ((eventRecordPrefix d n i).map ShiftEvent.decrement ++ oldd.drop (5 * i))]⟩
  · obtain ⟨entryBits, entryPositive, entryNumerator⟩ := entries ⟨i, hhi⟩
    have nRemaining : 5 ≤ (oldn.drop (5 * i)).length := by simp only [List.length_drop, nLength]; omega
    have qRemaining : 5 ≤ (oldq.drop (5 * i)).length := by simp only [List.length_drop, qLength]; omega
    have dRemaining : 5 ≤ (oldd.drop (5 * i)).length := by simp only [List.length_drop, dLength]; omega
    have nRowLength : ((oldn.drop (5 * i)).take 5).length = 5 :=
      List.length_take_of_le nRemaining
    have qRowLength : ((oldq.drop (5 * i)).take 5).length = 5 :=
      List.length_take_of_le qRemaining
    have dRowLength : ((oldd.drop (5 * i)).take 5).length = 5 :=
      List.length_take_of_le dRemaining
    have next := eventBasePrefix_succ d n i hhi
    have nextWord : eventBasePrefix d n i + requestBaseMass (d ⟨i, hhi⟩) (n ⟨i, hhi⟩) < 2 ^ w := by
      rw [← next]
      exact (baseBound (i + 1)).trans_lt totalWord
    have creditStep : (h - i) * (6800 + 60 * b) =
        (h - (i + 1)) * (6800 + 60 * b) + (6800 + 60 * b) := by
      rw [show h - i = (h - (i + 1)) + 1 by omega, Nat.add_mul, one_mul]
    have creditInt : ((h - i : ℕ) : ℤ) * (6800 + 60 * (b : ℤ)) =
        ((h - (i + 1) : ℕ) : ℤ) * (6800 + 60 * (b : ℤ)) + (6800 + 60 * (b : ℤ)) := by
      exact_mod_cast creditStep
    sep_apply split_event_prefix pn d n i hhi.le ShiftEvent.numerator oldn
    sep_apply split_event_prefix pq d n i hhi.le ShiftEvent.denominator oldq
    sep_apply split_event_prefix pd d n i hhi.le ShiftEvent.decrement oldd
    sep_apply split_event_list (pn + 5 * i) (oldn.drop (5 * i)) 5 nRemaining
    sep_apply split_event_list (pq + 5 * i) (oldq.drop (5 * i)) 5 qRemaining
    sep_apply split_event_list (pd + 5 * i) (oldd.drop (5 * i)) 5 dRemaining
    sep_step from (d ⟨i, hhi⟩, n ⟨i, hhi⟩,
      (oldn.drop (5 * i)).take 5, (oldq.drop (5 * i)).take 5, (oldd.drop (5 * i)).take 5)
    sep_apply append_event_prefix pn d n i hhi ShiftEvent.numerator
    sep_apply append_event_prefix pq d n i hhi ShiftEvent.denominator
    sep_apply append_event_prefix pd d n i hhi ShiftEvent.decrement
    have tailStep (old : List ℕ) : (old.drop (5 * i)).drop 5 = old.drop (5 * (i + 1)) := by
      rw [List.drop_drop]
      congr 1
    simp only [tailStep, show pn + 5 * i + 5 = pn + 5 * (i + 1) by omega,
      show pq + 5 * i + 5 = pq + 5 * (i + 1) by omega,
      show pd + 5 * i + 5 = pd + 5 * (i + 1) by omega]
    sep_apply (split_event_prefix pn d n (i + 1) (by omega) ShiftEvent.numerator oldn).symm
    sep_apply (split_event_prefix pq d n (i + 1) (by omega) ShiftEvent.denominator oldq).symm
    sep_apply (split_event_prefix pd d n (i + 1) (by omega) ShiftEvent.decrement oldd).symm
    sep_run
  · simp only [eventRecordPrefix_finish, eventBasePrefix_finish,
      List.drop_of_length_le (by omega : oldn.length ≤ 5 * h),
      List.drop_of_length_le (by omega : oldq.length ≤ 5 * h),
      List.drop_of_length_le (by omega : oldd.length ≤ 5 * h), List.append_nil]
    sep_step from ((periodicEvents d n).map ShiftEvent.decrement)
    sep_step
    rw [hdrops]
    rfl
  all_goals simp only [Nat.cast_zero, sub_zero]
  all_goals omega

def eventRecordArrayProgram : Program :=
  ⟨[writeEventRecordArrays 1 11, writeRequestEvents 2 10, writePositiveEvents 3, writeEventTable 4,
    writePositiveEvent 5, makeEventDenominator 6 7 8, exponentResidue, shortRank 9,
    expandEventMass, Std.bitLength, writeZeroEvents, Std.sum]⟩

theorem eventRecordArrayProgram_meets (w b h T : ℕ) :
    Meets w eventRecordArrayProgram 0
      ((writeEventRecordArraysSpec w b h T).withCost fun _ _ => eventRecordArrayCost b h) := by
  have generatorCorrect := makeEventDenominator_meets (w := w) (b := b) (p := eventRecordArrayProgram)
    (f := 5) (res := 6) (rk := 7) (expand := 8) (bl := 9)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  have stepCorrect := writePositiveEvent_meets (w := w) (b := b) (p := eventRecordArrayProgram)
    (f := 4) (generator := 5) (by rfl) generatorCorrect
  have positiveCorrect := writePositiveEvents_meets (w := w) (b := b) (p := eventRecordArrayProgram)
    (f := 2) (tableWriter := 3) (writer := 4) (by rfl) (by rfl) stepCorrect
  have writerCorrect := writeRequestEvents_meets (w := w) (b := b) (p := eventRecordArrayProgram)
    (f := 1) (positive := 2) (emptyWriter := 10) (by rfl) positiveCorrect (by rfl)
  exact writeEventRecordArrays_meets (p := eventRecordArrayProgram) (f := 0) (writer := 1)
    (summer := 11) (by rfl) writerCorrect (by rfl)

theorem eventRecordArrayProgram_meetsO (w b h T : ℕ) :
    MeetsO w eventRecordArrayProgram 0 (writeEventRecordArraysSpec w b h T)
      (fun _ _ => h * (b + 1) + 1) :=
  MeetsO.of_meets (eventRecordArrayProgram_meets w b h T) (by
    unfold eventRecordArrayCost
    wram_dominated)

theorem eventRecordArrayProgram_deterministic : eventRecordArrayProgram.IsDeterministic := by
  simp [eventRecordArrayProgram, Program.IsDeterministic, writeEventRecordArrays, writeRequestEvents,
    writePositiveEvents, writeEventTable, writePositiveEvent, makeEventDenominator, exponentResidue, shortRank,
    expandEventMass, Std.bitLength, writeZeroEvents, Std.sum, Stmt.NoRand, forRange, forUp]

#print axioms writeEventRecordArrays_meets
#print axioms eventRecordArrayProgram_meets
#print axioms eventRecordArrayProgram_deterministic

end BuyAtBulkTight.WordRam
