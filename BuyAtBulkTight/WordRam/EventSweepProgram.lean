import BuyAtBulkTight.WordRam.EventSweepState
import BuyAtBulkTight.WordRam.EventArithmeticProgram

/-! A word-RAM array scan for periodic events.  It reads parallel numerator,
denominator, and decrement arrays once and writes the best three-word sample.
Sorting and generating these arrays are separate, explicit composition steps.
The scan itself is linear and verifies the exact integer-state reference. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def sweepEventArrays (compare : ℕ) (pn, pq, pd, count, total, output) {
  current := total
  bestNumerator := 1
  bestDenominator := 1
  bestMass := total
  for i in 0 .. count {
    numerator := mem[pn + i]
    denominator := mem[pq + i]
    decrement := mem[pd + i]
    current := current - decrement
    better := compare(numerator, current, denominator, bestNumerator, bestMass, bestDenominator)
    if better {
      bestNumerator := numerator
      bestDenominator := denominator
      bestMass := current
    }
    numerator := 0
    denominator := 0
    decrement := 0
    better := 0
  }
  mem[output] := bestNumerator
  mem[output + 1] := bestDenominator
  mem[output + 2] := bestMass
  return 0
}

def sweepEventArraysSpec (w P Q T : ℕ) : Spec (ℕ × List ShiftEvent × List ℕ) where
  pre := fun (base, events, buffer) args => ⨆ (pn : ℕ) (pq : ℕ) (pd : ℕ) (output : ℕ),
    ⌜args = [pn, pq, pd, events.length, base + eventDropSum events, output] ∧ buffer.length = 3 ∧
      events.length < 2 ^ w ∧ 1 < 2 ^ w ∧ 1 ≤ P ∧ 1 ≤ Q ∧ base + eventDropSum events ≤ T ∧
      P * T * Q < 2 ^ w ∧
      (∀ event ∈ events, event.numerator ≤ P ∧ 0 < event.denominator ∧ event.denominator ≤ Q)⌝ *
      Assn.list pn (events.map ShiftEvent.numerator) * Assn.list pq (events.map ShiftEvent.denominator) *
      Assn.list pd (events.map ShiftEvent.decrement) * Assn.list output buffer
  post := fun (base, events, _) args v => ⨆ (pn : ℕ) (pq : ℕ) (pd : ℕ) (output : ℕ),
    ⌜args = [pn, pq, pd, events.length, base + eventDropSum events, output] ∧ v = 0⌝ *
      Assn.list pn (events.map ShiftEvent.numerator) * Assn.list pq (events.map ShiftEvent.denominator) *
      Assn.list pd (events.map ShiftEvent.decrement) *
      Assn.list output [(sweepChoice base events).numerator, (sweepChoice base events).denominator,
        (sweepChoice base events).mass]

theorem sweepEventArrays_meets {w P Q T : ℕ} {program : Program} {f compare : ℕ}
    (placed : program.procs[f]? = some (sweepEventArrays compare))
    (comparePlaced : program.procs[compare]? = some eventCostLe) :
    Meets w program f ((sweepEventArraysSpec w P Q T).withCost fun x _ => 400 * x.2.1.length + 200) := by
  have comparisonCorrect := eventCostLe_meets (w := w) comparePlaced
  sep_enter ⟨base, events, buffer⟩
  have outputLength : buffer.length = 3 := by assumption
  have numeratorOne : 1 ≤ P := by assumption
  have denominatorOne : 1 ≤ Q := by assumption
  have massBound : base + eventDropSum events ≤ T := by assumption
  have productsFit : P * T * Q < 2 ^ w := by assumption
  have entries : ∀ event ∈ events,
      event.numerator ≤ P ∧ 0 < event.denominator ∧ event.denominator ≤ Q := by assumption
  sep_run
  sep_for fun i => ⟨[pn, pq, pd, events.length, base + eventDropSum events, output,
      (sweepStateAt (base + eventDropSum events) events i).total,
      (sweepStateAt (base + eventDropSum events) events i).best.numerator,
      (sweepStateAt (base + eventDropSum events) events i).best.denominator,
      (sweepStateAt (base + eventDropSum events) events i).best.mass,
      i, 0, 0, 0, 0], i ≤ events.length, 300 * (events.length - i) + 100,
      [Assn.list pn (events.map ShiftEvent.numerator), Assn.list pq (events.map ShiftEvent.denominator),
        Assn.list pd (events.map ShiftEvent.decrement), Assn.list output buffer]⟩
  · have entry := entries events[i] (List.getElem_mem hhi)
    have current := sweepStateAt_bounded P Q T (base + eventDropSum events) events
      numeratorOne denominatorOne massBound entries i
    have next := sweepStateAt_succ (base + eventDropSum events) events i hhi
    have nextMass : (sweepStateAt (base + eventDropSum events) events i).total - events[i].decrement ≤ T :=
      (Nat.sub_le _ _).trans current.1
    have leftProduct : events[i].numerator *
        ((sweepStateAt (base + eventDropSum events) events i).total - events[i].decrement) *
        (sweepStateAt (base + eventDropSum events) events i).best.denominator < 2 ^ w :=
      (Nat.mul_le_mul (Nat.mul_le_mul entry.1 nextMass) current.2.2.2.1).trans_lt productsFit
    have rightProduct : (sweepStateAt (base + eventDropSum events) events i).best.numerator *
        (sweepStateAt (base + eventDropSum events) events i).best.mass * events[i].denominator < 2 ^ w :=
      (Nat.mul_le_mul (Nat.mul_le_mul current.2.1 current.2.2.2.2) entry.2.2).trans_lt productsFit
    generalize stateEq : sweepStateAt (base + eventDropSum events) events i = state at *
    rcases state with ⟨total, bestNumerator, bestDenominator, bestMass⟩
    dsimp only [SweepBounded] at current nextMass leftProduct rightProduct
    simp only [sweepStateStep, ShiftEvent.sample] at next
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step from (events[i].numerator, total - events[i].decrement, events[i].denominator,
      bestNumerator, bestMass, bestDenominator)
    split_ifs at next <;> sep_run
    all_goals simp_all only [List.getElem_map, eventCostDecision, ite_true, ite_false]
    all_goals first | omega | rfl
  · sep_run
    rw [sweepStateAt_finish, List.eq_getElem_of_length_eq_three buffer outputLength]
    rfl

theorem sweepEventArrays_meetsO {w P Q T : ℕ} {program : Program} {f compare : ℕ}
    (placed : program.procs[f]? = some (sweepEventArrays compare))
    (comparePlaced : program.procs[compare]? = some eventCostLe) :
    MeetsO w program f (sweepEventArraysSpec w P Q T) (fun x _ => x.2.1.length + 1) :=
  MeetsO.of_meets (sweepEventArrays_meets placed comparePlaced) (by wram_dominated)

theorem sweepEventArrays_noRand (compare : ℕ) : (sweepEventArrays compare).NoRand := by
  simp [sweepEventArrays, Stmt.NoRand, forRange, forUp]

def eventSweepProgram : Program := ⟨[sweepEventArrays 1, eventCostLe]⟩

theorem eventSweepProgram_meets (w P Q T : ℕ) :
    Meets w eventSweepProgram 0
      ((sweepEventArraysSpec w P Q T).withCost fun x _ => 400 * x.2.1.length + 200) :=
  sweepEventArrays_meets (program := eventSweepProgram) (f := 0) (compare := 1) (by rfl) (by rfl)

theorem eventSweepProgram_meetsO (w P Q T : ℕ) :
    MeetsO w eventSweepProgram 0 (sweepEventArraysSpec w P Q T) (fun x _ => x.2.1.length + 1) :=
  MeetsO.of_meets (eventSweepProgram_meets w P Q T) (by wram_dominated)

theorem eventSweepProgram_deterministic : eventSweepProgram.IsDeterministic := by
  intro body member
  change body ∈ [sweepEventArrays 1, eventCostLe] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact sweepEventArrays_noRand 1
  · exact eventCostLe_noRand

#print axioms eventSweepProgram_meets
#print axioms eventSweepProgram_deterministic

end BuyAtBulkTight.WordRam
