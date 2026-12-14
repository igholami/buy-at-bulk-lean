import BuyAtBulkTight.WordRam.PeriodicEventArithmetic
import BuyAtBulkTight.External.WordRAM.Std.Array

/-! Fixed word-RAM procedures for comparing periodic-shift objectives and for
forming sortable event keys.  Both use exact bounded integer arithmetic.
The overflow premises are connected to the actual grid masses in
`PeriodicEventArithmetic`; array construction and the sweep are separate
composition obligations. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def eventCostDecision (p total q p' total' q' : ℕ) : ℕ :=
  if p * total * q' ≤ p' * total' * q then 1 else 0

wram_def eventCostLe (p, total, q, p2, total2, q2) {
  left := p * total
  left := left * q2
  right := p2 * total2
  right := right * q
  if right < left {
    return 0
  } else {
    return 1
  }
}

def eventCostLeSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (p, total, q, p', total', q') args =>
    ⌜args = [p, total, q, p', total', q'] ∧ 0 < q ∧ 0 < q' ∧
      p * total * q' < 2 ^ w ∧ p' * total' * q < 2 ^ w ∧ 1 < 2 ^ w⌝
  post := fun (p, total, q, p', total', q') args v =>
    ⌜args = [p, total, q, p', total', q'] ∧ v = eventCostDecision p total q p' total' q'⌝

theorem eventCostLe_meets {w : ℕ} {program : Program} {f : ℕ}
    (placed : program.procs[f]? = some eventCostLe) :
    Meets w program f ((eventCostLeSpec w).withCost fun _ _ => 100) := by
  sep_enter ⟨p, total, q, p', total', q'⟩
  have firstDenominator : 0 < q := by assumption
  have secondDenominator : 0 < q' := by assumption
  have leftBound : p * total * q' < 2 ^ w := by assumption
  have rightBound : p' * total' * q < 2 ^ w := by assumption
  have leftPartial : p * total < 2 ^ w :=
    (Nat.le_mul_of_pos_right (p * total) secondDenominator).trans_lt leftBound
  have rightPartial : p' * total' < 2 ^ w :=
    (Nat.le_mul_of_pos_right (p' * total') firstDenominator).trans_lt rightBound
  sep_run
  all_goals simp only [eventCostDecision]
  all_goals split_ifs <;> omega

theorem eventCostDecision_eq_one_iff (p total q p' total' q' : ℕ)
    (positive : 0 < q) (positive' : 0 < q') :
    eventCostDecision p total q p' total' q' = 1 ↔
      (p : ℚ) / q * total / 2 ^ 42 ≤ (p' : ℚ) / q' * total' / 2 ^ 42 := by
  rw [fraction_cost_le_iff p q total p' q' total' positive positive']
  simp [eventCostDecision]

wram_def eventKey (cap, numerator, denominator) {
  square := cap * cap
  scaled := numerator * square
  return scaled / denominator
}

def eventKeySpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (cap, numerator, denominator) args =>
    ⌜args = [cap, numerator, denominator] ∧ 0 < denominator ∧ cap ^ 2 < 2 ^ w ∧
      numerator * cap ^ 2 < 2 ^ w⌝
  post := fun (cap, numerator, denominator) args v =>
    ⌜args = [cap, numerator, denominator] ∧ v = fractionKey cap numerator denominator⌝

theorem eventKey_meets {w : ℕ} {program : Program} {f : ℕ}
    (placed : program.procs[f]? = some eventKey) :
    Meets w program f ((eventKeySpec w).withCost fun _ _ => 50) := by
  sep_enter ⟨cap, numerator, denominator⟩
  have squareBound : cap * cap < 2 ^ w := by simpa only [pow_two] using h_1
  have productBound : numerator * (cap * cap) < 2 ^ w := by simpa only [pow_two] using h_2
  sep_run
  all_goals simp_all only [fractionKey, pow_two]

theorem eventCostLe_noRand : eventCostLe.NoRand := by decide
theorem eventKey_noRand : eventKey.NoRand := by decide

/-- The sum subroutine is included for the common-denominator mass array. -/
def eventArithmeticProgram : Program := ⟨[eventCostLe, eventKey, Std.sum]⟩

theorem eventArithmetic_compare_meets (w : ℕ) :
    Meets w eventArithmeticProgram 0 ((eventCostLeSpec w).withCost fun _ _ => 100) :=
  eventCostLe_meets (program := eventArithmeticProgram) (f := 0) (by rfl)

theorem eventArithmetic_key_meets (w : ℕ) :
    Meets w eventArithmeticProgram 1 ((eventKeySpec w).withCost fun _ _ => 50) :=
  eventKey_meets (program := eventArithmeticProgram) (f := 1) (by rfl)

theorem eventArithmetic_sum_meets (w : ℕ) :
    Meets w eventArithmeticProgram 2 ((Std.sumSpec w).withCost fun xs _ => 20 * xs.length + 20) :=
  Std.sum_meets (p := eventArithmeticProgram) (f := 2) (by rfl)

theorem eventArithmetic_compare_meetsO (w : ℕ) :
    MeetsO w eventArithmeticProgram 0 (eventCostLeSpec w) (fun _ _ => 1) :=
  MeetsO.of_meets (eventArithmetic_compare_meets w) (by wram_dominated)

theorem eventArithmetic_key_meetsO (w : ℕ) :
    MeetsO w eventArithmeticProgram 1 (eventKeySpec w) (fun _ _ => 1) :=
  MeetsO.of_meets (eventArithmetic_key_meets w) (by wram_dominated)

theorem eventArithmetic_sum_meetsO (w : ℕ) :
    MeetsO w eventArithmeticProgram 2 (Std.sumSpec w) (fun xs _ => xs.length + 1) :=
  Std.sum_meetsO (p := eventArithmeticProgram) (f := 2) (by rfl)

theorem eventArithmetic_deterministic : eventArithmeticProgram.IsDeterministic := by
  intro body belongs
  change body ∈ [eventCostLe, eventKey, Std.sum] at belongs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl
  · exact eventCostLe_noRand
  · exact eventKey_noRand
  · decide

#print axioms eventArithmetic_compare_meets
#print axioms eventArithmetic_key_meets
#print axioms eventArithmetic_deterministic

end BuyAtBulkTight.WordRam
