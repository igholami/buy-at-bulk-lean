import BuyAtBulkTight.External.WordRAM.Std.Search

/-! A word-RAM bisection loop with charged predicate calls.  This is a
composition lemma: its predicate routine must meet the stated memory and
truth-value contract.  The graph implementation supplies that routine. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def thresholdDecisionSpec (context upper : ℕ) (predicate : ℕ → Prop) (workspace : Assn) : Spec ℕ where
  pre := fun threshold args => ⌜args = [context, threshold] ∧ threshold ≤ upper⌝ * workspace
  post := fun threshold args value =>
    ⌜args = [context, threshold] ∧ (value = 0 ∨ value = 1) ∧ (value = 1 ↔ predicate threshold)⌝ * workspace

wram_def bisectThreshold (test : ℕ) (context, upper) {
  lo := 0
  hi := upper
  while lo < hi {
    mid := lo + (hi - lo) / 2
    yes := test(context, mid)
    if yes { hi := mid } else { lo := mid + 1 }
  }
  return lo
}

def bisectThresholdSpec (w context upper : ℕ) (predicate : ℕ → Prop) (workspace : Assn) : Spec Unit where
  pre := fun _ args => ⌜args = [context, upper] ∧ upper + 1 < 2 ^ w ∧ predicate upper⌝ * workspace
  post := fun _ args value => ⌜args = [context, upper] ∧ value ≤ upper ∧ predicate value ∧
    ∀ j < value, ¬ predicate j⌝ * workspace

theorem bisectThreshold_meets {w : ℕ} {program : Program} {entry test : ℕ}
    (placed : program.procs[entry]? = some (bisectThreshold test))
    (context upper testCost : ℕ) (predicate : ℕ → Prop) (workspace : Assn)
    (monotone : ∀ a b, a ≤ b → predicate a → predicate b)
    (testCorrect : Meets w program test
      ((thresholdDecisionSpec context upper predicate workspace).withCost fun _ _ => testCost)) :
    Meets w program entry ((bisectThresholdSpec w context upper predicate workspace).withCost
      fun _ _ => (testCost + 80) * Nat.clog 2 (upper + 1) + 50) := by
  sep_enter ignored
  sep_run
  sep_while (fun q : ℕ × ℕ × ℕ × ℕ =>
    (⟨[context, upper, q.1, q.2.1, q.2.2.1, q.2.2.2],
      q.1 ≤ q.2.1 ∧ q.2.1 ≤ upper ∧ predicate q.2.1 ∧ (∀ j < q.1, ¬ predicate j),
      (testCost + 80) * Nat.clog 2 (q.2.1 - q.1 + 1) + 10, [workspace]⟩ : SInv))
    (fun q => q.2.1 - q.1) with ⟨lo, hi, mid, yes⟩
  · sep_run
    all_goals first
      | omega
      | (have half := Std.clog_half (d := hi - lo) (d' := mid_1 - lo) (by omega) (by omega)
         have scale := Nat.mul_le_mul_left (testCost + 80) half
         have scaleInt : ((testCost : ℤ) + 80) * ((Nat.clog 2 (mid_1 - lo + 1) : ℤ) + 1) ≤
             ((testCost : ℤ) + 80) * (Nat.clog 2 (hi - lo + 1) : ℤ) := by exact_mod_cast scale
         nlinarith)
      | (have half := Std.clog_half (d := hi - lo) (d' := hi - (mid_1 + 1)) (by omega) (by omega)
         have scale := Nat.mul_le_mul_left (testCost + 80) half
         have scaleInt : ((testCost : ℤ) + 80) * ((Nat.clog 2 (hi - (mid_1 + 1) + 1) : ℤ) + 1) ≤
             ((testCost : ℤ) + 80) * (Nat.clog 2 (hi - lo + 1) : ℤ) := by exact_mod_cast scale
         nlinarith)
      | (intro j smaller positive
         by_cases before : j < lo
         · exact hinv_3 j before positive
         · have above := monotone j mid_1 (by omega) positive
           have one := h_3.mpr above
           omega)
      | tauto
  · sep_run
    all_goals first | omega | (simpa only [show lo = hi by omega] using hinv_2) | assumption
  · simp only [Nat.sub_zero]
    push_cast
    omega

#print axioms bisectThreshold_meets

end BuyAtBulkTight.WordRam
