import BuyAtBulkTight.WordRam.ThresholdBisectionProgram

/-! Total threshold search: test the upper bound first and return an
explicit absence sentinel if no threshold in the range succeeds. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def findThreshold (test bisection : ℕ) (context, upper) {
  yes := test(context, upper)
  if yes {
    result := bisection(context, upper)
    return result
  }
  return upper + 1
}

def findThresholdSpec (w context upper : ℕ) (predicate : ℕ → Prop) (workspace : Assn) : Spec Unit where
  pre := fun _ args => ⌜args = [context, upper] ∧ upper + 1 < 2 ^ w⌝ * workspace
  post := fun _ args value => ⌜args = [context, upper] ∧ value ≤ upper + 1 ∧
    (value ≤ upper → predicate value ∧ ∀ j < value, ¬ predicate j) ∧
    (value = upper + 1 → ∀ j ≤ upper, ¬ predicate j)⌝ * workspace

theorem findThreshold_meets {w : ℕ} {program : Program} {entry test bisection : ℕ}
    (placed : program.procs[entry]? = some (findThreshold test bisection))
    (bisectionPlaced : program.procs[bisection]? = some (bisectThreshold test))
    (context upper testCost : ℕ) (predicate : ℕ → Prop) (workspace : Assn)
    (monotone : ∀ a b, a ≤ b → predicate a → predicate b)
    (testCorrect : Meets w program test
      ((thresholdDecisionSpec context upper predicate workspace).withCost fun _ _ => testCost)) :
    Meets w program entry ((findThresholdSpec w context upper predicate workspace).withCost
      fun _ _ => testCost + (testCost + 80) * Nat.clog 2 (upper + 1) + 150) := by
  have bisectionCorrect := bisectThreshold_meets bisectionPlaced context upper testCost
    predicate workspace monotone testCorrect
  sep_enter ignored
  sep_step from upper
  sep_step
  · sep_step
    sep_step from ()
    sep_run
    all_goals first | omega | tauto | (push_cast; omega)
  · sep_run
    all_goals first
      | omega
      | tauto
      | (push_cast; omega)
      | (intro equal j bounded positive
         have above := monotone j upper bounded positive
         have one := h_2.mpr above
         omega)

theorem firstThreshold_result_spec (upper result : ℕ) (predicate : ℕ → Prop)
    (range : result ≤ upper + 1)
    (found : result ≤ upper → predicate result ∧ ∀ j < result, ¬ predicate j)
    (absent : result = upper + 1 → ∀ j ≤ upper, ¬ predicate j) :
    (result ≤ upper ↔ ∃ j ≤ upper, predicate j) ∧
      (result = upper + 1 ↔ ∀ j ≤ upper, ¬ predicate j) := by
  constructor
  · constructor
    · intro valid
      exact ⟨result, valid, (found valid).1⟩
    · rintro ⟨j, bound, positive⟩
      by_contra missing
      exact absent (by omega) j bound positive
  · constructor
    · exact absent
    · intro none
      by_contra foundSome
      have valid : result ≤ upper := by omega
      exact none result valid (found valid).1

#print axioms findThreshold_meets
#print axioms firstThreshold_result_spec

end BuyAtBulkTight.WordRam
