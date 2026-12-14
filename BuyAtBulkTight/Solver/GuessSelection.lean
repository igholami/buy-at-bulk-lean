import BuyAtBulkTight.Solver.GuessSearch
import BuyAtBulkTight.Solver.SolverNumerics

set_option autoImplicit false

/-! Selecting a successful geometric guess needs a failure certificate,
but no monotonicity of the test outcomes. -/
noncomputable section
namespace BuyAtBulkTight.Solver.GuessSearch

def selected (test : ℕ → Bool) (upper : ℕ) : ℕ :=
  if test 0 then 0 else (search test upper).upper

def selectedQueries (test : ℕ → Bool) (upper : ℕ) : ℕ :=
  if test 0 then 1 else 2 + (search test upper).queries

theorem selected_spec (test : ℕ → Bool) (upper : ℕ) (hupper : 0 < upper)
    (hgood : test upper = true) :
    selected test upper ≤ upper ∧ test (selected test upper) = true ∧
      (selected test upper = 0 ∨
        (0 < selected test upper ∧ test (selected test upper-1) = false)) ∧
      selectedQueries test upper ≤ 2 + Nat.clog 2 upper := by
  by_cases hz : test 0 = true
  · simp only [selected,selectedQueries,ite_eq_left hz]
    exact ⟨Nat.zero_le _,hz,Or.inl True.intro,by omega⟩
  · have hfalse : test 0 = false := Bool.eq_false_of_not_eq_true hz
    have hs := search_spec test upper hupper hfalse hgood
    simp only [selected,selectedQueries,ite_eq_right hz]
    refine ⟨hs.2.1,hs.2.2.2.1,Or.inr ⟨by omega,?_⟩,by omega⟩
    have he : (search test upper).upper-1 = (search test upper).lower := by omega
    rw [he]
    exact hs.2.2.1

def geometricGuess (L eta : ℝ) (j : ℕ) : ℝ := L*(1+eta)^j

theorem geometricGuess_pos {L eta : ℝ} (hL : 0 < L) (heta : 0 ≤ eta) (j : ℕ) :
    0 < geometricGuess L eta j := mul_pos hL (pow_pos (by linarith) _)

theorem geometricGuess_succ (L eta : ℝ) (j : ℕ) :
    geometricGuess L eta (j+1) = (1+eta)*geometricGuess L eta j := by
  unfold geometricGuess
  rw [pow_succ]
  ring

theorem selected_guess_bound (test : ℕ → Bool) (upper : ℕ) (hupper : 0 < upper)
    (hgood : test upper = true) {L eta F : ℝ}
    (hF : 0 ≤ F) (hL : L ≤ F) (heta : 0 ≤ eta)
    (failure : ∀ j, test j = false → geometricGuess L eta j < F) :
    geometricGuess L eta (selected test upper) ≤ (1+eta)*F := by
  have hs := selected_spec test upper hupper hgood
  rcases hs.2.2.1 with hz | ⟨hpos,hfail⟩
  · rw [hz]
    simp only [geometricGuess,pow_zero,mul_one]
    exact hL.trans (by nlinarith [mul_nonneg heta hF])
  · have hf := failure (selected test upper-1) hfail
    have he : selected test upper = (selected test upper-1)+1 := by omega
    rw [he,geometricGuess_succ]
    exact (mul_lt_mul_of_pos_left hf (by linarith : (0:ℝ)<1+eta)).le

theorem selected_cost_accuracy (test : ℕ → Bool) (upper : ℕ)
    (hupper : 0 < upper) (hgood : test upper = true) {L F epsilon cost : ℝ}
    (hF : 0 ≤ F) (hL : L ≤ F) (heps : 0 < epsilon) (heps1 : epsilon ≤ 1)
    (failure : ∀ j, test j = false → geometricGuess L (Numerics.stepSize epsilon) j < F)
    (hcost : cost ≤ (1+Numerics.stepSize epsilon)^2 *
      geometricGuess L (Numerics.stepSize epsilon) (selected test upper)) :
    cost ≤ (1+epsilon)*F := by
  have hg := selected_guess_bound test upper hupper hgood hF hL
    (Numerics.stepSize_pos heps).le failure
  calc
    cost ≤ (1+Numerics.stepSize epsilon)^2 *
        geometricGuess L (Numerics.stepSize epsilon) (selected test upper) := hcost
    _ ≤ (1+Numerics.stepSize epsilon)^2 *((1+Numerics.stepSize epsilon)*F) :=
      mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    _ = (1+Numerics.stepSize epsilon)^3 * F := by ring
    _ ≤ (1+epsilon)*F := mul_le_mul_of_nonneg_right
      (Numerics.chosen_step_accuracy heps heps1) hF

#print axioms selected_spec
#print axioms selected_cost_accuracy

end BuyAtBulkTight.Solver.GuessSearch
