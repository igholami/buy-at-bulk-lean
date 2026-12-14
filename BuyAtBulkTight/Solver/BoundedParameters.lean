import BuyAtBulkTight.Solver.PaperSolverGrid

/-!
# The bounded-instance grid in Section 13

Here the coefficient cap is `A*Q` rather than `h*Q`. The denominator and
the recorded run are therefore the literal `M=r*h*A*K^2` construction.
The cost-support argument again uses the original resource bound `r`.
-/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators

def boundedDenominator (r h A K : ℕ) : ℕ := r * h * A * K ^ 2

theorem boundedDenominator_pos {r h A K : ℕ}
    (hr : 0 < r) (hh : 0 < h) (hA : 0 < A) (hK : 0 < K) :
    0 < boundedDenominator r h A K := by unfold boundedDenominator; positivity

theorem boundedDenominator_ge_two {r h A K : ℕ}
    (hr : 0 < r) (hh : 0 < h) (hA : 0 < A) (hK : 4 ≤ K) :
    2 ≤ boundedDenominator r h A K := by
  have factor : 1 ≤ r * h * A := by
    have : 0 < r * h * A := by positivity
    omega
  calc
    2 ≤ K ^ 2 := by nlinarith
    _ = 1 * K ^ 2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ factor

def boundedParameters (r h A K : ℕ)
    (hr : 0 < r) (hh : 0 < h) (hA : 0 < A) (hK : 4 ≤ K) : Parameters := by
  have hk : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hm : (0 : ℝ) < boundedDenominator r h A K :=
    by exact_mod_cast boundedDenominator_pos hr hh hA (by omega)
  have hk4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hm2 : (2 : ℝ) ≤ boundedDenominator r h A K :=
    by exact_mod_cast boundedDenominator_ge_two hr hh hA hK
  have eta : (1 : ℝ) / K ≤ 1 / 4 :=
    (div_le_div_iff₀ hk (by norm_num)).mpr (by linarith)
  have grid : spacing (boundedDenominator r h A K) ≤ 1 / 2 := by
    unfold spacing
    exact (div_le_div_iff₀ hm (by norm_num)).mpr (by linarith)
  exact {
    denominator := boundedDenominator r h A K
    positive := boundedDenominator_pos hr hh hA (by omega)
    eta := 1 / K
    eta_pos := by positivity
    eta_le := eta
    cap_le := by linarith }

variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
namespace ResourceSystem
variable {S : ResourceSystem R h P} {r : ℕ}

theorem CostSupport.buyingMass_le_cap (support : S.CostSupport r)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ v, S.buying v ≤ B) :
    S.buyingMass ≤ (r : ℝ) * B := by
  calc
    _ = ∑ v ∈ support.carrier, S.buying v :=
      support.sum_eq S.buying support.buying_off
    _ ≤ ∑ _v ∈ support.carrier, B := Finset.sum_le_sum fun v _ => bound v
    _ = (support.carrier.card : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast support.card_le) hB

theorem CostSupport.bounded_grid_error (support : S.CostSupport r) (A K : ℕ)
    (hr : 0 < r) (hh : 0 < h) (hA : 0 < A) (hK : 4 ≤ K)
    (Q : ℝ) (hQ : 0 ≤ Q) (bound : ∀ v, S.buying v ≤ (A : ℝ) * Q) :
    S.gridError (boundedParameters r h A K hr hh hA hK) ≤
      2 * ((1 : ℝ) / K) ^ 2 * Q := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have mass := support.buyingMass_le_cap ((A : ℝ) * Q) (by positivity) bound
  change ((h : ℝ) + 1) * spacing (boundedDenominator r h A K) * S.buyingMass ≤ _
  have factor : 0 ≤ ((h : ℝ) + 1) * spacing (boundedDenominator r h A K) := by
    exact mul_nonneg (by positivity)
      (spacing_pos (boundedDenominator_pos hr hh hA (by omega))).le
  calc
    _ ≤ ((h : ℝ) + 1) * spacing (boundedDenominator r h A K) *
        ((r : ℝ) * ((A : ℝ) * Q)) := mul_le_mul_of_nonneg_left mass factor
    _ = (((h : ℝ) + 1) / (h : ℝ)) * ((1 : ℝ) / K) ^ 2 * Q := by
      simp only [spacing, boundedDenominator, Nat.cast_mul, Nat.cast_pow]
      field_simp [hrR.ne', hhR.ne', hAR.ne', hkR.ne']
    _ ≤ _ := by
      have ratio : ((h : ℝ) + 1) / (h : ℝ) ≤ 2 :=
        (div_le_iff₀ hhR).mpr (by linarith)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ratio (sq_nonneg _)) hQ

variable (S)

def solveBoundedExecution (r A K : ℕ) (hr : 0 < r) (hh : 0 < h)
    (hA : 0 < A) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (boundedDenominator r h A K)) : S.FractionalRouting × ℕ :=
  S.recordedSelection (boundedParameters r h A K hr hh hA hK) oracle hh initialFlows
    (paperSweepCount (boundedDenominator r h A K) K)

def solveBounded (r A K : ℕ) (hr : 0 < r) (hh : 0 < h) (hA : 0 < A) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (boundedDenominator r h A K)) : S.FractionalRouting :=
  (S.solveBoundedExecution r A K hr hh hA hK oracle).1

theorem solveBounded_eq_bestCandidate (r A K : ℕ) (hr : 0 < r) (hh : 0 < h)
    (hA : 0 < A) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (boundedDenominator r h A K)) :
    S.solveBounded r A K hr hh hA hK oracle =
      S.bestCandidate (boundedParameters r h A K hr hh hA hK) oracle hh
        (paperSweepCount (boundedDenominator r h A K) K)
        (paperSweepCount_pos (boundedDenominator_pos hr hh hA (by omega)) (by omega)) :=
  S.recordedSelection_output (boundedParameters r h A K hr hh hA hK) oracle hh initialFlows
    (paperSweepCount (boundedDenominator r h A K) K)
    (paperSweepCount_pos (boundedDenominator_pos hr hh hA (by omega)) (by omega))

theorem solveBoundedExecution_calls (r A K : ℕ) (hr : 0 < r) (hh : 0 < h)
    (hA : 0 < A) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (boundedDenominator r h A K)) :
    (S.solveBoundedExecution r A K hr hh hA hK oracle).2 =
      h * paperSweepCount (boundedDenominator r h A K) K :=
  S.recordedSelection_calls (boundedParameters r h A K hr hh hA hK) oracle hh initialFlows
    (paperSweepCount (boundedDenominator r h A K) K)

theorem solveBounded_approximation (r A K : ℕ) (support : S.CostSupport r)
    (hr : 0 < r) (hh : 0 < h) (hA : 0 < A) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (boundedDenominator r h A K))
    (Q : ℝ) (hQ : 0 ≤ Q) (bound : ∀ v, S.buying v ≤ (A : ℝ) * Q)
    (f : S.FractionalRouting) (lower : Q ≤ f.cost) :
    (S.solveBounded r A K hr hh hA hK oracle).cost ≤ (1 + 6 * ((1 : ℝ) / K)) * f.cost := by
  rw [S.solveBounded_eq_bestCandidate]
  let c := boundedParameters r h A K hr hh hA hK
  have grid : S.gridError c ≤ 2 * c.eta ^ 2 * f.cost := by
    apply (support.bounded_grid_error A K hr hh hA hK Q hQ bound).trans
    exact mul_le_mul_of_nonneg_left lower (by positivity)
  exact S.bestCandidate_approximation c oracle hh _ _
    (paperSweepCount_horizon (boundedDenominator_pos hr hh hA (by omega)) (by omega)) f grid

theorem solveBounded_onGrid (r A K : ℕ) (hr : 0 < r) (hh : 0 < h)
    (hA : 0 < A) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (boundedDenominator r h A K))
    (grid : oracle.GridValued S (boundedDenominator r h A K)) :
    FractionalRouting.OnGrid S (boundedDenominator r h A K)
      (S.solveBounded r A K hr hh hA hK oracle) := by
  rw [S.solveBounded_eq_bestCandidate]
  apply S.candidate_onGrid _ hh
  intro i p
  exact grid i _ _ _ p

theorem solveBounded_sparse (r A K : ℕ) (hr : 0 < r) (hh : 0 < h)
    (hA : 0 < A) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (boundedDenominator r h A K)) (bound : ℕ)
    (sparse : oracle.Sparse S (boundedDenominator r h A K) bound) (i : Fin h) :
    ((S.solveBounded r A K hr hh hA hK oracle).flow i).positiveSupport.card ≤ bound := by
  rw [S.solveBounded_eq_bestCandidate]
  exact sparse i _ _ _

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.CostSupport.bounded_grid_error
#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.solveBounded_approximation
