import BuyAtBulkTight.Solver.SequentialParameters
import BuyAtBulkTight.Solver.SequentialDuality
import BuyAtBulkTight.Solver.SequentialRecordedSelection

set_option autoImplicit false

/-! A feasible fractional solver with the concrete sweep count. Its sole
conditional interface is the exact one-request excess-flow oracle. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
namespace ResourceSystem
variable (S : ResourceSystem R h P)

def solveExecution (K : ℕ) (hr : 0 < Fintype.card R) (hh : 0 < h) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (denominator (Fintype.card R) h K)) : S.FractionalRouting × ℕ :=
  S.recordedSelection (parameters (Fintype.card R) h K hr hh hK) oracle hh initialFlows
    (sweepCount (denominator (Fintype.card R) h K) K)

def solve (K : ℕ) (hr : 0 < Fintype.card R) (hh : 0 < h) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (denominator (Fintype.card R) h K)) : S.FractionalRouting :=
  (S.solveExecution K hr hh hK oracle).1

theorem solve_eq_bestCandidate (K : ℕ) (hr : 0 < Fintype.card R) (hh : 0 < h) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (denominator (Fintype.card R) h K)) :
    S.solve K hr hh hK oracle =
      S.bestCandidate (parameters (Fintype.card R) h K hr hh hK) oracle hh
        (sweepCount (denominator (Fintype.card R) h K) K)
        (sweepCount_pos (denominator_pos hr hh (by omega)) (by omega)) :=
  S.recordedSelection_output (parameters (Fintype.card R) h K hr hh hK) oracle hh initialFlows
    (sweepCount (denominator (Fintype.card R) h K) K)
    (sweepCount_pos (denominator_pos hr hh (by omega)) (by omega))

theorem solveExecution_calls (K : ℕ) (hr : 0 < Fintype.card R) (hh : 0 < h) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (denominator (Fintype.card R) h K)) :
    (S.solveExecution K hr hh hK oracle).2 =
      h * sweepCount (denominator (Fintype.card R) h K) K :=
  S.recordedSelection_calls (parameters (Fintype.card R) h K hr hh hK) oracle hh initialFlows
    (sweepCount (denominator (Fintype.card R) h K) K)

/-- Concrete conditional solver, comparing against every feasible routing of
scaled cost at least `Q`. It returns actual unit flows and feasible openings. -/
theorem solve_approximation (K : ℕ) (hr : 0 < Fintype.card R) (hh : 0 < h) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (denominator (Fintype.card R) h K))
    (Q : ℝ) (hQ : 0 ≤ Q) (coefficient_bound : ∀ v, S.buying v ≤ (h : ℝ)*Q)
    (f : S.FractionalRouting) (lower : Q ≤ f.cost) :
    (S.solve K hr hh hK oracle).cost ≤ (1+6*((1 : ℝ)/K))*f.cost := by
  rw [S.solve_eq_bestCandidate]
  let c := parameters (Fintype.card R) h K hr hh hK
  have hgrid : S.gridError c ≤ 2*c.eta^2*f.cost := by
    apply (S.concrete_grid_error K hr hh hK Q hQ coefficient_bound).trans
    exact mul_le_mul_of_nonneg_left lower (by positivity)
  exact S.bestCandidate_approximation c oracle hh _ _ (sweepCount_horizon (by omega)) f hgrid

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.solve_approximation
#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.ExcessResponse.minimizes
