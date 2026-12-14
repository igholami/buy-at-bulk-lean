import BuyAtBulkTight.Solver.PaperSolver
import BuyAtBulkTight.Solver.SequentialSparsity

/-! Common denominator and sparse support of the same paper-parameter run. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.ResourceSystem
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
  (S : ResourceSystem R h P)

theorem solvePaper_onGrid (r K : ℕ) (hr : 0 < r) (hh : 0 < h) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (denominator r h K))
    (grid : oracle.GridValued S (denominator r h K)) :
    FractionalRouting.OnGrid S (denominator r h K) (S.solvePaper r K hr hh hK oracle) := by
  rw [S.solvePaper_eq_bestCandidate]
  apply S.candidate_onGrid _ hh
  intro i p
  exact grid i _ _ _ p

theorem solvePaper_sparse (r K : ℕ) (hr : 0 < r) (hh : 0 < h) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (denominator r h K)) (bound : ℕ)
    (sparse : oracle.Sparse S (denominator r h K) bound) (i : Fin h) :
    ((S.solvePaper r K hr hh hK oracle).flow i).positiveSupport.card ≤ bound := by
  rw [S.solvePaper_eq_bestCandidate]
  exact sparse i _ _ _

end BuyAtBulkTight.Solver.Sequential.ResourceSystem
