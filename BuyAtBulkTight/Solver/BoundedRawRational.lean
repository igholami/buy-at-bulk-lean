import BuyAtBulkTight.Solver.BoundedRawOriginal

/-! Exact rational coordinates of the actual bounded, raw-input solver output. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.BoundedRawOriginal
open BuyAtBulk BuyAtBulk.EdgeOnlyGap BuyAtBulkTight.WordRam

variable (D : GraphData) (data : RawGraphInput D)
  (seed : D.toInstance.FractionalSolution) (hseed : D.toInstance.Feasible seed)
  (hh : 0 < D.requestCount) (K : ℕ) (hK : 4 ≤ K)

theorem realRun_rational :
    RationalCoordinates D.toInstance (realRun D data seed hseed hh K hK) := by
  have grid := realRun_onGrid D data seed hseed hh K hK
  exact ⟨fun a => onGrid_rational (grid.1 a), fun i p => onGrid_rational (grid.2 i p)⟩

def run : D.toInstance.FractionalSolution :=
  rationalize D.toInstance (realRun D data seed hseed hh K hK)
    (realRun_rational D data seed hseed hh K hK)

theorem run_cast : castFractional D.toInstance (run D data seed hseed hh K hK) =
    realRun D data seed hseed hh K hK := rationalize_cast _ _ _

theorem run_feasible : D.toInstance.Feasible (run D data seed hseed hh K hK) :=
  rationalize_feasible _ _ _ (realRun_feasible D data seed hseed hh K hK)

theorem run_accuracy :
    D.toInstance.Feasible (run D data seed hseed hh K hK) ∧
      (lpObjective D.toInstance (run D data seed hseed hh K hK) : ℝ) ≤
        ((1 + 6 * ((1 : ℝ) / K)) * (1 + (1 : ℝ) / K) * (inputFactor : ℝ) ^ 2) *
          realLPValue D.toInstance := by
  refine ⟨run_feasible D data seed hseed hh K hK, ?_⟩
  rw [run, rationalize_objective]
  exact (realRun_accuracy D data seed hseed hh K hK).2

theorem run_onGrid :
    (∀ a, OnGrid (BoundedOriginal.outputDenominator D K)
      ((run D data seed hseed hh K hK).opening a : ℝ)) ∧
    ∀ i p, OnGrid (BoundedOriginal.outputDenominator D K)
      ((run D data seed hseed hh K hK).flow i p : ℝ) := by
  have grid := realRun_onGrid D data seed hseed hh K hK
  rw [← run_cast D data seed hseed hh K hK] at grid
  exact grid

end BuyAtBulkTight.Solver.Sequential.BoundedRawOriginal

#print axioms BuyAtBulkTight.Solver.Sequential.BoundedRawOriginal.run_accuracy
#print axioms BuyAtBulkTight.Solver.Sequential.BoundedRawOriginal.run_onGrid
