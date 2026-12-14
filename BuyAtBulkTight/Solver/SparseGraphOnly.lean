import BuyAtBulkTight.Solver.SparseOriginalRounding
import BuyAtBulkTight.Solver.FeasibleSeed

/-! The graph instance alone determines the solver's feasibility seed.
The named option-valued construction reports infeasibility exactly and gives
the proved fractional accuracy when it returns. The efficient graph-search,
sparse arithmetic and min-cost-flow runtime refinements remain separate. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.SparseGraphOnly
open BuyAtBulk BuyAtBulk.EdgeOnlyGap

variable (D : GraphData) (hh : 0 < D.requestCount)
  (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1)

def run : Option D.toInstance.FractionalSolution :=
  if paths : FeasibleSeed.HasPaths D.toInstance then
    some (SparseOriginal.run D (FeasibleSeed.initialFractional D.toInstance paths)
      (FeasibleSeed.initialFractional_feasible D.toInstance paths) hh eps heps heps1)
  else none

theorem run_none_iff : run D hh eps heps heps1 = none ↔ ¬∃ f, D.toInstance.Feasible f := by
  rw [← FeasibleSeed.hasPaths_iff_feasible]
  by_cases paths : FeasibleSeed.HasPaths D.toInstance <;> simp [run, paths]

theorem run_accuracy (f : D.toInstance.FractionalSolution)
    (returned : run D hh eps heps heps1 = some f) :
    D.toInstance.Feasible f ∧
      (lpObjective D.toInstance f : ℝ) ≤ (1+eps)*realLPValue D.toInstance := by
  unfold run at returned
  split_ifs at returned with paths
  · cases Option.some.inj returned
    exact SparseOriginal.run_accuracy D (FeasibleSeed.initialFractional D.toInstance paths)
      (FeasibleSeed.initialFractional_feasible D.toInstance paths) hh eps heps heps1

end BuyAtBulkTight.Solver.Sequential.SparseGraphOnly

#print axioms BuyAtBulkTight.Solver.Sequential.SparseGraphOnly.run_none_iff
#print axioms BuyAtBulkTight.Solver.Sequential.SparseGraphOnly.run_accuracy
