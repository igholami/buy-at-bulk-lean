import BuyAtBulkTight.Solver.BoundedRawRounding
import BuyAtBulkTight.Solver.FeasibleSeed

/-!
# Graph-only interface for the bounded raw-input construction

The mathematical construction obtains its own feasible seed from the original
graph's path inventory and reports infeasibility exactly. The fast graph-search
implementation is a separate refinement; this file does not charge an efficient
runtime to enumerating that inventory.
-/

set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.BoundedRawGraphOnly
open BuyAtBulk BuyAtBulk.EdgeOnlyGap BuyAtBulkTight.WordRam

variable (D : GraphData) (data : RawGraphInput D) (hh : 0 < D.requestCount)
  (K : ℕ) (hK : 4 ≤ K)

def run : Option D.toInstance.FractionalSolution :=
  if paths : FeasibleSeed.HasPaths D.toInstance then
    some (BoundedRawOriginal.run D data
      (FeasibleSeed.initialFractional D.toInstance paths)
      (FeasibleSeed.initialFractional_feasible D.toInstance paths) hh K hK)
  else none

theorem run_none_iff : run D data hh K hK = none ↔ ¬∃ f, D.toInstance.Feasible f := by
  rw [← FeasibleSeed.hasPaths_iff_feasible]
  by_cases paths : FeasibleSeed.HasPaths D.toInstance <;> simp [run, paths]

theorem run_accuracy (f : D.toInstance.FractionalSolution)
    (returned : run D data hh K hK = some f) :
    D.toInstance.Feasible f ∧
      (lpObjective D.toInstance f : ℝ) ≤
        ((1 + 6 * ((1 : ℝ) / K)) * (1 + (1 : ℝ) / K) * (inputFactor : ℝ) ^ 2) *
          realLPValue D.toInstance := by
  unfold run at returned
  split_ifs at returned with paths
  · cases Option.some.inj returned
    exact BoundedRawOriginal.run_accuracy D data
      (FeasibleSeed.initialFractional D.toInstance paths)
      (FeasibleSeed.initialFractional_feasible D.toInstance paths) hh K hK

theorem run_onGrid (f : D.toInstance.FractionalSolution)
    (returned : run D data hh K hK = some f) :
    (∀ a, OnGrid (BoundedOriginal.outputDenominator D K) (f.opening a : ℝ)) ∧
      ∀ i p, OnGrid (BoundedOriginal.outputDenominator D K) (f.flow i p : ℝ) := by
  unfold run at returned
  split_ifs at returned with paths
  · cases Option.some.inj returned
    exact BoundedRawOriginal.run_onGrid D data
      (FeasibleSeed.initialFractional D.toInstance paths)
      (FeasibleSeed.initialFractional_feasible D.toInstance paths) hh K hK

end BuyAtBulkTight.Solver.Sequential.BoundedRawGraphOnly

#print axioms BuyAtBulkTight.Solver.Sequential.BoundedRawGraphOnly.run_none_iff
#print axioms BuyAtBulkTight.Solver.Sequential.BoundedRawGraphOnly.run_accuracy
#print axioms BuyAtBulkTight.Solver.Sequential.BoundedRawGraphOnly.run_onGrid
