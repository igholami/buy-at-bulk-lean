import BuyAtBulkTight.Solver.BoundedOriginal
import BuyAtBulkTight.WordRam.RawRoundedGraph

/-!
# The bounded solver on the graph produced by the actual raw-input rounding

The rounded graph uses the supplied binary representations, including
unreduced fractions. The selected bounded solver output is transported by
copying its original-graph coordinates. Its comparison is against the
attained real LP of the original, unrounded graph.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.BoundedRawOriginal
open BuyAtBulk BuyAtBulk.EdgeOnlyGap BuyAtBulkTight.WordRam

variable (D : GraphData) (data : RawGraphInput D)
  (seed : D.toInstance.FractionalSolution) (hseed : D.toInstance.Feasible seed)

def roundedSeed : (roundRawGraph D data).toInstance.FractionalSolution :=
  roundRawGraphSolution D data seed

include seed hseed

theorem roundedSeed_feasible :
    (roundRawGraph D data).toInstance.Feasible (roundedSeed D data seed) :=
  (roundRawGraph_feasible D data seed).mpr hseed

/-- Initial input rounding preserves the full real benchmark within its
proved squared coefficient factor. No optimum is an input to the run. -/
theorem realLPValue_bounds :
    realLPValue D.toInstance ≤ realLPValue (roundRawGraph D data).toInstance ∧
      realLPValue (roundRawGraph D data).toInstance ≤
        (inputFactor : ℝ) ^ 2 * realLPValue D.toInstance := by
  obtain ⟨best, bestFeasible, bestMinimum⟩ :=
    NodeReduction.exists_optimal_canonical D seed hseed
  have original := naturalLPScalarOptimum D.toInstance best bestFeasible
    (fun f hf => bestMinimum f hf)
  obtain ⟨roundedBest, roundedFeasible, roundedMinimum⟩ :=
    NodeReduction.exists_optimal_canonical (roundRawGraph D data)
      (roundedSeed D data seed) (roundedSeed_feasible D data seed hseed)
  have rounded := naturalLPScalarOptimum (roundRawGraph D data).toInstance
    roundedBest roundedFeasible (fun f hf => roundedMinimum f hf)
  constructor
  · have feasible := (roundRawGraph_realFeasible D data
      (castFractional (roundRawGraph D data).toInstance roundedBest)).mp rounded.1
    have bound := (roundRawGraph_realObjective_bounds D data _ feasible).1
    calc
      _ = (lpObjective D.toInstance best : ℝ) := original.2.2.2.2
      _ ≤ realLPObjective D.toInstance
          (castFractional (roundRawGraph D data).toInstance roundedBest) :=
        original.2.2.1 _ feasible
      _ ≤ realLPObjective (roundRawGraph D data).toInstance
          (castFractional (roundRawGraph D data).toInstance roundedBest) := bound
      _ = _ := rounded.2.1.trans rounded.2.2.2.2.symm
  · have feasible := (roundRawGraph_realFeasible D data
      (castFractional D.toInstance best)).mpr original.1
    have bound := (roundRawGraph_realObjective_bounds D data _ original.1).2
    calc
      _ = (lpObjective (roundRawGraph D data).toInstance roundedBest : ℝ) :=
        rounded.2.2.2.2
      _ ≤ realLPObjective (roundRawGraph D data).toInstance
          (castFractional D.toInstance best) := rounded.2.2.1 _ feasible
      _ ≤ (inputFactor : ℝ) ^ 2 *
          realLPObjective D.toInstance (castFractional D.toInstance best) := bound
      _ = _ := by rw [original.2.1, original.2.2.2.2]

variable (hh : 0 < D.requestCount) (K : ℕ) (hK : 4 ≤ K)

/-- This is the actual bounded-parameter run on the rounded input graph,
with the same real output coordinates on the original graph. -/
def realRun : RealFractionalSolution D.toInstance :=
  BoundedOriginal.realRun (roundRawGraph D data) (roundedSeed D data seed)
    (roundedSeed_feasible D data seed hseed) hh K hK

theorem realRun_feasible : RealFeasible D.toInstance (realRun D data seed hseed hh K hK) :=
  (roundRawGraph_realFeasible D data _).mp
    (BoundedOriginal.realRun_feasible (roundRawGraph D data) (roundedSeed D data seed)
      (roundedSeed_feasible D data seed hseed) hh K hK)

theorem realRun_accuracy :
    RealFeasible D.toInstance (realRun D data seed hseed hh K hK) ∧
      realLPObjective D.toInstance (realRun D data seed hseed hh K hK) ≤
        ((1 + 6 * ((1 : ℝ) / K)) * (1 + (1 : ℝ) / K) * (inputFactor : ℝ) ^ 2) *
          realLPValue D.toInstance := by
  have feasible := realRun_feasible D data seed hseed hh K hK
  have original := (roundRawGraph_realObjective_bounds D data _ feasible).1
  have runBound := (BoundedOriginal.realRun_accuracy (roundRawGraph D data)
    (roundedSeed D data seed) (roundedSeed_feasible D data seed hseed) hh K hK).2
  have lpBound := (realLPValue_bounds D data seed hseed).2
  refine ⟨feasible, original.trans (runBound.trans ?_)⟩
  calc
    _ ≤ ((1 + 6 * ((1 : ℝ) / K)) * (1 + (1 : ℝ) / K)) *
        ((inputFactor : ℝ) ^ 2 * realLPValue D.toInstance) :=
      mul_le_mul_of_nonneg_left lpBound (by positivity)
    _ = _ := by ring

theorem realRun_onGrid :
    (∀ a, OnGrid (BoundedOriginal.outputDenominator D K)
      ((realRun D data seed hseed hh K hK).1 a)) ∧
    ∀ i p, OnGrid (BoundedOriginal.outputDenominator D K)
      ((realRun D data seed hseed hh K hK).2 i p) := by
  have result := BoundedOriginal.realRun_onGrid (roundRawGraph D data)
    (roundedSeed D data seed) (roundedSeed_feasible D data seed hseed) hh K hK
  exact result

end BuyAtBulkTight.Solver.Sequential.BoundedRawOriginal

#print axioms BuyAtBulkTight.Solver.Sequential.BoundedRawOriginal.realLPValue_bounds
#print axioms BuyAtBulkTight.Solver.Sequential.BoundedRawOriginal.realRun_accuracy
#print axioms BuyAtBulkTight.Solver.Sequential.BoundedRawOriginal.realRun_onGrid
