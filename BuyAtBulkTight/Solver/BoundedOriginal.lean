import BuyAtBulkTight.Solver.BoundedSparsePreprocessed
import BuyAtBulkTight.Solver.GraphBottleneckScale
import BuyAtBulkTight.Solver.BottleneckGrid
import BuyAtBulkTight.Solver.SequentialGraphBridgeGrid

/-!
# Original-graph output with the bounded-word section's parameters

The exact dyadic bottleneck scale is computed from the graph coefficients.
The same bounded sparse run is projected to the original real natural LP.
The zero branch returns its selected bottleneck paths and is exact.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.BoundedOriginal
open BuyAtBulk BuyAtBulk.EdgeOnlyGap OriginalParameterBounds
local instance (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance (D : GraphData) : DecidableRel (NodeReduction.graph D).Adj := Classical.decRel _
attribute [local instance] Classical.propDecidable
variable (D : GraphData) (seed : D.toInstance.FractionalSolution)
  (hseed : D.toInstance.Feasible seed) (hh : 0 < D.requestCount) (K : ℕ) (hK : 4 ≤ K)

include seed hseed in
private theorem seedPaths : ∀ i, Nonempty (GraphBridge.NodePath D i) :=
  GraphBridge.nodePath_nonempty D (castFractional D.toInstance seed)
    ((realLPCast D.toInstance seed).1.mpr hseed)

def outputDenominator : ℕ :=
  boundedDenominator (graphSize D) D.requestCount (GraphBridge.boundedAspect D) K

include hh hK in
theorem outputDenominator_pos : 0 < outputDenominator D K :=
  boundedDenominator_pos (GraphBridge.graphSize_positive D hh) hh
    (GraphBridge.boundedAspect_positive D hh) (by omega)

def positiveNode : (GraphBridge.system D).FractionalRouting := by
  letI := seedPaths D seed hseed
  let S := GraphBridge.system D
  exact BoundedSparsePreprocessed.run D S.buying S.rental S.buying_nonneg S.rental_nonneg
    (graphSize D) (GraphBridge.boundedAspect D) K
    (GraphBridge.graphSize_positive D hh) hh (GraphBridge.boundedAspect_positive D hh) hK
    (GraphBridge.bottleneckScale D seed hseed hh : ℝ) (GraphBridge.ofRational D seed hseed)

theorem positiveNode_accuracy (positive : 0 < GraphBridge.bottleneckScale D seed hseed hh) :
    (positiveNode D seed hseed hh K hK).cost ≤
      ((1 + 6 * ((1 : ℝ) / K)) * (1 + (1 : ℝ) / K)) * realLPValue D.toInstance := by
  letI := seedPaths D seed hseed
  obtain ⟨f, minimum, value, _, _⟩ := GraphBridge.exists_minimum_with_scale D seed hseed hh
  have scale := GraphBridge.bottleneckScale_realLP D seed hseed hh
  rw [← value] at scale
  let S := GraphBridge.system D
  have result := BoundedSparsePreprocessed.run_approximation D
    S.buying S.rental S.buying_nonneg S.rental_nonneg
    (graphSize D) (GraphBridge.boundedAspect D) K
    (GraphBridge.graphSize_positive D hh) hh (GraphBridge.boundedAspect_positive D hh) hK
    (GraphBridge.bottleneckScale D seed hseed hh : ℝ)
    (GraphBridge.costSupport D) (by exact_mod_cast positive)
    (GraphBridge.ofRational D seed hseed) f minimum scale.1 scale.2
  change (positiveNode D seed hseed hh K hK).cost ≤
    ((1 + 6 * ((1 : ℝ) / K)) * (1 + (1 : ℝ) / K)) * f.cost at result
  rw [value] at result
  exact result

theorem positiveNode_onGrid :
    ResourceSystem.FractionalRouting.OnGrid (GraphBridge.system D) (outputDenominator D K)
      (positiveNode D seed hseed hh K hK) := by
  letI := seedPaths D seed hseed
  obtain ⟨f, minimum, value, _, _⟩ := GraphBridge.exists_minimum_with_scale D seed hseed hh
  have scale := (GraphBridge.bottleneckScale_realLP D seed hseed hh).2
  rw [← value] at scale
  let S := GraphBridge.system D
  exact BoundedSparsePreprocessed.run_onGrid_of_minimum D
    S.buying S.rental S.buying_nonneg S.rental_nonneg
    (graphSize D) (GraphBridge.boundedAspect D) K
    (GraphBridge.graphSize_positive D hh) hh (GraphBridge.boundedAspect_positive D hh) hK
    (GraphBridge.bottleneckScale D seed hseed hh : ℝ)
    (GraphBridge.ofRational D seed hseed) f minimum scale

theorem positiveNode_sparse (i : Fin D.requestCount) :
    ((positiveNode D seed hseed hh K hK).flow i).positiveSupport.card ≤
      4 * D.graph.edgeFinset.card + 5 := by
  letI := seedPaths D seed hseed
  obtain ⟨f, minimum, value, _, _⟩ := GraphBridge.exists_minimum_with_scale D seed hseed hh
  have scale := (GraphBridge.bottleneckScale_realLP D seed hseed hh).2
  rw [← value] at scale
  let S := GraphBridge.system D
  exact BoundedSparsePreprocessed.run_sparse_of_minimum D
    S.buying S.rental S.buying_nonneg S.rental_nonneg
    (graphSize D) (GraphBridge.boundedAspect D) K
    (GraphBridge.graphSize_positive D hh) hh (GraphBridge.boundedAspect_positive D hh) hK
    (GraphBridge.bottleneckScale D seed hseed hh : ℝ)
    (GraphBridge.ofRational D seed hseed) f minimum scale i

def realRun : RealFractionalSolution D.toInstance :=
  if GraphBridge.bottleneckScale D seed hseed hh = 0 then
    GraphBridge.bottleneckInitial D seed hseed hh
  else GraphBridge.toReal D (positiveNode D seed hseed hh K hK)

theorem realRun_feasible : RealFeasible D.toInstance (realRun D seed hseed hh K hK) := by
  unfold realRun
  split_ifs
  · exact GraphBridge.bottleneckInitial_feasible D seed hseed hh
  · exact GraphBridge.toReal_feasible D _

theorem realRun_onGrid :
    (∀ a, OnGrid (outputDenominator D K) ((realRun D seed hseed hh K hK).1 a)) ∧
      ∀ i p, OnGrid (outputDenominator D K) ((realRun D seed hseed hh K hK).2 i p) := by
  letI := seedPaths D seed hseed
  unfold realRun
  split_ifs
  · apply GraphBridge.toReal_onGrid
    exact (GraphBridge.system D).bottleneckRouting_onGrid _ (outputDenominator_pos D hh K hK) hh
  · exact GraphBridge.toReal_onGrid D _ _ (positiveNode_onGrid D seed hseed hh K hK)

theorem realRun_accuracy :
    RealFeasible D.toInstance (realRun D seed hseed hh K hK) ∧
      realLPObjective D.toInstance (realRun D seed hseed hh K hK) ≤
        ((1 + 6 * ((1 : ℝ) / K)) * (1 + (1 : ℝ) / K)) * realLPValue D.toInstance := by
  refine ⟨realRun_feasible D seed hseed hh K hK, ?_⟩
  unfold realRun
  split_ifs with zero
  · have bound := GraphBridge.bottleneckInitial_bound D seed hseed hh
    have value := (GraphBridge.bottleneckScale_zero_iff_realLP_zero D seed hseed hh).mp zero
    rw [zero, Rat.cast_zero, mul_zero] at bound
    simpa only [value, mul_zero] using bound
  · rw [GraphBridge.toReal_cost]
    exact positiveNode_accuracy D seed hseed hh K hK
      (lt_of_le_of_ne (GraphBridge.bottleneckScale_nonneg D seed hseed hh) (Ne.symm zero))

end BuyAtBulkTight.Solver.Sequential.BoundedOriginal

#print axioms BuyAtBulkTight.Solver.Sequential.BoundedOriginal.realRun_accuracy
#print axioms BuyAtBulkTight.Solver.Sequential.BoundedOriginal.realRun_onGrid
