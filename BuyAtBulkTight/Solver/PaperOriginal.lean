import BuyAtBulkTight.Solver.PaperSparsePreprocessed
import BuyAtBulkTight.Solver.GraphCostSupport
import BuyAtBulkTight.Solver.SequentialGraphBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! The sequential flow solver using sparse request-specific subproblem networks.
Its finite run uses the original n+m resource bound, the paper binary-log
horizon, preprocessing, integer flow subproblems and cost recovery.
The real LP optimum occurs only in the correctness proof. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.PaperOriginal
open BuyAtBulk BuyAtBulk.EdgeOnlyGap OriginalParameterBounds
local instance sequentialOriginalDecEq (D : GraphData) :
    DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance sequentialOriginalDecRel (D : GraphData) :
    DecidableRel (NodeReduction.graph D).Adj := Classical.decRel _
attribute [local instance] Classical.propDecidable

variable (D : GraphData) (seed : D.toInstance.FractionalSolution)
  (hseed : D.toInstance.Feasible seed) (hh : 0 < D.requestCount)
  (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1)

def positiveNode : (GraphBridge.system D).FractionalRouting := by
  letI : ∀ i, Nonempty (GraphBridge.NodePath D i) :=
    GraphBridge.nodePath_nonempty D (castFractional D.toInstance seed)
      ((realLPCast D.toInstance seed).1.mpr hseed)
  let S := GraphBridge.system D
  exact PaperSparsePreprocessed.run D
    S.buying S.rental S.buying_nonneg S.rental_nonneg
    (graphSize D) (accuracyReciprocal eps) (GraphBridge.graphSize_positive D hh) hh
    (accuracyReciprocal_ge heps heps1)
    (GraphInitial.lower D seed hseed) (GraphBridge.ofRational D seed hseed)

theorem positiveNode_accuracy (hL : 0 < GraphInitial.lower D seed hseed) :
    (positiveNode D seed hseed hh eps heps heps1).cost ≤
      (1+eps)*realLPValue D.toInstance := by
  letI : ∀ i, Nonempty (GraphBridge.NodePath D i) :=
    GraphBridge.nodePath_nonempty D (castFractional D.toInstance seed)
      ((realLPCast D.toInstance seed).1.mpr hseed)
  obtain ⟨f,minimum,value,lower,upper⟩ := GraphBridge.exists_minimum_with_scale D seed hseed hh
  let S := GraphBridge.system D
  have result := PaperSparsePreprocessed.run_approximation D
    S.buying S.rental S.buying_nonneg S.rental_nonneg
    (graphSize D) (accuracyReciprocal eps) (GraphBridge.costSupport D)
    (GraphBridge.graphSize_positive D hh) hh (accuracyReciprocal_ge heps heps1)
    hL (accuracyReciprocal_accuracy heps heps1)
    (GraphBridge.ofRational D seed hseed) f minimum lower upper
  change (positiveNode D seed hseed hh eps heps heps1).cost ≤ (1+eps)*f.cost at result
  rw [value] at result
  exact result

def realRun : RealFractionalSolution D.toInstance :=
  if GraphInitial.lower D seed hseed = 0 then
    castFractional D.toInstance (GraphInitial.initialFractional D seed hseed)
  else GraphBridge.toReal D (positiveNode D seed hseed hh eps heps heps1)

theorem realRun_feasible : RealFeasible D.toInstance (realRun D seed hseed hh eps heps heps1) := by
  unfold realRun
  split_ifs
  · exact (realLPCast D.toInstance _).1.mpr (GraphInitial.initialFractional_feasible D seed hseed)
  · exact GraphBridge.toReal_feasible D _

/-- Original-model feasibility and fractional accuracy, with neither an
optimizer nor a min-cost-flow oracle supplied as an assumption. -/
theorem realRun_accuracy :
    RealFeasible D.toInstance (realRun D seed hseed hh eps heps heps1) ∧
      realLPObjective D.toInstance (realRun D seed hseed hh eps heps heps1) ≤
        (1+eps)*realLPValue D.toInstance := by
  refine ⟨realRun_feasible D seed hseed hh eps heps heps1,?_⟩
  unfold realRun
  split_ifs with hz
  · rw [(realLPCast D.toInstance _).2,
      GraphInitial.zero_initial D seed hseed hh hz,GraphBridge.zero_value D seed hseed hh hz]
    norm_num
  · rw [GraphBridge.toReal_cost]
    exact positiveNode_accuracy D seed hseed hh eps heps heps1
      (lt_of_le_of_ne (GraphInitial.lower_nonneg D seed hseed) (Ne.symm hz))

end BuyAtBulkTight.Solver.Sequential.PaperOriginal

#print axioms BuyAtBulkTight.Solver.Sequential.PaperOriginal.positiveNode_accuracy
#print axioms BuyAtBulkTight.Solver.Sequential.PaperOriginal.realRun_accuracy
