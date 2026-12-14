import BuyAtBulkTight.Solver.PaperOriginalRational

/-! The selected sparse-network solver output has a linear number of paths
per request and exact, positive integer numerators with a common denominator.
These bounds apply to the actual selected positive-branch node flow, not to a
replacement flow postulated to have a small representation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.PaperOriginal
open BuyAtBulk BuyAtBulk.EdgeOnlyGap OriginalParameterBounds
local instance compactSparseDecEq (D : GraphData) :
    DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance compactSparseDecRel (D : GraphData) :
    DecidableRel (NodeReduction.graph D).Adj := Classical.decRel _
attribute [local instance] Classical.propDecidable

variable (D : GraphData) (seed : D.toInstance.FractionalSolution)
  (hseed : D.toInstance.Feasible seed) (hh : 0 < D.requestCount)
  (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1)

theorem positiveNode_sparse (i : Fin D.requestCount) :
    ((positiveNode D seed hseed hh eps heps heps1).flow i).positiveSupport.card ≤
      4*D.graph.edgeFinset.card+5 := by
  letI : ∀ i, Nonempty (GraphBridge.NodePath D i) :=
    GraphBridge.nodePath_nonempty D (castFractional D.toInstance seed)
      ((realLPCast D.toInstance seed).1.mpr hseed)
  obtain ⟨f,minimum,_,_,upper⟩ := GraphBridge.exists_minimum_with_scale D seed hseed hh
  let S := GraphBridge.system D
  exact PaperSparsePreprocessed.run_sparse_of_minimum D
    S.buying S.rental S.buying_nonneg S.rental_nonneg
    (graphSize D) (accuracyReciprocal eps) (GraphBridge.graphSize_positive D hh) hh
    (accuracyReciprocal_ge heps heps1)
    (GraphInitial.lower D seed hseed) (GraphBridge.ofRational D seed hseed) f minimum upper i

def compactNodePaths (i : Fin D.requestCount) : List (ℕ × GraphBridge.NodePath D i) :=
  ((positiveNode D seed hseed hh eps heps heps1).flow i).compactList (outputDenominator D eps)

theorem compactNodePaths_spec (i : Fin D.requestCount) :
    (compactNodePaths D seed hseed hh eps heps heps1 i).length ≤ 4*D.graph.edgeFinset.card+5 ∧
    ((compactNodePaths D seed hseed hh eps heps heps1 i).map Prod.fst).sum =
      outputDenominator D eps ∧
    ∀ entry ∈ compactNodePaths D seed hseed hh eps heps heps1 i,
      0 < entry.1 ∧ entry.1 ≤ outputDenominator D eps ∧
      ((positiveNode D seed hseed hh eps heps heps1).flow i).mass entry.2 =
        (entry.1 : ℝ)/(outputDenominator D eps : ℝ) := by
  have hv : 0 < graphSize D := GraphBridge.graphSize_positive D hh
  have hK : 0 < accuracyReciprocal eps := by
    have := accuracyReciprocal_ge heps heps1
    omega
  have hM : 0 < outputDenominator D eps := denominator_pos hv hh hK
  have grid := (positiveNode_onGrid D seed hseed hh eps heps heps1).1 i
  refine ⟨?_, ?_, ?_⟩
  · rw [compactNodePaths, UnitFlow.compactList_length]
    exact positiveNode_sparse D seed hseed hh eps heps heps1 i
  · exact UnitFlow.compactList_total _ hM grid
  · intro entry member
    exact UnitFlow.compactList_entry _ hM grid entry member

end BuyAtBulkTight.Solver.Sequential.PaperOriginal

#print axioms BuyAtBulkTight.Solver.Sequential.PaperOriginal.positiveNode_sparse
#print axioms BuyAtBulkTight.Solver.Sequential.PaperOriginal.compactNodePaths_spec
