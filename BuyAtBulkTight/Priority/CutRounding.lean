import BuyAtBulkTight.Priority.CutReverse
import BuyAtBulkTight.Priority.ForestTreeCost

set_option autoImplicit false

/-! Priority forest and tree rounding directly from eligible edge-cut variables. -/

noncomputable section
namespace BuyAtBulkTight.Priority
open BuyAtBulk
open scoped BigOperators

/-- The eligible cut formulation rounds to an actual deadline-feasible
forest, with the same 121H buying factor. -/
theorem edge_cut_priority_forest (D : GraphData)
    (edge_only : ∀ a, ∃ e, D.location a = Sum.inr e)
    (release : Fin D.resourceCount → ℕ) (deadline : Fin D.requestCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) (cuts : EdgeCutFeasible D release deadline opening)
    (hh : 0 < D.requestCount) :
    ∃ routing : D.toInstance.IntegralRouting,
      RoutingEligible D release deadline routing ∧
      (Forest.routeUnion D routing).IsAcyclic ∧
      (D.toInstance.integralBuyingCost routing : ℝ) ≤
        121*Rounding.roundingHeight D.requestCount*(∑ a, D.buying a*opening a : ℚ) := by
  obtain ⟨f,feasible,same,eligible⟩ := edge_cut_lp_implies_path_lp D edge_only release deadline opening cuts
  obtain ⟨routing,_,deadlines,forest,buying⟩ :=
    natural_lp_priority_forest D release deadline f feasible eligible hh
  refine ⟨routing,deadlines,forest,?_⟩
  simpa only [Instance.buyingCost,same] using buying

/-- The common-root cut formulation produces an actual original-graph
tree. Its exact node-and-edge resource cost obeys the 121H bound. -/
theorem edge_cut_priority_tree (D : GraphData)
    (edge_only : ∀ a, ∃ e, D.location a = Sum.inr e)
    (release : Fin D.resourceCount → ℕ) (deadline : Fin D.requestCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) (cuts : EdgeCutFeasible D release deadline opening)
    (hh : 0 < D.requestCount) (root : D.Vertex) (common : ∀ i, D.target i = root) :
    ∃ routing : D.toInstance.IntegralRouting,
      RoutingEligible D release deadline routing ∧
      (Forest.rootTree D routing root).IsTree ∧
      (Forest.rootTree D routing root).spanningCoe = Forest.routeUnion D routing ∧
      Forest.treeResources D routing root = D.toInstance.usedResources routing ∧
      (Forest.treeBuying D routing root : ℝ) ≤
        121*Rounding.roundingHeight D.requestCount*(∑ a, D.buying a*opening a : ℚ) := by
  obtain ⟨f,feasible,same,eligible⟩ := edge_cut_lp_implies_path_lp D edge_only release deadline opening cuts
  obtain ⟨routing,_,deadlines,tree,edges,resources,buying⟩ :=
    natural_lp_priority_tree_cost D release deadline f feasible eligible hh root common
  refine ⟨routing,deadlines,tree,edges,resources,?_⟩
  simpa only [Instance.buyingCost,same] using buying

#print axioms edge_cut_priority_forest
#print axioms edge_cut_priority_tree

end BuyAtBulkTight.Priority
