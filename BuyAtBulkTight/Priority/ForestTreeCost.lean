import BuyAtBulkTight.Priority.ForestTheorems

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Exact resource accounting for the actual common-root tree. -/

noncomputable section
namespace BuyAtBulkTight.Priority.Forest
open BuyAtBulk SimpleGraph
open scoped BigOperators

theorem usedResources_iff_location (D : GraphData) (routing : D.toInstance.IntegralRouting)
    (a : Fin D.resourceCount) : a ∈ D.toInstance.usedResources routing ↔
      match D.location a with
      | Sum.inl v => UsedVertex D routing v
      | Sum.inr e => e ∈ (routeUnion D routing).edgeSet := by
  classical
  constructor
  · intro member
    rcases Finset.mem_biUnion.mp member with ⟨i,_,member⟩
    change a ∈ D.pathResources (D.decode (routing.path i)) at member
    simp only [GraphData.pathResources,Finset.mem_filter,Finset.mem_univ,true_and] at member
    cases location : D.location a with
    | inl v =>
      simp only [location] at member ⊢
      exact ⟨i,routePath_support D routing i ▸ member⟩
    | inr e =>
      simp only [location] at member ⊢
      exact (routeUnion_edge D routing e).mpr ⟨i,routePath_edges D routing i ▸ member⟩
  · intro used
    cases location : D.location a with
    | inl v => exact usedResources_of_vertex D routing v (by simpa only [location] using used) a location
    | inr e => exact usedResources_of_edge D routing e (by simpa only [location] using used) a location

/-- After pruning isolated unused vertices, the tree has exactly the same
edges as the used common-root route union. -/
theorem rootTree_spanningCoe (D : GraphData) (routing : D.toInstance.IntegralRouting)
    (root : D.Vertex) (common : ∀ i, D.target i = root) (hh : 0 < D.requestCount) :
    (rootTree D routing root).spanningCoe = routeUnion D routing := by
  ext u v
  change (rootComponent D routing root).toSimpleGraph.spanningCoe.Adj u v ↔ _
  rw [ConnectedComponent.adj_spanningCoe_toSimpleGraph]
  constructor
  · exact And.right
  · intro adjacent
    refine ⟨(rootComponent_mem_iff D routing root common hh u).mpr ?_,adjacent⟩
    exact usedVertex_of_routeUnion_edge D routing s(u,v) adjacent u (by simp)

def treeResources (D : GraphData) (routing : D.toInstance.IntegralRouting)
    (root : D.Vertex) : Finset (Fin D.resourceCount) := by
  classical
  exact Finset.univ.filter fun a => match D.location a with
    | Sum.inl v => v ∈ rootComponent D routing root
    | Sum.inr e => e ∈ (rootTree D routing root).spanningCoe.edgeSet

theorem treeResources_eq_usedResources (D : GraphData) (routing : D.toInstance.IntegralRouting)
    (root : D.Vertex) (common : ∀ i, D.target i = root) (hh : 0 < D.requestCount) :
    treeResources D routing root = D.toInstance.usedResources routing := by
  classical
  ext a
  rw [usedResources_iff_location]
  simp only [treeResources,Finset.mem_filter,Finset.mem_univ,true_and,
    rootTree_spanningCoe D routing root common hh]
  cases location : D.location a with
  | inl v => exact rootComponent_mem_iff D routing root common hh v
  | inr e => exact Iff.rfl

def treeBuying (D : GraphData) (routing : D.toInstance.IntegralRouting) (root : D.Vertex) : ℚ :=
  ∑ a ∈ treeResources D routing root, D.buying a

theorem treeBuying_eq (D : GraphData) (routing : D.toInstance.IntegralRouting)
    (root : D.Vertex) (common : ∀ i, D.target i = root) (hh : 0 < D.requestCount) :
    treeBuying D routing root = D.toInstance.integralBuyingCost routing := by
  unfold treeBuying
  rw [treeResources_eq_usedResources D routing root common hh]
  rfl

end BuyAtBulkTight.Priority.Forest

namespace BuyAtBulkTight.Priority
open BuyAtBulk

/-- A common-root priority tree with the approximation bound stated for
the actual tree's node and edge resources. -/
theorem natural_lp_priority_tree_cost (D : GraphData)
    (release : Fin D.resourceCount → ℕ) (deadline : Fin D.requestCount → ℕ)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (eligible : FractionalEligible D release deadline f) (hh : 0 < D.requestCount)
    (root : D.Vertex) (common : ∀ i, D.target i = root) :
    ∃ routing : D.toInstance.IntegralRouting,
      Rounding.GraphBridge.OriginalSourceSupported D f routing ∧
      RoutingEligible D release deadline routing ∧
      (Forest.rootTree D routing root).IsTree ∧
      (Forest.rootTree D routing root).spanningCoe = Forest.routeUnion D routing ∧
      Forest.treeResources D routing root = D.toInstance.usedResources routing ∧
      (Forest.treeBuying D routing root : ℝ) ≤
        121*Rounding.roundingHeight D.requestCount*D.toInstance.buyingCost f := by
  obtain ⟨routing,supported,deadlines,_,tree,_,buying⟩ :=
    natural_lp_priority_tree D release deadline f hf eligible hh root common
  refine ⟨routing,supported,deadlines,tree,Forest.rootTree_spanningCoe D routing root common hh,
    Forest.treeResources_eq_usedResources D routing root common hh,?_⟩
  simpa only [Forest.treeBuying_eq D routing root common hh] using buying

#print axioms natural_lp_priority_tree_cost

end BuyAtBulkTight.Priority
