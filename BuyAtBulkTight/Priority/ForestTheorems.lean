import BuyAtBulkTight.Priority.ForestRouting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
Original-graph priority forest and rooted-tree theorems. The forest is
the union of the recovered eligible paths. With a common target, its
root component consists exactly of the used vertices and is a tree.
Thus pruning does not buy additional resources or lose any deadline.
-/

noncomputable section
namespace BuyAtBulkTight.Priority.Forest
open BuyAtBulk SimpleGraph

def unionWalk (D : GraphData) (routing : D.toInstance.IntegralRouting) (i : Fin D.requestCount) :
    (routeUnion D routing).Walk (D.source i) (D.target i) :=
  (routePath D routing i).val.transfer (routeUnion D routing)
    (fun e member => (routeUnion_edge D routing e).mpr ⟨i,member⟩)

theorem unionWalk_support (D : GraphData) (routing : D.toInstance.IntegralRouting)
    (i : Fin D.requestCount) :
    (unionWalk D routing i).support = (routePath D routing i).val.support := by
  simp only [unionWalk,Walk.support_transfer]

def rootComponent (D : GraphData) (routing : D.toInstance.IntegralRouting) (root : D.Vertex) :
    (routeUnion D routing).ConnectedComponent := (routeUnion D routing).connectedComponentMk root

def rootTree (D : GraphData) (routing : D.toInstance.IntegralRouting) (root : D.Vertex) :=
  (rootComponent D routing root).toSimpleGraph

theorem root_used (D : GraphData) (routing : D.toInstance.IntegralRouting) (root : D.Vertex)
    (common : ∀ i, D.target i = root) (hh : 0 < D.requestCount) : UsedVertex D routing root := by
  let i : Fin D.requestCount := ⟨0,hh⟩
  refine ⟨i,?_⟩
  rw [← common i]
  exact (routePath D routing i).val.end_mem_support

/-- The common-root route union has no unused vertex in its root component,
including the degenerate case in which every request is a zero-edge path. -/
theorem rootComponent_mem_iff (D : GraphData) (routing : D.toInstance.IntegralRouting)
    (root : D.Vertex) (common : ∀ i, D.target i = root) (hh : 0 < D.requestCount)
    (v : D.Vertex) : v ∈ rootComponent D routing root ↔ UsedVertex D routing v := by
  classical
  constructor
  · intro member
    have connected : (routeUnion D routing).Reachable v root :=
      ConnectedComponent.exact member
    rcases connected with ⟨walk⟩
    rcases Walk.mem_support_iff_exists_mem_edges.mp walk.start_mem_support with
      terminal | ⟨e,edge,endpoint⟩
    · subst v
      exact root_used D routing root common hh
    · exact usedVertex_of_routeUnion_edge D routing e (walk.edges_subset_edgeSet edge) v endpoint
  · rintro ⟨i,member⟩
    have member' : v ∈ (unionWalk D routing i).support := by
      rw [unionWalk_support]
      exact member
    have connected := ((unionWalk D routing i).dropUntil v member').reachable
    rw [common i] at connected
    exact ConnectedComponent.sound connected

theorem rootTree_isTree (D : GraphData) (routing : D.toInstance.IntegralRouting)
    (acyclic : (routeUnion D routing).IsAcyclic) (root : D.Vertex) :
    (rootTree D routing root).IsTree :=
  acyclic.isTree_connectedComponent (rootComponent D routing root)

/-- The rooted tree is an actual injectively represented subgraph of the
original graph, with exactly the retained route vertices. -/
def rootTreeHom (D : GraphData) (routing : D.toInstance.IntegralRouting) (root : D.Vertex) :
    rootTree D routing root →g D.graph :=
  (SimpleGraph.Hom.ofLE (routeUnion_le D routing)).comp
    (rootComponent D routing root).toSimpleGraph_hom

theorem rootTreeHom_injective (D : GraphData) (routing : D.toInstance.IntegralRouting)
    (root : D.Vertex) : Function.Injective (rootTreeHom D routing root) := by
  intro u v same
  exact Subtype.ext same

end BuyAtBulkTight.Priority.Forest

namespace BuyAtBulkTight.Priority
open BuyAtBulk

/-- The priority rounder followed by the actual release-preserving forest
extraction. Buying does not increase; all original deadlines and source
support are preserved, including node resources and endpoint resources. -/
theorem natural_lp_priority_forest (D : GraphData)
    (release : Fin D.resourceCount → ℕ) (deadline : Fin D.requestCount → ℕ)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (eligible : FractionalEligible D release deadline f) (hh : 0 < D.requestCount) :
    ∃ routing : D.toInstance.IntegralRouting,
      Rounding.GraphBridge.OriginalSourceSupported D f routing ∧
      RoutingEligible D release deadline routing ∧
      (Forest.routeUnion D routing).IsAcyclic ∧
      (D.toInstance.integralBuyingCost routing : ℝ) ≤
        121*Rounding.roundingHeight D.requestCount*D.toInstance.buyingCost f := by
  obtain ⟨routing,supported,deadlines,buying⟩ :=
    natural_lp_priority_rounding D release deadline f hf eligible hh
  refine ⟨Forest.extractedRouting D release deadline routing deadlines,
    Forest.extractedRouting_supported D release deadline routing deadlines f supported,
    Forest.extractedRouting_eligible D release deadline routing deadlines,
    Forest.extractedRouting_acyclic D release deadline routing deadlines,?_⟩
  have monotone : (D.toInstance.integralBuyingCost
      (Forest.extractedRouting D release deadline routing deadlines) : ℝ) ≤
      D.toInstance.integralBuyingCost routing := by
    exact_mod_cast Forest.extractedRouting_buying D release deadline routing deadlines
  exact monotone.trans buying

/-- With a common target, the used forest is a single actual tree after
discarding unused isolated vertices. Its paths satisfy every deadline. -/
theorem natural_lp_priority_tree (D : GraphData)
    (release : Fin D.resourceCount → ℕ) (deadline : Fin D.requestCount → ℕ)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (eligible : FractionalEligible D release deadline f) (hh : 0 < D.requestCount)
    (root : D.Vertex) (common : ∀ i, D.target i = root) :
    ∃ routing : D.toInstance.IntegralRouting,
      Rounding.GraphBridge.OriginalSourceSupported D f routing ∧
      RoutingEligible D release deadline routing ∧
      (Forest.routeUnion D routing).IsAcyclic ∧
      (Forest.rootTree D routing root).IsTree ∧
      (∀ v, v ∈ Forest.rootComponent D routing root ↔ Forest.UsedVertex D routing v) ∧
      (D.toInstance.integralBuyingCost routing : ℝ) ≤
        121*Rounding.roundingHeight D.requestCount*D.toInstance.buyingCost f := by
  obtain ⟨routing,supported,deadlines,acyclic,buying⟩ :=
    natural_lp_priority_forest D release deadline f hf eligible hh
  exact ⟨routing,supported,deadlines,acyclic,Forest.rootTree_isTree D routing acyclic root,
    Forest.rootComponent_mem_iff D routing root common hh,buying⟩

#print axioms natural_lp_priority_forest
#print axioms natural_lp_priority_tree

end BuyAtBulkTight.Priority
