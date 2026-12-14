import BuyAtBulkTight.Priority.ForestResources

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
Routing every request through the release-preserving forest of the actual
bought union. Endpoint node resources are included even for a zero-edge
path. Both vertices and edges stay in the original route union, and the
set of purchased resources can only decrease.
-/

noncomputable section
namespace BuyAtBulkTight.Priority.Forest
open BuyAtBulk SimpleGraph
open scoped BigOperators

def boughtForest (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (routing : D.toInstance.IntegralRouting) : SimpleGraph D.Vertex :=
  kruskalForest (routeUnion D routing) (edgeRelease D release)

theorem boughtForest_le (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (routing : D.toInstance.IntegralRouting) : boughtForest D release routing ≤ routeUnion D routing :=
  kruskalForest_le _ _

theorem boughtForest_le_graph (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (routing : D.toInstance.IntegralRouting) : boughtForest D release routing ≤ D.graph :=
  (boughtForest_le D release routing).trans (routeUnion_le D routing)

theorem boughtForest_acyclic (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (routing : D.toInstance.IntegralRouting) : (boughtForest D release routing).IsAcyclic :=
  kruskalForest_acyclic _ _

theorem boughtForest_preserves_deadlines (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (routing : D.toInstance.IntegralRouting) (d : ℕ) :
    (atLevel (boughtForest D release routing) (edgeRelease D release) d).Reachable =
      (atLevel (routeUnion D routing) (edgeRelease D release) d).Reachable :=
  kruskalForest_atLevel_reachable _ _ _

def thresholdPath (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (routing : D.toInstance.IntegralRouting)
    (eligible : RoutingEligible D release deadline routing) (i : Fin D.requestCount) :
    (atLevel (boughtForest D release routing) (edgeRelease D release) (deadline i)).Path
      (D.source i) (D.target i) := by
  classical
  have reachable :
      (atLevel (boughtForest D release routing) (edgeRelease D release) (deadline i)).Reachable
        (D.source i) (D.target i) := by
    rw [boughtForest_preserves_deadlines]
    exact eligible_union_reachable D release deadline routing eligible i
  exact (Classical.choice reachable).toPath

def outputPath (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (routing : D.toInstance.IntegralRouting)
    (eligible : RoutingEligible D release deadline routing) (i : Fin D.requestCount) :
    D.graph.Path (D.source i) (D.target i) :=
  let q := thresholdPath D release deadline routing eligible i
  let sub := (atLevel_le _ _ _).trans (boughtForest_le_graph D release routing)
  ⟨q.val.mapLe sub, q.property.mapLe sub⟩

theorem outputPath_edge (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (routing : D.toInstance.IntegralRouting)
    (eligible : RoutingEligible D release deadline routing) (i : Fin D.requestCount)
    (e : Sym2 D.Vertex) (member : e ∈ (outputPath D release deadline routing eligible i).val.edges) :
    e ∈ (boughtForest D release routing).edgeSet ∧ edgeRelease D release e ≤ deadline i := by
  simp only [outputPath,Walk.edges_mapLe_eq_edges] at member
  exact Sym2.inductionOn e
    (fun _ _ member => (thresholdPath D release deadline routing eligible i).val.adj_of_mem_edges member)
    member

theorem outputPath_usedVertex (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (routing : D.toInstance.IntegralRouting)
    (eligible : RoutingEligible D release deadline routing) (i : Fin D.requestCount)
    (v : D.Vertex) (member : v ∈ (outputPath D release deadline routing eligible i).val.support) :
    UsedVertex D routing v := by
  rcases Walk.mem_support_iff_exists_mem_edges.mp member with terminal | ⟨e,edge,endpoint⟩
  · subst v
    exact ⟨i,(routePath D routing i).val.end_mem_support⟩
  · exact usedVertex_of_routeUnion_edge D routing e
      (SimpleGraph.edgeSet_mono (boughtForest_le D release routing)
        (outputPath_edge D release deadline routing eligible i e edge).1) v endpoint

def extractedRouting (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (routing : D.toInstance.IntegralRouting)
    (eligible : RoutingEligible D release deadline routing) : D.toInstance.IntegralRouting where
  path i := D.encode i (outputPath D release deadline routing eligible i)
  allowed_path i := D.allowed_encode i _

theorem extractedRouting_decode (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (routing : D.toInstance.IntegralRouting)
    (eligible : RoutingEligible D release deadline routing) (i : Fin D.requestCount) :
    D.decode ((extractedRouting D release deadline routing eligible).path i) =
      ⟨i,outputPath D release deadline routing eligible i⟩ := D.decode_encode _ _

theorem extractedRouting_eligible (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (routing : D.toInstance.IntegralRouting)
    (eligible : RoutingEligible D release deadline routing) :
    RoutingEligible D release deadline (extractedRouting D release deadline routing eligible) := by
  classical
  intro i a member
  change a ∈ D.pathResources (D.decode ((extractedRouting D release deadline routing eligible).path i))
    at member
  rw [extractedRouting_decode] at member
  simp only [GraphData.pathResources,Finset.mem_filter,Finset.mem_univ,true_and] at member
  cases location : D.location a with
  | inl v =>
    simp only [location] at member
    rcases Walk.mem_support_iff_exists_mem_edges.mp member with terminal | ⟨e,edge,endpoint⟩
    · subst v
      apply eligible i a
      change a ∈ D.pathResources (D.decode (routing.path i))
      simp only [GraphData.pathResources,Finset.mem_filter,Finset.mem_univ,true_and,location]
      rw [← routePath_support]
      exact (routePath D routing i).val.end_mem_support
    · exact (release_le_edgeRelease D release e a (by
        simpa only [Touches,location] using endpoint)).trans
          (outputPath_edge D release deadline routing eligible i e edge).2
  | inr e =>
    simp only [location] at member
    exact (release_le_edgeRelease D release e a (by simp only [Touches,location])).trans
      (outputPath_edge D release deadline routing eligible i e member).2

theorem extractedRouting_resources (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (routing : D.toInstance.IntegralRouting)
    (eligible : RoutingEligible D release deadline routing) :
    D.toInstance.usedResources (extractedRouting D release deadline routing eligible) ⊆
      D.toInstance.usedResources routing := by
  classical
  intro a member
  rcases Finset.mem_biUnion.mp member with ⟨i,_,member⟩
  change a ∈ D.pathResources (D.decode ((extractedRouting D release deadline routing eligible).path i))
    at member
  rw [extractedRouting_decode] at member
  simp only [GraphData.pathResources,Finset.mem_filter,Finset.mem_univ,true_and] at member
  cases location : D.location a with
  | inl v =>
    simp only [location] at member
    exact usedResources_of_vertex D routing v
      (outputPath_usedVertex D release deadline routing eligible i v member) a location
  | inr e =>
    simp only [location] at member
    exact usedResources_of_edge D routing e
      (SimpleGraph.edgeSet_mono (boughtForest_le D release routing)
        (outputPath_edge D release deadline routing eligible i e member).1) a location

theorem extractedRouting_buying (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (routing : D.toInstance.IntegralRouting)
    (eligible : RoutingEligible D release deadline routing) :
    D.toInstance.integralBuyingCost (extractedRouting D release deadline routing eligible) ≤
      D.toInstance.integralBuyingCost routing := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (extractedRouting_resources D release deadline routing eligible)
  intro a _ _
  exact D.buying_nonneg a

theorem extractedRouting_union_le (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (routing : D.toInstance.IntegralRouting)
    (eligible : RoutingEligible D release deadline routing) :
    routeUnion D (extractedRouting D release deadline routing eligible) ≤ boughtForest D release routing := by
  intro u v adjacent
  rcases adjacent with ⟨i,member⟩
  rw [routePath_edges,extractedRouting_decode] at member
  exact (outputPath_edge D release deadline routing eligible i _ member).1

theorem extractedRouting_acyclic (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (routing : D.toInstance.IntegralRouting)
    (eligible : RoutingEligible D release deadline routing) :
    (routeUnion D (extractedRouting D release deadline routing eligible)).IsAcyclic :=
  (boughtForest_acyclic D release routing).anti
    (extractedRouting_union_le D release deadline routing eligible)

theorem extractedRouting_supported (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (routing : D.toInstance.IntegralRouting)
    (eligible : RoutingEligible D release deadline routing)
    (f : D.toInstance.FractionalSolution)
    (supported : Rounding.GraphBridge.OriginalSourceSupported D f routing) :
    Rounding.GraphBridge.OriginalSourceSupported D f
      (extractedRouting D release deadline routing eligible) := by
  constructor
  · intro i v member
    rw [extractedRouting_decode] at member
    rcases outputPath_usedVertex D release deadline routing eligible i v member with ⟨j,old⟩
    exact supported.1 j v (routePath_support D routing j ▸ old)
  · intro i e member
    rw [extractedRouting_decode] at member
    have bought := SimpleGraph.edgeSet_mono (boughtForest_le D release routing)
      (outputPath_edge D release deadline routing eligible i e member).1
    rcases (routeUnion_edge D routing e).mp bought with ⟨j,old⟩
    exact supported.2 j e (routePath_edges D routing j ▸ old)

#print axioms extractedRouting_eligible
#print axioms extractedRouting_buying
#print axioms extractedRouting_acyclic
#print axioms extractedRouting_supported

end BuyAtBulkTight.Priority.Forest
