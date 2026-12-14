import BuyAtBulkTight.Priority.ForestKruskal
import BuyAtBulkTight.Priority.Rounding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
The bought route union and its actual node-and-edge release levels.
An edge's level is the maximum release of the edge resource and its
endpoint node resources; locations absent from the resource list are free.
-/

noncomputable section
namespace BuyAtBulkTight.Priority.Forest
open BuyAtBulk SimpleGraph
open scoped BigOperators

def taggedPathAt (D : GraphData) (q : D.TaggedPath) (i : Fin D.requestCount)
    (same : q.1 = i) : D.graph.Path (D.source i) (D.target i) := same ▸ q.2

theorem taggedPathAt_support (D : GraphData) (q : D.TaggedPath) (i : Fin D.requestCount)
    (same : q.1 = i) : (taggedPathAt D q i same).val.support = q.2.val.support := by
  rcases q with ⟨j,p⟩
  dsimp at same
  subst i
  rfl

theorem taggedPathAt_edges (D : GraphData) (q : D.TaggedPath) (i : Fin D.requestCount)
    (same : q.1 = i) : (taggedPathAt D q i same).val.edges = q.2.val.edges := by
  rcases q with ⟨j,p⟩
  dsimp at same
  subst i
  rfl

def routePath (D : GraphData) (routing : D.toInstance.IntegralRouting)
    (i : Fin D.requestCount) : D.graph.Path (D.source i) (D.target i) :=
  taggedPathAt D (D.decode (routing.path i)) i (by
    classical
    simpa only [GraphData.toInstance, decide_eq_true_eq] using routing.allowed_path i)

theorem routePath_support (D : GraphData) (routing : D.toInstance.IntegralRouting)
    (i : Fin D.requestCount) :
    (routePath D routing i).val.support = (D.decode (routing.path i)).2.val.support :=
  taggedPathAt_support _ _ _ _

theorem routePath_edges (D : GraphData) (routing : D.toInstance.IntegralRouting)
    (i : Fin D.requestCount) :
    (routePath D routing i).val.edges = (D.decode (routing.path i)).2.val.edges :=
  taggedPathAt_edges _ _ _ _

def UsedVertex (D : GraphData) (routing : D.toInstance.IntegralRouting) (v : D.Vertex) : Prop :=
  ∃ i, v ∈ (routePath D routing i).val.support

def routeUnion (D : GraphData) (routing : D.toInstance.IntegralRouting) : SimpleGraph D.Vertex where
  Adj u v := ∃ i, s(u,v) ∈ (routePath D routing i).val.edges
  symm.symm u v h := by
    rcases h with ⟨i,member⟩
    exact ⟨i, by simpa only [Sym2.eq_swap] using member⟩
  loopless.irrefl u h := by
    rcases h with ⟨i,member⟩
    exact D.graph.loopless.irrefl u ((routePath D routing i).val.adj_of_mem_edges member)

theorem routeUnion_le (D : GraphData) (routing : D.toInstance.IntegralRouting) :
    routeUnion D routing ≤ D.graph := by
  intro u v h
  rcases h with ⟨i,member⟩
  exact (routePath D routing i).val.adj_of_mem_edges member

theorem routeUnion_edge (D : GraphData) (routing : D.toInstance.IntegralRouting)
    (e : Sym2 D.Vertex) :
    e ∈ (routeUnion D routing).edgeSet ↔ ∃ i, e ∈ (routePath D routing i).val.edges := by
  exact Sym2.inductionOn e (fun _ _ => Iff.rfl)

theorem usedVertex_of_routeUnion_edge (D : GraphData) (routing : D.toInstance.IntegralRouting)
    (e : Sym2 D.Vertex) (member : e ∈ (routeUnion D routing).edgeSet)
    (v : D.Vertex) (endpoint : v ∈ e) : UsedVertex D routing v := by
  rcases (routeUnion_edge D routing e).mp member with ⟨i,edge⟩
  exact ⟨i, Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨e,edge,endpoint⟩)⟩

def Touches (D : GraphData) (a : Fin D.resourceCount) (e : Sym2 D.Vertex) : Prop :=
  match D.location a with
  | Sum.inl v => v ∈ e
  | Sum.inr f => f = e

def edgeRelease (D : GraphData) (release : Fin D.resourceCount → ℕ) (e : Sym2 D.Vertex) : ℕ := by
  classical
  exact Finset.univ.sup (fun a => if Touches D a e then release a else 0)

theorem release_le_edgeRelease (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (e : Sym2 D.Vertex) (a : Fin D.resourceCount) (touches : Touches D a e) :
    release a ≤ edgeRelease D release e := by
  classical
  have bound := Finset.le_sup (f := fun b => if Touches D b e then release b else 0)
    (Finset.mem_univ a)
  simpa only [edgeRelease, if_pos touches] using bound

theorem edgeRelease_le (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (e : Sym2 D.Vertex) (d : ℕ) (bound : ∀ a, Touches D a e → release a ≤ d) :
    edgeRelease D release e ≤ d := by
  classical
  apply Finset.sup_le
  intro a _
  split_ifs with touches
  · exact bound a touches
  · exact Nat.zero_le _

theorem resource_of_edge (D : GraphData) (p : D.TaggedPath) (a : Fin D.resourceCount)
    (e : Sym2 D.Vertex) (member : e ∈ p.2.val.edges) (touches : Touches D a e) :
    a ∈ D.pathResources p := by
  classical
  simp only [GraphData.pathResources, Finset.mem_filter, Finset.mem_univ, true_and]
  cases location : D.location a with
  | inl v =>
    have endpoint : v ∈ e := by simpa only [Touches,location] using touches
    exact Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨e,member,endpoint⟩)
  | inr f =>
    have same : f = e := by simpa only [Touches,location] using touches
    simpa only [same] using member

theorem edgeRelease_le_of_eligible (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (routing : D.toInstance.IntegralRouting)
    (eligible : RoutingEligible D release deadline routing) (i : Fin D.requestCount)
    (e : Sym2 D.Vertex) (member : e ∈ (routePath D routing i).val.edges) :
    edgeRelease D release e ≤ deadline i := by
  apply edgeRelease_le
  intro a touches
  apply eligible i a
  change a ∈ D.pathResources (D.decode (routing.path i))
  exact resource_of_edge D _ a e (routePath_edges D routing i ▸ member) touches

theorem eligible_union_reachable (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (routing : D.toInstance.IntegralRouting)
    (eligible : RoutingEligible D release deadline routing) (i : Fin D.requestCount) :
    (atLevel (routeUnion D routing) (edgeRelease D release) (deadline i)).Reachable
      (D.source i) (D.target i) := by
  let path := (routePath D routing i).val
  apply (path.transfer _ ?_).reachable
  intro e member
  refine Sym2.inductionOn e (fun u v member => ?_) member
  exact ⟨⟨i,member⟩,edgeRelease_le_of_eligible D release deadline routing eligible i _ member⟩

theorem usedResources_of_vertex (D : GraphData) (routing : D.toInstance.IntegralRouting)
    (v : D.Vertex) (used : UsedVertex D routing v) (a : Fin D.resourceCount)
    (location : D.location a = Sum.inl v) : a ∈ D.toInstance.usedResources routing := by
  classical
  rcases used with ⟨i,member⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ _,?_⟩
  change a ∈ D.pathResources (D.decode (routing.path i))
  simpa only [GraphData.pathResources,Finset.mem_filter,Finset.mem_univ,true_and,location]
    using (routePath_support D routing i ▸ member)

theorem usedResources_of_edge (D : GraphData) (routing : D.toInstance.IntegralRouting)
    (e : Sym2 D.Vertex) (used : e ∈ (routeUnion D routing).edgeSet) (a : Fin D.resourceCount)
    (location : D.location a = Sum.inr e) : a ∈ D.toInstance.usedResources routing := by
  classical
  rcases (routeUnion_edge D routing e).mp used with ⟨i,member⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ _,?_⟩
  change a ∈ D.pathResources (D.decode (routing.path i))
  simpa only [GraphData.pathResources,Finset.mem_filter,Finset.mem_univ,true_and,location]
    using (routePath_edges D routing i ▸ member)

end BuyAtBulkTight.Priority.Forest
