import BuyAtBulk.Model.NodeReduction.EndpointProjection
import BuyAtBulk.Model.NodeReduction.EndpointEmbedding

set_option autoImplicit false

/-! Projection identities for every original vertex and edge, including
unpriced resources. Support preservation must not omit zero-cost edges. -/

namespace BuyAtBulkTight.Rounding.GraphBridge
open BuyAtBulk BuyAtBulk.NodeReduction SimpleGraph

theorem projectPath_original_mem (D : GraphData) (i : Fin D.requestCount)
    (p : (graph D).Path (.leaf i false) (.leaf i true)) (v : D.Vertex) :
    v ∈ (projectPath D i p).val.support ↔ Vertex.original v ∈ p.val.support := by
  classical
  rcases p with ⟨p,hp⟩
  cases p with
  | @cons _ next _ hfirst tail =>
    have hnext : next = Vertex.original (D.source i) := (leaf_neighbor_iff D i false next).mp hfirst
    subst next
    have hnonnil : ¬ tail.Nil := Walk.not_nil_of_ne (by intro h; cases h)
    have hlast : tail.penultimate = Vertex.original (D.target i) :=
      (leaf_neighbor_iff D i true tail.penultimate).mp (tail.adj_penultimate hnonnil).symm
    let interior := tail.dropLast.copy rfl hlast
    have hsimple : interior.IsPath := by
      apply Walk.IsPath.mk'
      simpa [interior] using hp.of_cons.dropLast.support_nodup
    have hnodes := (compressPath D interior hsimple).property.2.1 v
    change v ∈ (compressPath D interior hsimple).val.support ↔
      Vertex.original v ∈ (Walk.cons hfirst tail).support
    rw [hnodes]
    simp only [interior,Walk.support_copy,Walk.support_cons]
    rw [← tail.support_dropLast_concat hnonnil]
    simp

theorem projectPath_edge_mem (D : GraphData) (i : Fin D.requestCount)
    (p : (graph D).Path (.leaf i false) (.leaf i true)) (e : Sym2 D.Vertex) :
    e ∈ (projectPath D i p).val.edges ↔ Vertex.edge e ∈ p.val.support := by
  classical
  rcases p with ⟨p,hp⟩
  cases p with
  | @cons _ next _ hfirst tail =>
    have hnext : next = Vertex.original (D.source i) := (leaf_neighbor_iff D i false next).mp hfirst
    subst next
    have hnonnil : ¬ tail.Nil := Walk.not_nil_of_ne (by intro h; cases h)
    have hlast : tail.penultimate = Vertex.original (D.target i) :=
      (leaf_neighbor_iff D i true tail.penultimate).mp (tail.adj_penultimate hnonnil).symm
    let interior := tail.dropLast.copy rfl hlast
    have hsimple : interior.IsPath := by
      apply Walk.IsPath.mk'
      simpa [interior] using hp.of_cons.dropLast.support_nodup
    have hedges := (compressPath D interior hsimple).property.2.2 e
    change e ∈ (compressPath D interior hsimple).val.edges ↔
      Vertex.edge e ∈ (Walk.cons hfirst tail).support
    rw [hedges]
    simp only [interior,Walk.support_copy,Walk.support_cons]
    rw [← tail.support_dropLast_concat hnonnil]
    simp

theorem liftPath_original_mem (D : GraphData) (i : Fin D.requestCount)
    (p : D.graph.Path (D.source i) (D.target i)) (v : D.Vertex) :
    Vertex.original v ∈ (liftPath D i p).val.support ↔ v ∈ p.val.support := by
  simp only [liftPath]
  erw [Walk.support_cons,Walk.support_concat]
  simp

theorem liftPath_edge_mem (D : GraphData) (i : Fin D.requestCount)
    (p : D.graph.Path (D.source i) (D.target i)) (e : Sym2 D.Vertex) :
    Vertex.edge e ∈ (liftPath D i p).val.support ↔ e ∈ p.val.edges := by
  simp only [liftPath]
  erw [Walk.support_cons,Walk.support_concat]
  simp

end BuyAtBulkTight.Rounding.GraphBridge
