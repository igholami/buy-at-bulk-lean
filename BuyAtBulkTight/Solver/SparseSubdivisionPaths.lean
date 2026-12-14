import BuyAtBulkTight.Solver.SparseSubdivision

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Exact path equivalence between the original subdivision carrier and its
request-specific sparse induced graph, with identical node incidences. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.SparseSubdivision
open BuyAtBulk SimpleGraph
open scoped BigOperators
local instance sparsePathsDecEq (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance sparsePathsDecRel (D : GraphData) : DecidableRel (NodeReduction.graph D).Adj := Classical.decRel _
local instance sparseCarrierDecEq (D : GraphData) (i : Fin D.requestCount) : DecidableEq (Carrier D i) := Classical.decEq _
local instance sparseCarrierDecRel (D : GraphData) (i : Fin D.requestCount) : DecidableRel (graph D i).Adj := Classical.decRel _
attribute [local instance] Classical.propDecidable

abbrev FullPath (D : GraphData) (i : Fin D.requestCount) :=
  (NodeReduction.graph D).Path (.leaf i false) (.leaf i true)
abbrev SmallPath (D : GraphData) (i : Fin D.requestCount) :=
  (graph D i).Path (source D i) (target D i)

def embedding (D : GraphData) (i : Fin D.requestCount) : graph D i ↪g NodeReduction.graph D :=
  SimpleGraph.Embedding.induce _

def toFull (D : GraphData) (i : Fin D.requestCount) (p : SmallPath D i) : FullPath D i :=
  p.map (embedding D i).toHom (embedding D i).injective

def toSmall (D : GraphData) (i : Fin D.requestCount) (p : FullPath D i) : SmallPath D i := by
  let walk := p.val.induce {v | Retained D i v} (path_retained D i p)
  refine ⟨walk,?_⟩
  apply (Walk.isPath_map_iff_of_injective (f := (embedding D i).toHom)
    (embedding D i).injective).mp
  have equal := Walk.map_induce (G := NodeReduction.graph D) (s := {v | Retained D i v})
    p.val (path_retained D i p)
  change ((p.val.induce {v | Retained D i v} (path_retained D i p)).map
    (SimpleGraph.Embedding.induce _).toHom).IsPath
  rw [equal]
  exact p.property

@[simp] theorem toFull_toSmall (D : GraphData) (i : Fin D.requestCount) (p : FullPath D i) :
    toFull D i (toSmall D i p) = p := by
  apply Subtype.ext
  change ((p.val.induce {v | Retained D i v} (path_retained D i p)).map
    (SimpleGraph.Embedding.induce _).toHom) = p.val
  exact Walk.map_induce (G := NodeReduction.graph D) (s := {v | Retained D i v})
    p.val (path_retained D i p)

@[simp] theorem toSmall_toFull (D : GraphData) (i : Fin D.requestCount) (p : SmallPath D i) :
    toSmall D i (toFull D i p) = p := by
  apply Path.map_injective (f := (embedding D i).toHom) (embedding D i).injective (source D i) (target D i)
  exact toFull_toSmall D i (toFull D i p)

def pathEquiv (D : GraphData) (i : Fin D.requestCount) : FullPath D i ≃ SmallPath D i where
  toFun := toSmall D i
  invFun := toFull D i
  left_inv := toFull_toSmall D i
  right_inv := toSmall_toFull D i

theorem toFull_support (D : GraphData) (i : Fin D.requestCount) (p : SmallPath D i) :
    (toFull D i p).val.support = p.val.support.map Subtype.val :=
  Walk.support_map _ _

theorem toFull_mem (D : GraphData) (i : Fin D.requestCount) (p : SmallPath D i) (v : Carrier D i) :
    v.val ∈ (toFull D i p).val.support ↔ v ∈ p.val.support := by
  rw [toFull_support]
  simp only [List.mem_map]
  constructor
  · rintro ⟨w,hw,equal⟩
    exact (Subtype.ext equal) ▸ hw
  · intro member
    exact ⟨v,member,rfl⟩

theorem toSmall_mem (D : GraphData) (i : Fin D.requestCount) (p : FullPath D i) (v : Carrier D i) :
    v ∈ (toSmall D i p).val.support ↔ v.val ∈ p.val.support := by
  rw [← toFull_mem,toFull_toSmall]

theorem toFull_cost (D : GraphData) (i : Fin D.requestCount) (p : SmallPath D i)
    (cost : NodeReduction.Vertex D → ℝ) :
    graphPathCost (NodeReduction.graph D) cost (toFull D i p) =
      graphPathCost (graph D i) (fun v => cost v.val) p := by
  classical
  simp only [graphPathCost,toFull_support]
  have image_eq : (p.val.support.map Subtype.val).toFinset = p.val.support.toFinset.image Subtype.val := by
    ext v
    simp
  rw [image_eq]
  exact Finset.sum_image (f := cost) (s := p.val.support.toFinset)
    (g := fun v : Carrier D i => v.val) (by intro a _ b _ equal; exact Subtype.ext equal)

theorem toSmall_cost (D : GraphData) (i : Fin D.requestCount) (p : FullPath D i)
    (cost : NodeReduction.Vertex D → ℝ) :
    graphPathCost (graph D i) (fun v => cost v.val) (toSmall D i p) =
      graphPathCost (NodeReduction.graph D) cost p := by
  rw [← toFull_cost,toFull_toSmall]

instance smallPath_nonempty (D : GraphData) (i : Fin D.requestCount) [Nonempty (FullPath D i)] :
    Nonempty (SmallPath D i) := ⟨toSmall D i (Classical.choice inferInstance)⟩

theorem distance_eq (D : GraphData) (i : Fin D.requestCount) [Nonempty (FullPath D i)]
    (cost : NodeReduction.Vertex D → ℝ) :
    graphDistance (graph D i) (source D i) (target D i) (fun v => cost v.val) =
      graphDistance (NodeReduction.graph D) (.leaf i false) (.leaf i true) cost := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro p _
    have bound := graphDistance_le_path (graph D i) (source D i) (target D i)
      (fun v => cost v.val) (toSmall D i p)
    exact bound.trans_eq (toSmall_cost D i p cost)
  · apply Finset.le_inf'
    intro p _
    have bound := graphDistance_le_path (NodeReduction.graph D) (.leaf i false) (.leaf i true)
      cost (toFull D i p)
    exact bound.trans_eq (toFull_cost D i p cost)

end BuyAtBulkTight.Solver.Sequential.SparseSubdivision
