import BuyAtBulkTight.Solver.SparseSubdivisionSize

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! The same sparse carrier works for every commodity subgraph, including
actual deletion of resources in the bounded-cost preprocessing. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.SparseSubdivision.Subgraph
open BuyAtBulk SimpleGraph
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance fullDecEq (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance fullDecRel (D : GraphData) (H : SimpleGraph (NodeReduction.Vertex D)) : DecidableRel H.Adj := Classical.decRel _
local instance smallDecEq (D : GraphData) (i : Fin D.requestCount) : DecidableEq (Carrier D i) := Classical.decEq _

variable (D : GraphData) (i : Fin D.requestCount)
  (H : SimpleGraph (NodeReduction.Vertex D)) (subgraph : H ≤ NodeReduction.graph D)

def graph : SimpleGraph (Carrier D i) := H.induce {v | Retained D i v}
local instance smallDecRel : DecidableRel (graph D i H).Adj := Classical.decRel _
abbrev FullPath := H.Path (.leaf i false) (.leaf i true)
abbrev SmallPath := (graph D i H).Path (source D i) (target D i)

include subgraph in
theorem path_retained (p : FullPath D i H) : ∀ v ∈ p.val.support, Retained D i v := by
  intro v member
  let lifted : SparseSubdivision.FullPath D i := ⟨p.val.mapLe subgraph,p.property.mapLe subgraph⟩
  apply SparseSubdivision.path_retained D i lifted v
  simpa only [lifted,Walk.support_mapLe_eq_support] using member

def embedding : graph D i H ↪g H := SimpleGraph.Embedding.induce _

def toFull (p : SmallPath D i H) : FullPath D i H :=
  p.map (embedding D i H).toHom (embedding D i H).injective

def toSmall (p : FullPath D i H) : SmallPath D i H := by
  let walk := p.val.induce {v | Retained D i v} (path_retained D i H subgraph p)
  refine ⟨walk,?_⟩
  apply (Walk.isPath_map_iff_of_injective (f := (embedding D i H).toHom)
    (embedding D i H).injective).mp
  have equal := Walk.map_induce (G := H) (s := {v | Retained D i v})
    p.val (path_retained D i H subgraph p)
  change ((p.val.induce {v | Retained D i v} (path_retained D i H subgraph p)).map
    (SimpleGraph.Embedding.induce _).toHom).IsPath
  rw [equal]
  exact p.property

@[simp] theorem toFull_toSmall (p : FullPath D i H) :
    toFull D i H (toSmall D i H subgraph p) = p := by
  apply Subtype.ext
  change ((p.val.induce {v | Retained D i v} (path_retained D i H subgraph p)).map
    (SimpleGraph.Embedding.induce _).toHom) = p.val
  exact Walk.map_induce (G := H) (s := {v | Retained D i v})
    p.val (path_retained D i H subgraph p)

@[simp] theorem toSmall_toFull (p : SmallPath D i H) :
    toSmall D i H subgraph (toFull D i H p) = p := by
  apply Path.map_injective (f := (embedding D i H).toHom) (embedding D i H).injective
    (source D i) (target D i)
  exact toFull_toSmall D i H subgraph (toFull D i H p)

def pathEquiv : FullPath D i H ≃ SmallPath D i H where
  toFun := toSmall D i H subgraph
  invFun := toFull D i H
  left_inv := toFull_toSmall D i H subgraph
  right_inv := toSmall_toFull D i H subgraph

theorem toFull_support (p : SmallPath D i H) :
    (toFull D i H p).val.support = p.val.support.map Subtype.val := Walk.support_map _ _

theorem toFull_mem (p : SmallPath D i H) (v : Carrier D i) :
    v.val ∈ (toFull D i H p).val.support ↔ v ∈ p.val.support := by
  rw [toFull_support]
  simp only [List.mem_map]
  constructor
  · rintro ⟨w,hw,equal⟩
    exact (Subtype.ext equal) ▸ hw
  · intro member
    exact ⟨v,member,rfl⟩

theorem toSmall_mem (p : FullPath D i H) (v : Carrier D i) :
    v ∈ (toSmall D i H subgraph p).val.support ↔ v.val ∈ p.val.support := by
  rw [← toFull_mem,toFull_toSmall]

theorem toFull_cost (p : SmallPath D i H) (cost : NodeReduction.Vertex D → ℝ) :
    graphPathCost H cost (toFull D i H p) = graphPathCost (graph D i H) (fun v => cost v.val) p := by
  classical
  simp only [graphPathCost,toFull_support]
  have image_eq : (p.val.support.map Subtype.val).toFinset = p.val.support.toFinset.image Subtype.val := by
    ext v
    simp
  rw [image_eq]
  exact Finset.sum_image (f := cost) (s := p.val.support.toFinset)
    (g := fun v : Carrier D i => v.val) (by intro a _ b _ equal; exact Subtype.ext equal)

theorem toSmall_cost (p : FullPath D i H) (cost : NodeReduction.Vertex D → ℝ) :
    graphPathCost (graph D i H) (fun v => cost v.val) (toSmall D i H subgraph p) =
      graphPathCost H cost p := by
  rw [← toFull_cost,toFull_toSmall]

include subgraph in
theorem smallPath_nonempty [Nonempty (FullPath D i H)] : Nonempty (SmallPath D i H) :=
  ⟨toSmall D i H subgraph (Classical.choice inferInstance)⟩

include subgraph in
theorem distance_eq [Nonempty (FullPath D i H)] [Nonempty (SmallPath D i H)]
    (cost : NodeReduction.Vertex D → ℝ) :
    graphDistance (graph D i H) (source D i) (target D i) (fun v => cost v.val) =
      graphDistance H (.leaf i false) (.leaf i true) cost := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro p _
    have bound := graphDistance_le_path (graph D i H) (source D i) (target D i)
      (fun v => cost v.val) (toSmall D i H subgraph p)
    exact bound.trans_eq (toSmall_cost D i H subgraph p cost)
  · apply Finset.le_inf'
    intro p _
    have bound := graphDistance_le_path H (.leaf i false) (.leaf i true) cost (toFull D i H p)
    exact bound.trans_eq (toFull_cost D i H p cost)

include subgraph in
theorem graph_le : graph D i H ≤ SparseSubdivision.graph D i := fun _ _ h => subgraph h

include subgraph in
theorem dart_card_le : Fintype.card (graph D i H).Dart ≤ 4*D.graph.edgeFinset.card+4 := by
  let embed : (graph D i H).Dart → (SparseSubdivision.graph D i).Dart :=
    fun d => ⟨d.toProd,graph_le D i H subgraph d.adj⟩
  have injective : Function.Injective embed := by
    intro a b equal
    exact Dart.ext _ _ (congrArg (fun d : (SparseSubdivision.graph D i).Dart => d.toProd) equal)
  exact (Fintype.card_le_of_injective embed injective).trans (SparseSubdivision.dart_card_le D i)

end BuyAtBulkTight.Solver.Sequential.SparseSubdivision.Subgraph
