import BuyAtBulkTight.Solver.SparseSubdivisionPaths

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! A concrete incidence inventory bounds the sparse carrier's arcs linearly
in the original graph edge count. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.SparseSubdivision
open BuyAtBulk SimpleGraph
local instance sparseSizeFullDecEq (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance sparseSizeOldDecEq (D : GraphData) : DecidableEq D.Vertex := Classical.decEq _
local instance sparseSizeOldDecRel (D : GraphData) : DecidableRel D.graph.Adj := Classical.decRel _
local instance sparseSizeSmallDecEq (D : GraphData) (i : Fin D.requestCount) : DecidableEq (Carrier D i) := Classical.decEq _
local instance sparseSizeSmallDecRel (D : GraphData) (i : Fin D.requestCount) : DecidableRel (graph D i).Adj := Classical.decRel _
attribute [local instance] Classical.propDecidable

def edgeIncidence (D : GraphData) (i : Fin D.requestCount) (d : D.graph.Dart) : (graph D i).Dart :=
  ⟨(⟨.original d.fst,trivial⟩,⟨.edge d.edge,d.edge_mem⟩),
    ⟨d.edge_mem,Sym2.mem_mk_left _ _⟩⟩

def leafIncidence (D : GraphData) (i : Fin D.requestCount) (side : Bool) : (graph D i).Dart :=
  ⟨(⟨.original (NodeReduction.endpoint D i side),trivial⟩,⟨.leaf i side,rfl⟩),rfl⟩

def incidenceMap (D : GraphData) (i : Fin D.requestCount) :
    (D.graph.Dart × Bool) ⊕ (Bool × Bool) → (graph D i).Dart
  | .inl (d,reverse) => if reverse then (edgeIncidence D i d).symm else edgeIncidence D i d
  | .inr (side,reverse) => if reverse then (leafIncidence D i side).symm else leafIncidence D i side

theorem incidenceMap_surjective (D : GraphData) (i : Fin D.requestCount) :
    Function.Surjective (incidenceMap D i) := by
  rintro ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,hadj⟩
  cases a <;> cases b
  all_goals try {cases hadj}
  case original.edge v e =>
    change e ∈ D.graph.edgeSet ∧ v ∈ e at hadj
    obtain ⟨w,equal⟩ := Sym2.mem_iff_exists.mp hadj.2
    subst e
    refine ⟨.inl (⟨(v,w),hadj.1⟩,false),?_⟩
    apply Dart.ext
    rfl
  case original.leaf v j side =>
    have equal : j=i := hb
    subst j
    change v=NodeReduction.endpoint D i side at hadj
    subst v
    refine ⟨.inr (side,false),?_⟩
    apply Dart.ext
    rfl
  case edge.original e v =>
    change e ∈ D.graph.edgeSet ∧ v ∈ e at hadj
    obtain ⟨w,equal⟩ := Sym2.mem_iff_exists.mp hadj.2
    subst e
    refine ⟨.inl (⟨(v,w),hadj.1⟩,true),?_⟩
    apply Dart.ext
    rfl
  case leaf.original j side v =>
    have equal : j=i := ha
    subst j
    change v=NodeReduction.endpoint D i side at hadj
    subst v
    refine ⟨.inr (side,true),?_⟩
    apply Dart.ext
    rfl

theorem dart_card_le (D : GraphData) (i : Fin D.requestCount) :
    Fintype.card (graph D i).Dart ≤ 4*D.graph.edgeFinset.card+4 := by
  have bound := Fintype.card_le_of_surjective (incidenceMap D i) (incidenceMap_surjective D i)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    D.graph.dart_card_eq_twice_card_edges] at bound
  omega

theorem split_vertex_card (D : GraphData) (i : Fin D.requestCount) :
    Fintype.card (SplitVertex (Carrier D i)) =
      2*(Fintype.card D.Vertex+D.graph.edgeFinset.card+2) := by
  rw [Sequential.splitVertex_card,carrier_card]

theorem split_arc_card_le (D : GraphData) (i : Fin D.requestCount) :
    Fintype.card (SplitArc (graph D i)) ≤
      2*Fintype.card D.Vertex+6*D.graph.edgeFinset.card+8 := by
  have bound := dart_card_le D i
  simp only [SplitArc,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,carrier_card]
  omega

end BuyAtBulkTight.Solver.Sequential.SparseSubdivision
