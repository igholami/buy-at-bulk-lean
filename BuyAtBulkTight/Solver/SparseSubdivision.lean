import BuyAtBulk.Model.NodeReduction.Construction
import BuyAtBulkTight.Solver.SequentialNetworkBounds

set_option autoImplicit false

/-! A request uses only actual edge vertices and its own two terminal leaves.
The induced carrier therefore has exactly n+m+2 vertices. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open SimpleGraph

theorem uniqueNeighbor_mem_path {V : Type} {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) : ∀ (v : V) (simple : p.IsPath)
      (unique : ∀ a b, G.Adj v a → G.Adj v b → a=b),
      v ∈ p.support → v=s ∨ v=t := by
  induction p with
  | nil => intro v _ _ member; simpa using member
  | @cons u w t huw rest ih =>
    intro v simple unique member
    simp only [Walk.support_cons,List.mem_cons] at member
    rcases member with rfl | member
    · exact Or.inl rfl
    rcases ih v simple.of_cons unique member with first | last
    · subst v
      cases rest with
      | nil => exact Or.inr rfl
      | @cons _ z _ hwz tail =>
        have equal := unique u z huw.symm hwz
        subst z
        have absent := (List.nodup_cons.mp simple.support_nodup).1
        exact (absent (by simp)).elim
    · exact Or.inr last

namespace SparseSubdivision
open BuyAtBulk BuyAtBulk.NodeReduction
local instance sparseFullDecEq (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance sparseOriginalDecEq (D : GraphData) : DecidableEq D.Vertex := Classical.decEq _
local instance sparseFullDecRel (D : GraphData) : DecidableRel (NodeReduction.graph D).Adj := Classical.decRel _
local instance sparseOriginalDecRel (D : GraphData) : DecidableRel D.graph.Adj := Classical.decRel _
attribute [local instance] Classical.propDecidable

def Retained (D : GraphData) (i : Fin D.requestCount) : NodeReduction.Vertex D → Prop
  | .original _ => True
  | .edge e => e ∈ D.graph.edgeSet
  | .leaf j _ => j=i

abbrev Carrier (D : GraphData) (i : Fin D.requestCount) :=
  {v : NodeReduction.Vertex D // Retained D i v}

def graph (D : GraphData) (i : Fin D.requestCount) : SimpleGraph (Carrier D i) :=
  (NodeReduction.graph D).induce {v | Retained D i v}

def source (D : GraphData) (i : Fin D.requestCount) : Carrier D i := ⟨.leaf i false,rfl⟩
def target (D : GraphData) (i : Fin D.requestCount) : Carrier D i := ⟨.leaf i true,rfl⟩

theorem path_retained (D : GraphData) (i : Fin D.requestCount)
    (p : (NodeReduction.graph D).Path (.leaf i false) (.leaf i true)) :
    ∀ v ∈ p.val.support, Retained D i v := by
  intro v member
  cases v with
  | original v => trivial
  | edge e =>
    by_contra invalid
    have endpoint := uniqueNeighbor_mem_path p.val (.edge e) p.property (by
      intro a b ha hb
      cases a <;> simp [NodeReduction.graph] at ha
      exact (invalid ha.1).elim) member
    rcases endpoint with impossible | impossible <;> cases impossible
  | leaf j side =>
    have endpoint := uniqueNeighbor_mem_path p.val (.leaf j side) p.property (by
      intro a b ha hb
      exact ((leaf_neighbor_iff D j side a).mp ha).trans
        ((leaf_neighbor_iff D j side b).mp hb).symm) member
    rcases endpoint with first | last
    · exact (NodeReduction.Vertex.leaf.inj first).1
    · exact (NodeReduction.Vertex.leaf.inj last).1

def carrierEquiv (D : GraphData) (i : Fin D.requestCount) :
    Carrier D i ≃ D.Vertex ⊕ {e : Sym2 D.Vertex // e ∈ D.graph.edgeSet} ⊕ Bool where
  toFun
    | ⟨.original w,_⟩ => .inl w
    | ⟨.edge e,h⟩ => .inr (.inl ⟨e,h⟩)
    | ⟨.leaf _ side,_⟩ => .inr (.inr side)
  invFun
    | .inl v => ⟨.original v,trivial⟩
    | .inr (.inl e) => ⟨.edge e.val,e.property⟩
    | .inr (.inr side) => ⟨.leaf i side,rfl⟩
  left_inv v := by
    rcases v with ⟨v,hv⟩
    cases v with
    | original v => rfl
    | edge e => rfl
    | leaf j side =>
      have eq : j=i := hv
      subst j
      rfl
  right_inv v := by rcases v with v | e | side <;> rfl

theorem carrier_card (D : GraphData) (i : Fin D.requestCount) :
    Fintype.card (Carrier D i) = Fintype.card D.Vertex+D.graph.edgeFinset.card+2 := by
  rw [Fintype.card_congr (carrierEquiv D i)]
  simp [Nat.add_assoc]
  congr 1
  ext e
  simp

end SparseSubdivision
end BuyAtBulkTight.Solver.Sequential
