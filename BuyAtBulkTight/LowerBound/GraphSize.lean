import BuyAtBulkTight.LowerBound.LogarithmicEdgeGap
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! The explicit graph has linearly many vertices and edges in `p·2^m`.
For the chosen `p`, these are bounded by constants times `m²·2^m`. -/

namespace BuyAtBulkTight.LowerBound.EdgeGap

open scoped BigOperators

def vertexEquiv (m u : ℕ) :
    Vertex m u ≃ Unit ⊕ (Fin (pathSize m u + 1) ⊕ (Request m ⊕ (Request m × Choice u))) where
  toFun v := match v with
    | .root => .inl ()
    | .line x => .inr (.inl x)
    | .source i => .inr (.inr (.inl i))
    | .stub i c => .inr (.inr (.inr (i,c)))
  invFun v := match v with
    | .inl _ => .root
    | .inr (.inl x) => .line x
    | .inr (.inr (.inl i)) => .source i
    | .inr (.inr (.inr (i,c))) => .stub i c
  left_inv := by intro v; cases v <;> rfl
  right_inv := by intro v; rcases v with ⟨⟩ | (x | (i | ⟨i,c⟩)) <;> rfl

theorem vertex_count (m u : ℕ) :
    Fintype.card (Vertex m u) = pathSize m u + (2 ^ m - 1) * 2 ^ u + (2 ^ m - 1) + 2 := by
  rw [Fintype.card_congr (vertexEquiv m u)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod, request_count]
  ring

theorem resource_count (m u : ℕ) :
    Fintype.card (Resource m u) = pathSize m u + 2 * ((2 ^ m - 1) * 2 ^ u) := by
  rw [Fintype.card_congr (resourceEquiv m u)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod, request_count]
  ring

/-- A finite enumeration covering every graph edge, including the free
subdivision edges next to the root. -/
def allEdges (m u : ℕ) : Finset (Sym2 (Vertex m u)) :=
  (Finset.univ.image resourceEdge) ∪
    (Finset.univ.image fun ic : Request m × Choice u => s(Vertex.stub ic.1 ic.2, Vertex.root))

theorem adjacency_cases {m u : ℕ} (v w : Vertex m u) (h : (graph m u).Adj v w) :
    (∃ a : Resource m u, resourceEdge a = s(v,w)) ∨
      ∃ i : Request m, ∃ c : Choice u, s(Vertex.stub i c, Vertex.root) = s(v,w) := by
  cases v with
  | root =>
    cases w with
    | stub i c => exact Or.inr ⟨i,c,Sym2.eq_swap⟩
    | root => simp [graph] at h
    | line y => simp [graph] at h
    | source i => simp [graph] at h
  | line x =>
    cases w with
    | root => simp [graph] at h
    | line y =>
      rcases h with hxy | hyx
      · have hxN : x.val < pathSize m u := by have hy := y.isLt; omega
        refine Or.inl ⟨.paid ⟨x.val, hxN⟩, ?_⟩
        apply Sym2.eq_iff.mpr
        exact Or.inl ⟨rfl, congrArg Vertex.line (Fin.ext hxy)⟩
      · have hyN : y.val < pathSize m u := by have hx := x.isLt; omega
        refine Or.inl ⟨.paid ⟨y.val, hyN⟩, ?_⟩
        apply Sym2.eq_iff.mpr
        exact Or.inr ⟨rfl, congrArg Vertex.line (Fin.ext hyx)⟩
    | source i =>
      obtain ⟨c, hc⟩ := h
      refine Or.inl ⟨.sourceConnector i c, ?_⟩
      apply Sym2.eq_iff.mpr
      exact Or.inr ⟨rfl, congrArg Vertex.line (Fin.ext hc.symm)⟩
    | stub i c =>
      change x.val = leftPosition i c at h
      refine Or.inl ⟨.rootConnector i c, ?_⟩
      apply Sym2.eq_iff.mpr
      exact Or.inr ⟨rfl, congrArg Vertex.line (Fin.ext h.symm)⟩
  | source i =>
    cases w with
    | line y =>
      obtain ⟨c, hc⟩ := h
      refine Or.inl ⟨.sourceConnector i c, ?_⟩
      apply Sym2.eq_iff.mpr
      exact Or.inl ⟨rfl, congrArg Vertex.line (Fin.ext hc.symm)⟩
    | root => simp [graph] at h
    | source k => simp [graph] at h
    | stub k d => simp [graph] at h
  | stub i c =>
    cases w with
    | line y =>
      change y.val = leftPosition i c at h
      refine Or.inl ⟨.rootConnector i c, ?_⟩
      apply Sym2.eq_iff.mpr
      exact Or.inl ⟨rfl, congrArg Vertex.line (Fin.ext h.symm)⟩
    | root => exact Or.inr ⟨i,c,rfl⟩
    | source k => simp [graph] at h
    | stub k d => simp [graph] at h

theorem mem_allEdges_iff {m u : ℕ} (e : Sym2 (Vertex m u)) :
    e ∈ allEdges m u ↔ e ∈ (graph m u).edgeSet := by
  constructor
  · intro he
    rcases Finset.mem_union.mp he with hres | hroot
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hres
      exact resourceEdge_valid a
    · obtain ⟨⟨i,c⟩, hic, rfl⟩ := Finset.mem_image.mp hroot
      exact stub_root_adj i c
  · refine Sym2.inductionOn e ?_
    intro v w hvw
    rcases adjacency_cases v w hvw with ⟨a, ha⟩ | ⟨i,c,hic⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,c), Finset.mem_univ _, hic⟩)

noncomputable def edgeCount (m u : ℕ) : ℕ := by
  classical
  exact (graph m u).edgeFinset.card

theorem edgeCount_eq (m u : ℕ) : edgeCount m u = (allEdges m u).card := by
  classical
  have he : (graph m u).edgeFinset = allEdges m u := by
    ext e
    exact (SimpleGraph.mem_edgeFinset).trans (mem_allEdges_iff e).symm
  exact congrArg Finset.card he

theorem edge_count_le (m u : ℕ) : edgeCount m u ≤ pathSize m u + 3 * ((2 ^ m - 1) * 2 ^ u) := by
  rw [edgeCount_eq]
  calc
    (allEdges m u).card ≤
        (Finset.univ.image (@resourceEdge m u)).card +
        (Finset.univ.image fun ic : Request m × Choice u => s(Vertex.stub ic.1 ic.2, Vertex.root)).card :=
      Finset.card_union_le _ _
    _ ≤ Fintype.card (Resource m u) + Fintype.card (Request m × Choice u) := by
      exact Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by
      rw [resource_count]
      simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod, request_count]
      ring

/-- Exact polynomial-size bound for the parameter choice used by the main
lower bound. -/
theorem chosen_vertex_bound (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (Vertex m (chosenExponent m)) ≤ 6 * (m * m) * 2 ^ m := by
  rw [vertex_count]
  have hp := chosen_cells_upper m hm
  have hT : 1 ≤ (2 : ℕ) ^ m := Nat.succ_le_of_lt (by positivity)
  have hh : 2 ^ m - 1 ≤ 2 ^ m := Nat.sub_le _ _
  have hterm := Nat.mul_le_mul_right (2 ^ chosenExponent m) hh
  have hterm' := Nat.mul_le_mul_right (2 ^ m) (Nat.le_of_lt hp)
  dsimp [pathSize]
  nlinarith

theorem chosen_edge_bound (m : ℕ) (hm : 2 ≤ m) :
    edgeCount m (chosenExponent m) ≤ 8 * (m * m) * 2 ^ m := by
  have he := edge_count_le m (chosenExponent m)
  have hp := chosen_cells_upper m hm
  have hh : 2 ^ m - 1 ≤ 2 ^ m := Nat.sub_le _ _
  have hterm := Nat.mul_le_mul_right (2 ^ chosenExponent m) hh
  have hterm' := Nat.mul_le_mul_right (2 ^ m) (Nat.le_of_lt hp)
  dsimp [pathSize] at he
  nlinarith

end BuyAtBulkTight.LowerBound.EdgeGap
