import BuyAtBulkTight.LowerBound.EdgeGraph
import BuyAtBulkTight.LowerBound.ConnectorIsolation

/-!
# Every short integral route buys a half-cell

The proof uses a cut between two hypothetical missing paid edges. A walk
leaving that cut would use a missing paid edge, a longer connector, or its
starting source for a second time.
-/

namespace BuyAtBulkTight.LowerBound.EdgeGap

@[simp] theorem witness_left_edges {m u : ℕ} (i : Request m) (c : Choice u) :
    (witness i c false).edges = Finset.Ico (leftPosition i c) (midPosition i c) := by
  simp [witness, DyadicInterval.edges, DyadicInterval.width, aligned,
    halfWidth, leftPosition, midPosition]

@[simp] theorem witness_right_edges {m u : ℕ} (i : Request m) (c : Choice u) :
    (witness i c true).edges = Finset.Ico (midPosition i c) (rightPosition i c) := by
  simp [witness, DyadicInterval.edges, DyadicInterval.width, aligned,
    halfWidth, midPosition, rightPosition, Nat.add_assoc]

private theorem line_edge_eq_paid {m u : ℕ}
    (x y : Fin (pathSize m u + 1)) (a : Fin (pathSize m u))
    (h : (x.val = a.val ∧ y.val = a.val + 1) ∨
      (y.val = a.val ∧ x.val = a.val + 1)) :
    s(Vertex.line x, Vertex.line y) = resourceEdge (.paid a) := by
  rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · apply Sym2.eq_iff.mpr
    exact Or.inl ⟨congrArg Vertex.line (Fin.ext hx), congrArg Vertex.line (Fin.ext hy)⟩
  · apply Sym2.eq_iff.mpr
    exact Or.inr ⟨congrArg Vertex.line (Fin.ext hx), congrArg Vertex.line (Fin.ext hy)⟩

private def interior {m u : ℕ} (l r : ℕ) : Set (Vertex m u)
  | .line x => l < x.val ∧ x.val ≤ r
  | _ => False

/-- A route from the first midpoint must buy the entire left or right
half-cell if it avoids longer connectors and the starting source. -/
theorem midpoint_walk_forces_half {m u : ℕ} (i : Request m) (c : Choice u)
    (p : (graph m u).Walk (midVertex i c) .root) (B : Finset ℕ)
    (hsource : Vertex.source i ∉ p.support)
    (hshortSource : ∀ k d, resourceEdge (.sourceConnector k d) ∈ p.edges → k.1.val ≤ i.1.val)
    (hshortRoot : ∀ k d, resourceEdge (.rootConnector k d) ∈ p.edges → k.1.val ≤ i.1.val)
    (hpaid : ∀ a : Fin (pathSize m u), resourceEdge (.paid a) ∈ p.edges → a.val ∈ B) :
    (witness i c false).edges ⊆ B ∨ (witness i c true).edges ⊆ B := by
  classical
  by_cases hleft : (witness i c false).edges ⊆ B
  · exact Or.inl hleft
  by_cases hright : (witness i c true).edges ⊆ B
  · exact Or.inr hright
  obtain ⟨l, hl, hlB⟩ := Finset.not_subset.mp hleft
  obtain ⟨r, hr, hrB⟩ := Finset.not_subset.mp hright
  rw [witness_left_edges] at hl
  rw [witness_right_edges] at hr
  obtain ⟨hll, hlm⟩ := Finset.mem_Ico.mp hl
  obtain ⟨hrm, hrr⟩ := Finset.mem_Ico.mp hr
  have hpath := rightPosition_le i c
  have hlN : l < pathSize m u := by omega
  have hrN : r < pathSize m u := by omega
  have hstart : midVertex i c ∈ interior l r := ⟨hlm, hrm⟩
  have hend : Vertex.root ∉ (interior l r : Set (Vertex m u)) := by intro h; exact h
  obtain ⟨v, w, hvp, hwp, hv, hw, hadj, hedge⟩ := walk_crosses_cut p (interior l r) hstart hend
  cases v with
  | root => exact False.elim hv
  | source k => exact False.elim hv
  | stub k d => exact False.elim hv
  | line x =>
    change l < x.val ∧ x.val ≤ r at hv
    have hinside : leftPosition i c < x.val ∧ x.val < rightPosition i c := by omega
    cases w with
    | root => simp [graph] at hadj
    | line y =>
      change ¬ (l < y.val ∧ y.val ≤ r) at hw
      change x.val + 1 = y.val ∨ y.val + 1 = x.val at hadj
      have hcases : (y.val = l ∧ x.val = l + 1) ∨
          (x.val = r ∧ y.val = r + 1) := by omega
      rcases hcases with h | h
      · have he := line_edge_eq_paid x y ⟨l, hlN⟩ (Or.inr h)
        rw [he] at hedge
        exact False.elim (hlB (hpaid ⟨l, hlN⟩ hedge))
      · have he := line_edge_eq_paid x y ⟨r, hrN⟩ (Or.inl h)
        rw [he] at hedge
        exact False.elim (hrB (hpaid ⟨r, hrN⟩ hedge))
    | source k =>
      obtain ⟨d, hpos⟩ := hadj
      have he : s(Vertex.line x, Vertex.source k) = resourceEdge (.sourceConnector k d) := by
        apply Sym2.eq_iff.mpr
        exact Or.inr ⟨congrArg Vertex.line (Fin.ext hpos), rfl⟩
      rw [he] at hedge
      have hlev := hshortSource k d hedge
      have hki : k = i := source_attachment_inside i k c d hlev
        (by simpa [hpos] using hinside.1) (by simpa [hpos] using hinside.2)
      subst k
      exact False.elim (hsource hwp)
    | stub k d =>
      have hpos : x.val = leftPosition k d := hadj
      have he : s(Vertex.line x, Vertex.stub k d) = resourceEdge (.rootConnector k d) := by
        apply Sym2.eq_iff.mpr
        exact Or.inr ⟨congrArg Vertex.line (Fin.ext hpos), rfl⟩
      rw [he] at hedge
      have hlev := hshortRoot k d hedge
      exact False.elim (root_attachment_not_inside i k c d hlev
        ⟨by simpa [hpos] using hinside.1, by simpa [hpos] using hinside.2⟩)

/-- The graph-to-witness bridge for a complete simple integral path. -/
theorem path_forces_witness {m u : ℕ} (i : Request m)
    (p : (graph m u).Path (.source i) .root) (B : Finset ℕ)
    (hshortSource : ∀ k d, resourceEdge (.sourceConnector k d) ∈ p.val.edges → k.1.val ≤ i.1.val)
    (hshortRoot : ∀ k d, resourceEdge (.rootConnector k d) ∈ p.val.edges → k.1.val ≤ i.1.val)
    (hpaid : ∀ a : Fin (pathSize m u), resourceEdge (.paid a) ∈ p.val.edges → a.val ∈ B) :
    ∃ c : Choice u, ∃ right : Bool, (witness i c right).edges ⊆ B := by
  rcases p with ⟨p, hp⟩
  cases p with
  | cons hstep tail =>
    rename_i v
    cases v with
    | root => simp [graph] at hstep
    | source k => simp [graph] at hstep
    | stub k d => simp [graph] at hstep
    | line x =>
      have hchoices : ∃ c : Choice u, x.val = midPosition i c := hstep
      obtain ⟨c, hpos⟩ := hchoices
      have hx : Vertex.line x = midVertex i c := congrArg Vertex.line (Fin.ext hpos)
      cases hx
      have hsrc : Vertex.source i ∉ tail.support := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp |>.2
      have hs : ∀ k d, resourceEdge (.sourceConnector k d) ∈ tail.edges → k.1.val ≤ i.1.val := by
        intro k d h
        exact hshortSource k d (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ h)
      have hr : ∀ k d, resourceEdge (.rootConnector k d) ∈ tail.edges → k.1.val ≤ i.1.val := by
        intro k d h
        exact hshortRoot k d (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ h)
      have hb : ∀ a : Fin (pathSize m u), resourceEdge (.paid a) ∈ tail.edges → a.val ∈ B := by
        intro a h
        exact hpaid a (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ h)
      rcases midpoint_walk_forces_half i c tail B hsrc hs hr hb with h | h
      · exact ⟨c, false, h⟩
      · exact ⟨c, true, h⟩

end BuyAtBulkTight.LowerBound.EdgeGap
