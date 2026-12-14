import BuyAtBulkTight.LowerBound.RouteWitness
import BuyAtBulkTight.LowerBound.MaximalWitnesses

/-! Explicit routes for the fractional witness. Their simplification to simple
paths only deletes edges, so all incidence and rental upper bounds survive. -/

namespace BuyAtBulkTight.LowerBound.EdgeGap

def linePoint {m u : ℕ} (x : ℕ) (hx : x ≤ pathSize m u) : Vertex m u :=
  .line ⟨x, Nat.lt_succ_of_le hx⟩

def descend (m u a : ℕ) : (d : ℕ) → (h : a + d ≤ pathSize m u) →
    (graph m u).Walk (linePoint (a + d) h) (linePoint a (by omega))
  | 0, h => .nil
  | d + 1, h =>
    .cons (show (graph m u).Adj (linePoint (a + (d + 1)) h)
      (linePoint (a + d) (by omega)) from Or.inr (by rfl))
      (descend m u a d (by omega))

theorem descend_edge {m u a d : ℕ} (h : a + d ≤ pathSize m u)
    {e : Sym2 (Vertex m u)} (he : e ∈ (descend m u a d h).edges) :
    ∃ x : Fin (pathSize m u), a ≤ x.val ∧ x.val < a + d ∧ e = resourceEdge (.paid x) := by
  induction d with
  | zero => simp [descend] at he
  | succ d ih =>
    rw [descend, SimpleGraph.Walk.edges_cons] at he
    rcases List.mem_cons.mp he with he | he
    · have hx : a + d < pathSize m u := by omega
      refine ⟨⟨a + d, hx⟩, by change a ≤ a + d; omega, by change a + d < a + (d + 1); omega, ?_⟩
      rw [he]
      apply Sym2.eq_iff.mpr
      exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨x, hax, hxd, heq⟩ := ih (by omega) he
      exact ⟨x, hax, by omega, heq⟩

def cellWalk {m u : ℕ} (i : Request m) (c : Choice u) :
    (graph m u).Walk (.source i) .root := by
  have hbound : leftPosition i c + halfWidth i ≤ pathSize m u := by
    have hr := rightPosition_le i c
    dsimp [rightPosition, leftPosition] at *
    nlinarith
  let p := descend m u (leftPosition i c) (halfWidth i) hbound
  have hs : linePoint (leftPosition i c + halfWidth i) hbound = midVertex i c := by
    apply congrArg Vertex.line
    apply Fin.ext
    dsimp [leftPosition, midPosition]
    ring
  have ht : linePoint (leftPosition i c) (by omega) = leftVertex i c := rfl
  exact .cons (source_mid_adj i c)
    (((p.copy hs ht).concat (left_stub_adj i c)).concat (stub_root_adj i c))

def cellPath {m u : ℕ} (i : Request m) (c : Choice u) :
    (graph m u).Path (.source i) .root := (cellWalk i c).toPath

private theorem resource_ne_stub_root {m u : ℕ} (a : Resource m u)
    (i : Request m) (c : Choice u) : resourceEdge a ≠ s(Vertex.stub i c, Vertex.root) := by
  cases a <;> simp [resourceEdge, paidLeft, paidRight, leftVertex, midVertex, Sym2.eq_iff]

/-- Every resource used by the displayed route is one of its two connectors
or a paid edge in its own left half-cell. -/
theorem cellWalk_resource {m u : ℕ} (i : Request m) (c : Choice u) (a : Resource m u)
    (h : resourceEdge a ∈ (cellWalk i c).edges) :
    a = .sourceConnector i c ∨ a = .rootConnector i c ∨
      ∃ x : Fin (pathSize m u), a = .paid x ∧ x.val ∈ (witness i c false).edges := by
  simp only [cellWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat,
    SimpleGraph.Walk.edges_copy, List.concat_eq_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | ((h | h) | h)
  · exact Or.inl (resourceEdge_injective h)
  · erw [SimpleGraph.Walk.edges_copy] at h
    obtain ⟨x, hxl, hxr, heq⟩ := descend_edge _ h
    refine Or.inr (Or.inr ⟨x, resourceEdge_injective heq, ?_⟩)
    rw [witness_left_edges]
    apply Finset.mem_Ico.mpr
    refine ⟨hxl, ?_⟩
    have he : leftPosition i c + halfWidth i = midPosition i c := by
      dsimp [leftPosition, midPosition]
      ring
    simpa [he] using hxr
  · apply Or.inr
    apply Or.inl
    apply resourceEdge_injective
    exact h.trans Sym2.eq_swap
  · exact False.elim (resource_ne_stub_root a i c h)

theorem cellPath_resource {m u : ℕ} (i : Request m) (c : Choice u) (a : Resource m u)
    (h : resourceEdge a ∈ (cellPath i c).val.edges) :
    a = .sourceConnector i c ∨ a = .rootConnector i c ∨
      ∃ x : Fin (pathSize m u), a = .paid x ∧ x.val ∈ (witness i c false).edges :=
  cellWalk_resource i c a ((cellWalk i c).edges_toPath_subset_edges h)

theorem cellPath_paid {m u : ℕ} (i : Request m) (c : Choice u)
    (x : Fin (pathSize m u)) (h : resourceEdge (.paid x) ∈ (cellPath i c).val.edges) :
    x.val ∈ (witness i c false).edges := by
  rcases cellPath_resource i c (.paid x) h with h | h | ⟨y, h, hy⟩
  · cases h
  · cases h
  · cases h
    exact hy

theorem left_half_unique {m u : ℕ} (i : Request m) (c d : Choice u) {x : ℕ}
    (hc : x ∈ (witness i c false).edges) (hd : x ∈ (witness i d false).edges) : c = d := by
  have he := DyadicInterval.eq_of_scale_eq_of_common_point (by rfl) hc hd
  have hi := congrArg DyadicInterval.index he
  have hv : c.val = d.val := by
    dsimp [witness, cellIndex] at hi
    omega
  exact Fin.ext hv

end BuyAtBulkTight.LowerBound.EdgeGap
