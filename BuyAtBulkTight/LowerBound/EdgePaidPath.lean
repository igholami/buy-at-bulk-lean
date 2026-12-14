import BuyAtBulkTight.LowerBound.ExactEdgeGap
import BuyAtBulkTight.LowerBound.GraphSize

set_option autoImplicit false

/-!
# The paid path in the exact edge-gap witness

The positive buying prices of the concrete dyadic instance occur precisely
on consecutive vertices of an injectively ordered finite path. This file
exports that property together with the attained-optimum gap and the size
bounds, all for the same graph input.
-/

namespace BuyAtBulk.GraphData

/-- The support of the buying prices is exactly one nonempty simple path.
The injective ordering prevents repeated vertices; both directions of the
last equivalence ensure that every consecutive edge is paid and that there
are no other positive-price resources, including vertex resources. -/
def PaidEdgesFormPath (D : GraphData) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ vertices : Fin (n + 1) → D.Vertex,
    Function.Injective vertices ∧
    (∀ i : Fin n, D.graph.Adj (vertices i.castSucc) (vertices i.succ)) ∧
    ∀ location : D.Vertex ⊕ Sym2 D.Vertex,
      (∃ a : Fin D.resourceCount, 0 < D.buying a ∧ D.location a = location) ↔
        ∃ i : Fin n, location = Sum.inr s(vertices i.castSucc, vertices i.succ)

end BuyAtBulk.GraphData

noncomputable section

namespace BuyAtBulkTight.LowerBound.EdgeGap

open BuyAtBulk BuyAtBulk.EdgeOnlyGap BuyAtBulkTight.Rounding

/-- Among the concrete resources, exactly the line edges have positive
buying price. -/
theorem buying_pos_iff_paid {m u : ℕ} (a : Resource m u) :
    0 < buying a ↔ ∃ x : Fin (pathSize m u), a = Resource.paid x := by
  cases a <;> simp [buying]

/-- The resource encoding preserves the exact support of positive buying
prices: it consists of all and only consecutive line edges. -/
theorem graphData_positive_location_iff (m u q : ℕ) (hq : 0 < q)
    (location : (graphData m u q hq).Vertex ⊕ Sym2 (graphData m u q hq).Vertex) :
    (∃ a : Fin (graphData m u q hq).resourceCount,
      0 < (graphData m u q hq).buying a ∧
        (graphData m u q hq).location a = location) ↔
      ∃ x : Fin (pathSize m u),
        location = Sum.inr s(Vertex.line x.castSucc, Vertex.line x.succ) := by
  change (∃ a : Fin (Fintype.card (Resource m u)),
    0 < buying ((resourceCode m u).symm a) ∧
      Sum.inr (resourceEdge ((resourceCode m u).symm a)) = location) ↔ _
  constructor
  · rintro ⟨a, ha, hlocation⟩
    obtain ⟨x, hx⟩ := (buying_pos_iff_paid _).mp ha
    rw [hx] at hlocation
    exact ⟨x, hlocation.symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨resourceCode m u (Resource.paid x), ?_, ?_⟩
    · simp [buying]
    · simp only [Equiv.symm_apply_apply]
      rfl

/-- Every parameter choice has the advertised single paid path. -/
theorem graphData_paid_edges_form_path (m u q : ℕ) (hq : 0 < q) :
    (graphData m u q hq).PaidEdgesFormPath := by
  refine ⟨pathSize m u, ?_, fun x => Vertex.line x, ?_, ?_, ?_⟩
  · dsimp [pathSize]
    positivity
  · intro x y hxy
    exact Vertex.line.inj hxy
  · intro x
    exact Or.inl rfl
  · exact graphData_positive_location_iff m u q hq

/-- The size estimate counts every graph edge, including the zero-cost
subdivision edges next to the root. -/
theorem graphData_edge_ncard (m u q : ℕ) (hq : 0 < q) :
    (graphData m u q hq).graph.edgeSet.ncard = edgeCount m u := by
  classical
  change (graph m u).edgeSet.ncard = (graph m u).edgeFinset.card
  rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]

/-- The exact-optimum lower bound with every structural clause for the
same witness: edge-only costs, common sink, a single paid path, and explicit
`O(m² 2^m)` vertex and edge bounds. Since `h = 2^m - 1`, these are the
paper's `O(h log² h)` bounds. -/
theorem edge_exact_gap_paid_path_exists (m : ℕ) (hm : 2 ≤ m) :
    ∃ D : GraphData,
      D.requestCount = 2 ^ m - 1 ∧
      (∀ a, ∃ e, D.location a = Sum.inr e) ∧
      (∃ root, ∀ i, D.target i = root) ∧
      D.PaidEdgesFormPath ∧
      Fintype.card D.Vertex ≤ 6 * (m * m) * 2 ^ m ∧
      D.graph.edgeSet.ncard ≤ 8 * (m * m) * 2 ^ m ∧
    ∃ opt lp : ℚ, ExactOptima D opt lp ∧ 0 < lp ∧
      0 < realLPValue D.toInstance ∧
      ((1 / 4 : ℝ) * Real.logb 2 (D.requestCount + 1) - 1 / 2) ≤
        (opt : ℝ) / realLPValue D.toInstance := by
  have hq : 0 < m * m := by nlinarith
  let D := graphData m (chosenExponent m) (m * m) hq
  obtain ⟨hcount, hedges, hsink⟩ := graph_scope m (chosenExponent m) (m * m) hq
  obtain ⟨opt, lp, hex, hlp, hreal, hgap⟩ := chosen_exact_gap m hm
  refine ⟨D, hcount, hedges, hsink,
    graphData_paid_edges_form_path m (chosenExponent m) (m * m) hq,
    chosen_vertex_bound m hm, ?_, opt, lp, hex, hlp, hreal, ?_⟩
  · change (graphData m (chosenExponent m) (m * m) hq).graph.edgeSet.ncard ≤ _
    rw [graphData_edge_ncard]
    exact chosen_edge_bound m hm
  · have hlog : Real.logb 2 (D.requestCount + 1) = m := by
      simpa only [Nat.cast_add, Nat.cast_one] using log_request_count m
    rw [hlog]
    linarith

#print axioms graphData_paid_edges_form_path
#print axioms edge_exact_gap_paid_path_exists

end BuyAtBulkTight.LowerBound.EdgeGap
