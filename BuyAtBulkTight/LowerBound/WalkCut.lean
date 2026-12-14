import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-! A finite walk crossing a vertex cut contains an edge crossing that cut. -/

namespace BuyAtBulkTight.LowerBound

variable {V : Type*} {G : SimpleGraph V}

/-- The crossing edge is accompanied by membership of both endpoints and of
the edge in the original walk. -/
theorem walk_crosses_cut {a b : V} (p : G.Walk a b) (S : Set V)
    (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u v, u ∈ p.support ∧ v ∈ p.support ∧ u ∈ S ∧ v ∉ S ∧
      G.Adj u v ∧ s(u, v) ∈ p.edges := by
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons a c b hac tail ih =>
    by_cases hc : c ∈ S
    · obtain ⟨u, v, hu, hv, huS, hvS, huv, he⟩ := ih hc hb
      exact ⟨u, v, by simp [hu], by simp [hv], huS, hvS, huv, by simp [he]⟩
    · exact ⟨a, c, by simp, by simp, ha, hc, hac, by simp⟩

end BuyAtBulkTight.LowerBound
