import BuyAtBulkTight.Spanner.TreeFamily
import BuyAtBulkTight.Spanner.SelectedLinkWalk
import Mathlib.Combinatorics.SimpleGraph.Metric

set_option autoImplicit false

/-! The actual breadth-first graph: each bucket tree induces a clique on
distinct clusters. Adjacency retains concrete occurrence witnesses. -/
namespace BuyAtBulkTight.Spanner
open SimpleGraph
namespace TreeFamily
variable {C K : Type} (F : TreeFamily C)

def clusterLinkSystem (cluster : C → K) : LinkSystem K F.Link where
  left e := cluster (F.source e)
  right e := cluster (F.target e)

def cliqueProjection (bucket : Finset (Fin F.count)) (cluster : C → K) : SimpleGraph K where
  Adj c d := c ≠ d ∧ ∃ t ∈ bucket, ∃ x y : Fin (F.occCount t),
    cluster (F.occurrence t x) = c ∧ cluster (F.occurrence t y) = d
  symm := ⟨by
    rintro c d ⟨hne,t,ht,x,y,hx,hy⟩
    exact ⟨hne.symm,t,ht,y,x,hy,hx⟩⟩
  loopless := ⟨by intro c h; exact h.1 rfl⟩

theorem same_tree_adj_or_eq (bucket : Finset (Fin F.count)) (cluster : C → K)
    (t : Fin F.count) (ht : t ∈ bucket) (x y : Fin (F.occCount t)) :
    (F.cliqueProjection bucket cluster).Adj (cluster (F.occurrence t x)) (cluster (F.occurrence t y)) ∨
      cluster (F.occurrence t x) = cluster (F.occurrence t y) := by
  by_cases he : cluster (F.occurrence t x) = cluster (F.occurrence t y)
  · exact Or.inr he
  · exact Or.inl ⟨he,t,ht,x,y,rfl,rfl⟩

theorem same_tree_reachable (bucket : Finset (Fin F.count)) (cluster : C → K)
    (t : Fin F.count) (ht : t ∈ bucket) (x y : Fin (F.occCount t)) :
    (F.cliqueProjection bucket cluster).Reachable
      (cluster (F.occurrence t x)) (cluster (F.occurrence t y)) := by
  rcases F.same_tree_adj_or_eq bucket cluster t ht x y with ha | he
  · exact ha.reachable
  · rw [he]

theorem same_tree_dist_le_succ (bucket : Finset (Fin F.count)) (cluster : C → K)
    (root : K) (t : Fin F.count) (ht : t ∈ bucket) (x y : Fin (F.occCount t)) :
    (F.cliqueProjection bucket cluster).dist root (cluster (F.occurrence t x)) ≤
      (F.cliqueProjection bucket cluster).dist root (cluster (F.occurrence t y)) + 1 := by
  rcases F.same_tree_adj_or_eq bucket cluster t ht y x with ha | he
  · have h := ha.reachable.dist_triangle_right root
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha] at h
    exact h
  · rw [he]
    omega

def AtLayer (bucket : Finset (Fin F.count)) (cluster : C → K)
    (root : K) (depth : ℕ) (c : K) : Prop :=
  (F.cliqueProjection bucket cluster).Reachable root c ∧
    (F.cliqueProjection bucket cluster).dist root c = depth

theorem atLayer_unique (bucket : Finset (Fin F.count)) (cluster : C → K)
    (root : K) {a b : ℕ} {c : K}
    (ha : F.AtLayer bucket cluster root a c) (hb : F.AtLayer bucket cluster root b c) : a = b :=
  ha.2.symm.trans hb.2

theorem atLayer_zero (bucket : Finset (Fin F.count)) (cluster : C → K) (root : K) :
    F.AtLayer bucket cluster root 0 root := ⟨.rfl, SimpleGraph.dist_self⟩

theorem atLayer_zero_iff (bucket : Finset (Fin F.count)) (cluster : C → K)
    (root c : K) : F.AtLayer bucket cluster root 0 c ↔ c = root := by
  constructor
  · intro h
    exact (h.1.dist_eq_zero_iff.mp h.2).symm
  · intro h
    subst c
    exact F.atLayer_zero bucket cluster root

theorem tree_in_next_ball (bucket : Finset (Fin F.count)) (cluster : C → K)
    (root : K) (radius : ℕ) (t : Fin F.count) (ht : t ∈ bucket)
    (x : Fin (F.occCount t))
    (hr : (F.cliqueProjection bucket cluster).Reachable root (cluster (F.occurrence t x)))
    (hx : (F.cliqueProjection bucket cluster).dist root (cluster (F.occurrence t x)) ≤ radius) :
    ∀ y : Fin (F.occCount t),
      (F.cliqueProjection bucket cluster).Reachable root (cluster (F.occurrence t y)) ∧
      (F.cliqueProjection bucket cluster).dist root (cluster (F.occurrence t y)) ≤ radius+1 := by
  intro y
  exact ⟨hr.trans (F.same_tree_reachable bucket cluster t ht x y),
    (F.same_tree_dist_le_succ bucket cluster root t ht y x).trans (Nat.add_le_add_right hx 1)⟩

theorem previous_neighbor (bucket : Finset (Fin F.count)) (cluster : C → K)
    (root : K) (d : ℕ) (c : K) (hc : F.AtLayer bucket cluster root (d+1) c) :
    ∃ b : K, F.AtLayer bucket cluster root d b ∧
      (F.cliqueProjection bucket cluster).Adj c b := by
  let G := F.cliqueProjection bucket cluster
  obtain ⟨p,hp⟩ := hc.1.symm.exists_walk_length_eq_dist
  have hlen : p.length = d+1 := by
    rw [hp, SimpleGraph.dist_comm]
    exact hc.2
  cases p with
  | nil => simp at hlen
  | @cons c b root edge tail =>
    refine ⟨b,⟨hc.1.trans edge.reachable,?_⟩,edge⟩
    have htail : (F.cliqueProjection bucket cluster).dist root b ≤ d := by
      have ht := SimpleGraph.dist_le tail
      rw [SimpleGraph.dist_comm] at ht
      simp only [Walk.length_cons] at hlen
      omega
    have hstep := edge.symm.reachable.dist_triangle_right root
    have he : G.dist b c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr edge.symm
    rw [he, hc.2] at hstep
    omega

theorem layer_tree_witness (bucket : Finset (Fin F.count)) (cluster : C → K)
    (root : K) (d : ℕ) (c : K) (hc : F.AtLayer bucket cluster root (d+1) c) :
    ∃ t ∈ bucket, ∃ x y : Fin (F.occCount t),
      cluster (F.occurrence t x) = c ∧
      F.AtLayer bucket cluster root d (cluster (F.occurrence t y)) := by
  obtain ⟨b,hb,hcb⟩ := F.previous_neighbor bucket cluster root d c hc
  obtain ⟨_,t,ht,x,y,hx,hy⟩ := hcb
  exact ⟨t,ht,x,y,hx,hy ▸ hb⟩

theorem tree_in_two_layers (bucket : Finset (Fin F.count)) (cluster : C → K)
    (root : K) (d : ℕ) (t : Fin F.count) (ht : t ∈ bucket)
    (x y : Fin (F.occCount t))
    (hx : F.AtLayer bucket cluster root (d+1) (cluster (F.occurrence t x)))
    (hy : F.AtLayer bucket cluster root d (cluster (F.occurrence t y))) :
    ∀ z : Fin (F.occCount t),
      F.AtLayer bucket cluster root d (cluster (F.occurrence t z)) ∨
      F.AtLayer bucket cluster root (d+1) (cluster (F.occurrence t z)) := by
  intro z
  have hr := hx.1.trans (F.same_tree_reachable bucket cluster t ht x z)
  have hl := F.same_tree_dist_le_succ bucket cluster root t ht x z
  have hu := F.same_tree_dist_le_succ bucket cluster root t ht z y
  rw [hx.2] at hl
  rw [hy.2] at hu
  have he : (F.cliqueProjection bucket cluster).dist root (cluster (F.occurrence t z)) = d ∨
      (F.cliqueProjection bucket cluster).dist root (cluster (F.occurrence t z)) = d+1 := by omega
  exact he.elim (fun h => Or.inl ⟨hr,h⟩) (fun h => Or.inr ⟨hr,h⟩)

end TreeFamily
end BuyAtBulkTight.Spanner
