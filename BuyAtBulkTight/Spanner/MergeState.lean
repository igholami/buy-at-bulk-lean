import BuyAtBulkTight.Spanner.StarConnections
import BuyAtBulkTight.Spanner.LocalClusterLifting

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators NNReal
variable {C : Type} [Fintype C] [DecidableEq C]

def NontrivialAt (cluster : C → C) (x : C) : Prop :=
  ∃ y, cluster y = cluster x ∧ y ≠ x

theorem eq_of_not_nontrivial (cluster : C → C) (x : C) (h : ¬ NontrivialAt cluster x)
    (y : C) (hy : cluster y = cluster x) : y = x := by
  by_contra hne
  exact h ⟨y,hy,hne⟩

namespace TreeFamily
variable (F : TreeFamily C)

noncomputable def potential (cluster : C → C) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) : ℝ :=
  ∑ c, (clusterMaximum cluster price hp c : ℝ)

def BucketActive (bucket : Finset (Fin F.count)) (cluster : C → C) (c : C) : Prop :=
  ∃ t ∈ bucket, ∃ x : Fin (F.occCount t), cluster (F.occurrence t x) = c

structure MergeState (price allowance : C → ℝ) (length : F.Link → ℝ)
    (hp : ∀ c, 0 ≤ price c) (W P : ℝ) where
  cluster : C → C
  selected : Finset F.Link
  within : ∀ x y, cluster x = cluster y → SelectedLinkWalk F.pointLinks x y
  supported : ∀ x y h, (within x y h).UsesOnly selected
  self_cost : ∀ x h, SelectedLinkWalk.cost length (within x x h) = 0
  allowance_bound : ∀ x, NontrivialAt cluster x → allowance x ≤ W
  diameter_bound : ∀ x y h, NontrivialAt cluster x →
    SelectedLinkWalk.cost length (within x y h) + allowance x + allowance y ≤ 12*W
  buying_bound : (∑ e ∈ selected, F.bottleneck price e) ≤ P - potential cluster price hp

theorem potential_id (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) :
    potential (id : C → C) price hp = ∑ c, price c := by
  apply Finset.sum_congr rfl
  intro c hc
  have he : Finset.univ.filter (fun x : C => x = c) = {c} := by
    ext x
    simp
  change (((Finset.univ.filter (fun x : C => x = c)).sup (priceNN price hp) : ℝ≥0) : ℝ) = price c
  rw [he,Finset.sup_singleton]
  rfl

noncomputable def initialMergeState (price allowance : C → ℝ) (length : F.Link → ℝ)
    (hp : ∀ c, 0 ≤ price c) : F.MergeState price allowance length hp 0 (∑ c, price c) where
  cluster := id
  selected := ∅
  within := fun x y h => (SelectedLinkWalk.nil x).cast rfl h
  supported := by intro x y h; simp [SelectedLinkWalk.UsesOnly,SelectedLinkWalk.used]
  self_cost := by intro x h; simp [SelectedLinkWalk.cost]
  allowance_bound := by
    intro x hx
    obtain ⟨y,hy,hne⟩ := hx
    exact False.elim (hne hy)
  diameter_bound := by
    intro x y h hx
    obtain ⟨z,hz,hne⟩ := hx
    exact False.elim (hne hz)
  buying_bound := by simp [potential_id]

namespace MergeState
variable {F} {price allowance : C → ℝ} {length : F.Link → ℝ}
  {hp : ∀ c, 0 ≤ price c} {previous P : ℝ}

theorem allowance_at_active (S : F.MergeState price allowance length hp previous P)
    (W : ℝ) (hprevious : 0 ≤ previous) (hspace : 6*previous ≤ W)
    (bucket : Finset (Fin F.count))
    (hallow : ∀ t ∈ bucket, ∀ x, allowance (F.occurrence t x) ≤ W)
    (x : C) (hx : F.BucketActive bucket S.cluster (S.cluster x)) : allowance x ≤ W := by
  by_cases hnt : NontrivialAt S.cluster x
  · have h := S.allowance_bound x hnt
    linarith
  · obtain ⟨t,ht,z,hz⟩ := hx
    have he := eq_of_not_nontrivial S.cluster x hnt (F.occurrence t z) hz
    rw [← he]
    exact hallow t ht z

theorem diameter_at_active (S : F.MergeState price allowance length hp previous P)
    (W : ℝ) (hspace : 6*previous ≤ W)
    (bucket : Finset (Fin F.count))
    (hallow : ∀ t ∈ bucket, ∀ x, allowance (F.occurrence t x) ≤ W)
    (x y : C) (hxy : S.cluster x = S.cluster y)
    (hx : F.BucketActive bucket S.cluster (S.cluster x)) :
    SelectedLinkWalk.cost length (S.within x y hxy) + allowance x + allowance y ≤ 2*W := by
  by_cases hnt : NontrivialAt S.cluster x
  · have h := S.diameter_bound x y hxy hnt
    linarith
  · have he := eq_of_not_nontrivial S.cluster x hnt y hxy.symm
    subst y
    rw [S.self_cost]
    obtain ⟨t,ht,z,hz⟩ := hx
    have he := eq_of_not_nontrivial S.cluster x hnt (F.occurrence t z) hz
    have ha := hallow t ht z
    rw [he] at ha
    linarith

end MergeState

theorem candidate_endpoints_active (bucket : Finset (Fin F.count)) (cluster : C → C)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (e : F.Link)
    (he : e ∈ F.candidateLinks bucket cluster price hp) :
    F.BucketActive bucket cluster (cluster (F.source e)) ∧
    F.BucketActive bucket cluster (cluster (F.target e)) := by
  have ht := (Finset.mem_filter.mp he).2.1
  exact ⟨⟨e.1,ht,e.2.1,rfl⟩,⟨e.1,ht,e.2.2,rfl⟩⟩

theorem chosen_neighbor_active (bucket : Finset (Fin F.count)) (cluster : C → C)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (c : C)
    (hne : firstNeighbor (F.candidateOrder bucket cluster price hp) c ≠ c) :
    F.BucketActive bucket cluster c ∧ F.BucketActive bucket cluster
      (firstNeighbor (F.candidateOrder bucket cluster price hp) c) := by
  obtain ⟨e,he,hends,hcost⟩ := F.chosen_tree_link bucket cluster price hp c hne
  have hh := F.candidate_endpoints_active bucket cluster price hp e he
  rcases hends with hf | hb
  · simpa only [hf.1,hf.2] using hh
  · simpa only [hb.1,hb.2] using hh.symm

end TreeFamily
end BuyAtBulkTight.Spanner
