import BuyAtBulkTight.Spanner.CliqueProjection
import BuyAtBulkTight.Spanner.BallGrowth

set_option autoImplicit false

/-! Repeated breadth-first balls in the actual remaining-tree projection.
Activity is fixed throughout the covering. Isolated and zero-activity roots
are allowed, so every step deletes a live cluster. -/

namespace BuyAtBulkTight.Spanner
open SimpleGraph
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace TreeFamily
variable {C K : Type} [Fintype K] [DecidableEq K] (F : TreeFamily C) (cluster : C → K)

structure CoverState where
  alive : Finset K
  trees : Finset (Fin F.count)
  contained : ∀ t ∈ trees, ∀ x : Fin (F.occCount t), cluster (F.occurrence t x) ∈ alive

namespace CoverState
variable {F cluster} (S : F.CoverState cluster)

abbrev projection : SimpleGraph K := F.cliqueProjection S.trees cluster

def ball (root : K) (n : ℕ) : Finset K := bfsBall S.projection root n

theorem adj_alive {c e : K} (h : S.projection.Adj c e) : c ∈ S.alive ∧ e ∈ S.alive := by
  obtain ⟨_,t,ht,x,y,hx,hy⟩ := h
  exact ⟨hx ▸ S.contained t ht x, hy ▸ S.contained t ht y⟩

theorem ball_subset_alive (root : K) (hr : root ∈ S.alive) (n : ℕ) :
    S.ball root n ⊆ S.alive := by
  induction n with
  | zero => simpa [ball,bfsBall] using hr
  | succ n ih =>
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact ih hv
    · obtain ⟨w,hw,hvw⟩ := Finset.mem_biUnion.mp hv
      exact (S.adj_alive ((S.projection.mem_neighborFinset w v).mp hvw)).2

theorem ball_reachable_dist (root : K) (n : ℕ) {c : K} (hc : c ∈ S.ball root n) :
    S.projection.Reachable root c ∧ S.projection.dist root c ≤ n := by
  induction n generalizing c with
  | zero =>
    have he : c = root := by simpa [ball,bfsBall] using hc
    subst c
    exact ⟨.rfl, by simp⟩
  | succ n ih =>
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨hr,hd⟩ := ih hc
      exact ⟨hr,by omega⟩
    · obtain ⟨w,hw,hcw⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨hr,hd⟩ := ih hw
      have ha := (S.projection.mem_neighborFinset w c).mp hcw
      have htri := ha.reachable.dist_triangle_right root
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha] at htri
      exact ⟨hr.trans ha.reachable, by omega⟩

theorem ball_mono (root : K) {a b : ℕ} (hab : a ≤ b) : S.ball root a ⊆ S.ball root b := by
  induction b,hab using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ b hab ih => exact ih.trans (bfsBall_subset_succ S.projection root b)

theorem layer_mem_ball (root : K) (d : ℕ) {c : K}
    (hc : F.AtLayer S.trees cluster root d c) : c ∈ S.ball root d := by
  induction d generalizing c with
  | zero =>
    have he := (F.atLayer_zero_iff S.trees cluster root c).mp hc
    subst c
    exact root_mem_bfsBall _ _ _
  | succ d ih =>
    obtain ⟨b,hb,ha⟩ := F.previous_neighbor S.trees cluster root d c hc
    exact adj_mem_next_ball S.projection root d (ih hb) ha.symm

theorem mem_ball_iff (root : K) (n : ℕ) (c : K) :
    c ∈ S.ball root n ↔ S.projection.Reachable root c ∧ S.projection.dist root c ≤ n := by
  constructor
  · exact S.ball_reachable_dist root n
  · rintro ⟨hr,hd⟩
    exact S.ball_mono root hd (S.layer_mem_ball root (S.projection.dist root c) ⟨hr,rfl⟩)

theorem growth_stop (a : K → ℝ) (ha : ∀ c, 0 ≤ a c) (gamma : ℝ) (hg : 1 < gamma)
    (root : K) (hr : root ∈ S.alive) (hmax : ∀ c ∈ S.alive, a c ≤ a root) :
    ∃ j : ℕ, (∑ c ∈ S.ball root (j+1), a c) ≤ gamma * (∑ c ∈ S.ball root j, a c) ∧
      (j : ℝ) ≤ Real.log (Fintype.card K) / Real.log gamma := by
  have hcard : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨root⟩
  by_cases hpos : 0 < a root
  · have hu : ∀ n, (∑ c ∈ S.ball root n, a c) ≤ (Fintype.card K : ℝ) * a root := by
      intro n
      calc
        _ ≤ ∑ _c ∈ S.ball root n, a root :=
          Finset.sum_le_sum (fun c hc => hmax c (S.ball_subset_alive root hr n hc))
        _ = ((S.ball root n).card : ℝ) * a root := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_univ (S.ball root n)) hpos.le
    have hex : ∃ n, (∑ c ∈ S.ball root (n+1), a c) ≤ gamma * (∑ c ∈ S.ball root n, a c) := by
      obtain ⟨n,_,hn⟩ := exists_stationary_ball S.projection root
      refine ⟨n,?_⟩
      change (∑ c ∈ bfsBall S.projection root (n+1), a c) ≤ _
      rw [hn]
      have hm : 0 ≤ ∑ c ∈ S.ball root n, a c := Finset.sum_nonneg (fun c _ => ha c)
      change (∑ c ∈ S.ball root n, a c) ≤ _
      nlinarith
    exact first_growth_stop_bound (fun n => ∑ c ∈ S.ball root n, a c)
      (a root) (Fintype.card K) gamma hpos (by exact_mod_cast hcard) hg
      (by simp [ball,bfsBall]) hu hex
  · have hz : a root = 0 := le_antisymm (le_of_not_gt hpos) (ha root)
    have hballzero : ∀ n, (∑ c ∈ S.ball root n, a c) = 0 := by
      intro n
      apply Finset.sum_eq_zero
      intro c hc
      have h := hmax c (S.ball_subset_alive root hr n hc)
      rw [hz] at h
      exact le_antisymm h (ha c)
    refine ⟨0,by simp [hballzero],?_⟩
    have hcardR : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast hcard
    simpa using div_nonneg (Real.log_nonneg hcardR) (Real.log_pos hg).le

end CoverState

structure CoverBall (a : K → ℝ) (gamma : ℝ) (S : F.CoverState cluster) where
  root : K
  root_alive : root ∈ S.alive
  maximal : ∀ c ∈ S.alive, a c ≤ a root
  radius : ℕ
  growth : (∑ c ∈ S.ball root (radius+1), a c) ≤ gamma * (∑ c ∈ S.ball root radius, a c)
  radius_bound : (radius : ℝ) ≤ Real.log (Fintype.card K) / Real.log gamma

theorem coverBall_exists (a : K → ℝ) (ha : ∀ c, 0 ≤ a c) (gamma : ℝ) (hg : 1 < gamma)
    (S : F.CoverState cluster) (hS : S.alive.Nonempty) : Nonempty (F.CoverBall cluster a gamma S) := by
  obtain ⟨root,hr,hmax⟩ := Finset.exists_max_image S.alive a hS
  obtain ⟨j,hj,hdepth⟩ := S.growth_stop a ha gamma hg root hr hmax
  exact ⟨⟨root,hr,hmax,j,hj,hdepth⟩⟩
namespace CoverBall
variable {F cluster} {a : K → ℝ} {gamma : ℝ} {S : F.CoverState cluster}
  (B : F.CoverBall cluster a gamma S)

def inner : Finset K := S.ball B.root B.radius
def outer : Finset K := S.ball B.root (B.radius+1)

def removed : Finset (Fin F.count) := S.trees.filter fun t =>
  ∃ x : Fin (F.occCount t), cluster (F.occurrence t x) ∈ B.inner

theorem inner_subset : B.inner ⊆ S.alive := S.ball_subset_alive B.root B.root_alive B.radius
theorem outer_subset : B.outer ⊆ S.alive := S.ball_subset_alive B.root B.root_alive (B.radius+1)
theorem root_inner : B.root ∈ B.inner := root_mem_bfsBall S.projection B.root B.radius

theorem removed_outer (t : Fin F.count) (ht : t ∈ B.removed)
    (y : Fin (F.occCount t)) : cluster (F.occurrence t y) ∈ B.outer := by
  obtain ⟨ht,⟨x,hx⟩⟩ := Finset.mem_filter.mp ht
  rcases F.same_tree_adj_or_eq S.trees cluster t ht x y with hxy | he
  · exact adj_mem_next_ball S.projection B.root B.radius hx hxy
  · exact he ▸ bfsBall_subset_succ S.projection B.root B.radius hx

def nextState : F.CoverState cluster where
  alive := S.alive \ B.inner
  trees := S.trees \ B.removed
  contained := by
    intro t ht x
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp ht
    apply Finset.mem_sdiff.mpr
    refine ⟨S.contained t ht x,?_⟩
    intro hx
    exact hn (Finset.mem_filter.mpr ⟨ht,⟨x,hx⟩⟩)

theorem next_alive_lt : B.nextState.alive.card < S.alive.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.sdiff_subset,?_⟩
  intro he
  have hroot : B.root ∈ B.nextState.alive := by rw [he]; exact B.root_alive
  exact (Finset.mem_sdiff.mp hroot).2 B.root_inner

theorem next_alive_subset : B.nextState.alive ⊆ S.alive := Finset.sdiff_subset

theorem inner_disjoint_next : Disjoint B.inner B.nextState.alive := by
  apply Finset.disjoint_left.mpr
  intro c hc hn
  exact (Finset.mem_sdiff.mp hn).2 hc

theorem outer_radius :
    ((B.radius+1 : ℕ) : ℝ) ≤ 1 + Real.log (Fintype.card K) / Real.log gamma := by
  have h := B.radius_bound
  push_cast
  linarith

end CoverBall

/-- A finite execution of the deletion algorithm.  Its indices carry the
actual remaining trees, so each later ball uses the updated projection. -/
inductive CoverProcess (a : K → ℝ) (gamma : ℝ) : F.CoverState cluster → Type
  | done (S : F.CoverState cluster) (empty : S.alive = ∅) : CoverProcess a gamma S
  | step {S : F.CoverState cluster} (B : F.CoverBall cluster a gamma S)
      (tail : CoverProcess a gamma B.nextState) : CoverProcess a gamma S

theorem coverProcess_exists (a : K → ℝ) (ha : ∀ c, 0 ≤ a c)
    (gamma : ℝ) (hg : 1 < gamma) (S : F.CoverState cluster) :
    Nonempty (F.CoverProcess cluster a gamma S) := by
  generalize hn : S.alive.card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases he : S.alive = ∅
    · exact ⟨.done S he⟩
    · obtain ⟨B⟩ := F.coverBall_exists cluster a ha gamma hg S (Finset.nonempty_iff_ne_empty.mpr he)
      obtain ⟨tail⟩ := ih B.nextState.alive.card (by rw [← hn]; exact B.next_alive_lt)
        B.nextState rfl
      exact ⟨.step B tail⟩

def coverProcess (a : K → ℝ) (ha : ∀ c, 0 ≤ a c) (gamma : ℝ) (hg : 1 < gamma)
    (S : F.CoverState cluster) : F.CoverProcess cluster a gamma S :=
  Classical.choice (F.coverProcess_exists cluster a ha gamma hg S)

namespace CoverProcess
variable {F cluster} {a : K → ℝ} {gamma : ℝ} {S : F.CoverState cluster}

def balls : {S : F.CoverState cluster} → F.CoverProcess cluster a gamma S →
    List ((T : F.CoverState cluster) × F.CoverBall cluster a gamma T)
  | _, .done _ _ => []
  | _, .step B tail => ⟨_,B⟩ :: tail.balls

theorem ball_alive_subset (P : F.CoverProcess cluster a gamma S)
    (entry : (T : F.CoverState cluster) × F.CoverBall cluster a gamma T)
    (he : entry ∈ P.balls) : entry.1.alive ⊆ S.alive := by
  induction P with
  | done S empty => simp [balls] at he
  | @step S B tail ih =>
    rcases List.mem_cons.mp he with he | he
    · subst entry; exact Finset.Subset.refl _
    · exact (ih he).trans B.next_alive_subset

theorem ball_trees_subset (P : F.CoverProcess cluster a gamma S)
    (entry : (T : F.CoverState cluster) × F.CoverBall cluster a gamma T)
    (he : entry ∈ P.balls) : entry.1.trees ⊆ S.trees := by
  induction P with
  | done S empty => simp [balls] at he
  | @step S B tail ih =>
    rcases List.mem_cons.mp he with he | he
    · subst entry; exact Finset.Subset.refl _
    · exact (ih he).trans Finset.sdiff_subset

theorem inner_subset (P : F.CoverProcess cluster a gamma S)
    (entry : (T : F.CoverState cluster) × F.CoverBall cluster a gamma T)
    (he : entry ∈ P.balls) : entry.2.inner ⊆ S.alive :=
  entry.2.inner_subset.trans (P.ball_alive_subset entry he)

theorem inner_pairwise_disjoint (P : F.CoverProcess cluster a gamma S) :
    P.balls.Pairwise (fun B E => Disjoint B.2.inner E.2.inner) := by
  induction P with
  | done S empty => simp [balls]
  | @step S B tail ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih⟩
    intro entry he
    exact B.inner_disjoint_next.mono_right (tail.inner_subset entry he)

theorem removed_pairwise_disjoint (P : F.CoverProcess cluster a gamma S) :
    P.balls.Pairwise (fun B E => Disjoint B.2.removed E.2.removed) := by
  induction P with
  | done S empty => simp [balls]
  | @step S B tail ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih⟩
    intro entry he
    apply Finset.disjoint_left.mpr
    intro t ht he'
    have hn := tail.ball_trees_subset entry he ((Finset.mem_filter.mp he').1)
    exact (Finset.mem_sdiff.mp hn).2 ht

theorem length_le (P : F.CoverProcess cluster a gamma S) :
    P.balls.length ≤ S.alive.card := by
  induction P with
  | done S empty => simp [balls]
  | @step S B tail ih =>
    change tail.balls.length + 1 ≤ S.alive.card
    have h := B.next_alive_lt
    omega

theorem tree_covered (P : F.CoverProcess cluster a gamma S)
    (t : Fin F.count) (ht : t ∈ S.trees) :
    ∃ entry ∈ P.balls, t ∈ entry.2.removed := by
  induction P with
  | done S empty =>
    obtain ⟨x⟩ := (F.isTree t).connected.nonempty
    have hx := S.contained t ht x
    simp [empty] at hx
  | @step S B tail ih =>
    by_cases hb : t ∈ B.removed
    · exact ⟨⟨S,B⟩,List.mem_cons_self,hb⟩
    · obtain ⟨entry,he,hremoved⟩ := ih (Finset.mem_sdiff.mpr ⟨ht,hb⟩)
      exact ⟨entry,List.mem_cons_of_mem _ he,hremoved⟩

theorem cluster_covered (P : F.CoverProcess cluster a gamma S)
    (c : K) (hc : c ∈ S.alive) : ∃ entry ∈ P.balls, c ∈ entry.2.inner := by
  induction P with
  | done S empty => simp [empty] at hc
  | @step S B tail ih =>
    by_cases hb : c ∈ B.inner
    · exact ⟨⟨S,B⟩,List.mem_cons_self,hb⟩
    · obtain ⟨entry,he,hinner⟩ := ih (Finset.mem_sdiff.mpr ⟨hc,hb⟩)
      exact ⟨entry,List.mem_cons_of_mem _ he,hinner⟩

def outerMass (P : F.CoverProcess cluster a gamma S) : ℝ :=
  (P.balls.map fun entry => ∑ c ∈ entry.2.outer, a c).sum

theorem outerMass_le (P : F.CoverProcess cluster a gamma S) :
    P.outerMass ≤ gamma * (∑ c ∈ S.alive, a c) := by
  induction P with
  | done S empty => simp [outerMass,balls,empty]
  | @step S B tail ih =>
    change (∑ c ∈ B.outer, a c) + tail.outerMass ≤ _
    have hsplit : (∑ c ∈ B.nextState.alive, a c) + (∑ c ∈ B.inner, a c) =
        ∑ c ∈ S.alive, a c := Finset.sum_sdiff B.inner_subset
    have hscaled := congrArg (fun x : ℝ => gamma * x) hsplit
    have hgrowth := B.growth
    change (∑ c ∈ B.outer, a c) ≤ gamma * (∑ c ∈ B.inner, a c) at hgrowth
    nlinarith

theorem removed_tree_outer (P : F.CoverProcess cluster a gamma S)
    (t : Fin F.count) (ht : t ∈ S.trees) :
    ∃ entry ∈ P.balls, t ∈ entry.2.removed ∧
      ∀ x : Fin (F.occCount t), cluster (F.occurrence t x) ∈ entry.2.outer := by
  obtain ⟨entry,he,hremoved⟩ := P.tree_covered t ht
  exact ⟨entry,he,hremoved,entry.2.removed_outer t hremoved⟩

def entry (P : F.CoverProcess cluster a gamma S) (i : Fin P.balls.length) := P.balls.get i

theorem entry_mem (P : F.CoverProcess cluster a gamma S) (i : Fin P.balls.length) :
    P.entry i ∈ P.balls := List.mem_iff_get.mpr ⟨i,rfl⟩

theorem assigned_index_exists (P : F.CoverProcess cluster a gamma S)
    (t : Fin F.count) (ht : t ∈ S.trees) :
    ∃ i : Fin P.balls.length, t ∈ (P.entry i).2.removed := by
  obtain ⟨B,hB,htB⟩ := P.tree_covered t ht
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hB
  exact ⟨i,htB⟩

def assignedIndex (P : F.CoverProcess cluster a gamma S)
    (t : Fin F.count) (ht : t ∈ S.trees) : Fin P.balls.length :=
  Classical.choose (P.assigned_index_exists t ht)

theorem assignedIndex_spec (P : F.CoverProcess cluster a gamma S)
    (t : Fin F.count) (ht : t ∈ S.trees) :
    t ∈ (P.entry (P.assignedIndex t ht)).2.removed :=
  Classical.choose_spec (P.assigned_index_exists t ht)

theorem assignedIndex_outer (P : F.CoverProcess cluster a gamma S)
    (t : Fin F.count) (ht : t ∈ S.trees) (x : Fin (F.occCount t)) :
    cluster (F.occurrence t x) ∈ (P.entry (P.assignedIndex t ht)).2.outer :=
  (P.entry (P.assignedIndex t ht)).2.removed_outer t (P.assignedIndex_spec t ht) x

theorem removed_indices_disjoint (P : F.CoverProcess cluster a gamma S)
    (i j : Fin P.balls.length) (hne : i ≠ j) :
    Disjoint (P.entry i).2.removed (P.entry j).2.removed := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (List.pairwise_iff_get.mp P.removed_pairwise_disjoint) i j h
  · exact ((List.pairwise_iff_get.mp P.removed_pairwise_disjoint) j i h).symm

theorem assignedIndex_unique (P : F.CoverProcess cluster a gamma S)
    (t : Fin F.count) (ht : t ∈ S.trees) (i : Fin P.balls.length)
    (hi : t ∈ (P.entry i).2.removed) : i = P.assignedIndex t ht := by
  by_contra hne
  exact Finset.disjoint_left.mp (P.removed_indices_disjoint i (P.assignedIndex t ht) hne)
    hi (P.assignedIndex_spec t ht)

theorem sum_outer_activity (P : F.CoverProcess cluster a gamma S) :
    (∑ i : Fin P.balls.length, ∑ c ∈ (P.entry i).2.outer, a c) ≤
      gamma * (∑ c ∈ S.alive, a c) := by
  have h := P.outerMass_le
  unfold outerMass at h
  rw [← List.ofFn_get P.balls, List.map_ofFn, List.sum_ofFn] at h
  exact h

end CoverProcess

def initialCoverState (bucket : Finset (Fin F.count)) : F.CoverState cluster where
  alive := Finset.univ
  trees := bucket
  contained _ _ _ := Finset.mem_univ _

def bucketCover (bucket : Finset (Fin F.count)) (a : K → ℝ) (ha : ∀ c, 0 ≤ a c)
    (gamma : ℝ) (hg : 1 < gamma) :
    F.CoverProcess cluster a gamma (F.initialCoverState cluster bucket) :=
  F.coverProcess cluster a ha gamma hg (F.initialCoverState cluster bucket)

theorem crossingPairs_mono (small large : Finset (Fin F.count)) (h : small ⊆ large)
    (c : K) : F.crossingPairs small cluster c ⊆ F.crossingPairs large cluster c := by
  intro e he
  obtain ⟨hu,ht,hs,hd⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hu,h ht,hs,hd⟩

theorem activityNN_mono (small large : Finset (Fin F.count)) (h : small ⊆ large)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (c : K) :
    F.activityNN small cluster price hp c ≤ F.activityNN large cluster price hp c :=
  Finset.sup_mono (F.crossingPairs_mono cluster small large h c)

theorem CoverProcess.remaining_activity_le {a : K → ℝ} {gamma : ℝ}
    {S : F.CoverState cluster} (P : F.CoverProcess cluster a gamma S)
    (i : Fin P.balls.length) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (c : K) :
    F.activityNN (P.entry i).1.trees cluster price hp c ≤
      F.activityNN S.trees cluster price hp c :=
  F.activityNN_mono cluster _ _ (P.ball_trees_subset _ (P.entry_mem i)) price hp c

def activityBucketCover (bucket : Finset (Fin F.count)) (price : C → ℝ)
    (hp : ∀ c, 0 ≤ price c) (gamma : ℝ) (hg : 1 < gamma) :=
  F.bucketCover cluster bucket (fun c => (F.activityNN bucket cluster price hp c : ℝ))
    (fun c => (F.activityNN bucket cluster price hp c).property) gamma hg

theorem activityBucketCover_budget (bucket : Finset (Fin F.count)) (price : C → ℝ)
    (hp : ∀ c, 0 ≤ price c) (gamma : ℝ) (hg : 1 < gamma) :
    let P := F.activityBucketCover cluster bucket price hp gamma hg
    (∑ i : Fin P.balls.length, ∑ c ∈ (P.entry i).2.outer,
      (F.activityNN (P.entry i).1.trees cluster price hp c : ℝ)) ≤
      gamma * ∑ c : K, (F.activityNN bucket cluster price hp c : ℝ) := by
  dsimp only
  let P := F.activityBucketCover cluster bucket price hp gamma hg
  calc
    _ ≤ ∑ i : Fin P.balls.length, ∑ c ∈ (P.entry i).2.outer,
        (F.activityNN bucket cluster price hp c : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro c _
      exact P.remaining_activity_le F cluster i price hp c
    _ ≤ _ := P.sum_outer_activity

#print axioms coverProcess_exists
#print axioms CoverProcess.outerMass_le
#print axioms CoverProcess.assignedIndex_outer
#print axioms activityBucketCover_budget
end TreeFamily
end
end BuyAtBulkTight.Spanner
