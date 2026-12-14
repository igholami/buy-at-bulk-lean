import BuyAtBulkTight.Execution.ActualMergeForest

/-!
# Selected link identities form a simple forest

Acyclicity after projection to `SimpleGraph` would discard loops and parallel link
identities. The actual one-link-per-leaf construction has neither. This file retains
that stronger invariant through the same merge steps and cost estimates, so later
replacement of each selected link by its private middle path is justified for the
actual selected IDs, not merely for their simple-graph projection.
-/

namespace BuyAtBulkTight.Execution.MergeForest

open BuyAtBulkTight.Spanner
open scoped BigOperators

section Generic

variable {V K E : Type} [DecidableEq V] [DecidableEq K] [DecidableEq E]

def SameEnds (links : LinkSystem V E) (e f : E) : Prop :=
  (links.left e = links.left f ∧ links.right e = links.right f) ∨
    (links.left e = links.right f ∧ links.right e = links.left f)

theorem SameEnds.symm {links : LinkSystem V E} {e f : E}
    (h : SameEnds links e f) : SameEnds links f e := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨ha.symm, hb.symm⟩
  · exact Or.inr ⟨hb.symm, ha.symm⟩

structure SelectedSimple (links : LinkSystem V E) (selected : Finset E) : Prop where
  nonloop : ∀ e ∈ selected, links.left e ≠ links.right e
  unique : ∀ e ∈ selected, ∀ f ∈ selected, SameEnds links e f → e = f

theorem selectedSimple_empty (links : LinkSystem V E) : SelectedSimple links ∅ := by
  constructor <;> simp

variable (links : LinkSystem V E) (cluster : V → K) {leaves : Finset K}
    (center : K → K) (edge : leaves → E)
    (separated : ∀ v ∈ leaves, center v ∉ leaves)
    (endpoints : ∀ v : leaves,
      (cluster (links.left (edge v)) = v.val ∧ cluster (links.right (edge v)) = center v.val) ∨
      (cluster (links.right (edge v)) = v.val ∧ cluster (links.left (edge v)) = center v.val))

include separated endpoints

theorem star_link_cluster_ne (v : leaves) :
    cluster (links.left (edge v)) ≠ cluster (links.right (edge v)) := by
  have hout := separated v.val v.property
  have hin := v.property
  have hne : v.val ≠ center v.val := fun he => hout (he ▸ hin)
  rcases endpoints v with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
    exact hne
  · rw [ha, hb]
    exact hne.symm

theorem star_same_ends_leaf {v z : leaves} (he : SameEnds links (edge v) (edge z)) : v = z := by
  have hv := v.property
  have hcz := separated z.val z.property
  have hbad : v.val ≠ center z.val := fun hz => hcz (hz ▸ hv)
  apply Subtype.ext
  rcases endpoints v with ⟨va, vb⟩ | ⟨va, vb⟩
  · rcases endpoints z with ⟨za, zb⟩ | ⟨za, zb⟩
    · rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact va.symm.trans ((congrArg cluster ha).trans za)
      · exact False.elim (hbad (va.symm.trans ((congrArg cluster ha).trans zb)))
    · rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact False.elim (hbad (va.symm.trans ((congrArg cluster ha).trans zb)))
      · exact va.symm.trans ((congrArg cluster ha).trans za)
  · rcases endpoints z with ⟨za, zb⟩ | ⟨za, zb⟩
    · rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact False.elim (hbad (va.symm.trans ((congrArg cluster hb).trans zb)))
      · exact va.symm.trans ((congrArg cluster hb).trans za)
    · rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact va.symm.trans ((congrArg cluster hb).trans za)
      · exact False.elim (hbad (va.symm.trans ((congrArg cluster hb).trans zb)))

theorem old_new_not_same_ends {old : Finset E} (hsimple : SelectedSimple links old)
    (compatible : ∀ {a b}, (links.selectedGraph old).Adj a b → cluster a = cluster b)
    {e : E} (he : e ∈ old) (v : leaves) : ¬ SameEnds links e (edge v) := by
  have hold := compatible (a := links.left e) (b := links.right e)
    ⟨hsimple.nonloop e he, Or.inl ⟨e, he, rfl, rfl⟩⟩
  have hnew := star_link_cluster_ne links cluster center edge separated endpoints v
  intro hsame
  rcases hsame with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · apply hnew
    simpa only [ha, hb] using hold
  · apply hnew
    simpa only [ha, hb] using hold.symm

theorem star_union_selectedSimple {old : Finset E} (hsimple : SelectedSimple links old)
    (compatible : ∀ {a b}, (links.selectedGraph old).Adj a b → cluster a = cluster b) :
    SelectedSimple links (old ∪ Finset.univ.image edge) := by
  constructor
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact hsimple.nonloop e he
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
      exact fun h => star_link_cluster_ne links cluster center edge separated endpoints v
        (congrArg cluster h)
  · intro e he f hf hsame
    rcases Finset.mem_union.mp he with he | he <;>
      rcases Finset.mem_union.mp hf with hf | hf
    · exact hsimple.unique e he f hf hsame
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hf
      exact False.elim (old_new_not_same_ends links cluster center edge separated endpoints
        hsimple compatible he v hsame)
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
      exact False.elim (old_new_not_same_ends links cluster center edge separated endpoints
        hsimple compatible hf v hsame.symm)
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hf
      exact congrArg edge (star_same_ends_leaf links cluster center edge separated endpoints hsame)

end Generic

variable {C : Type} [Fintype C] [DecidableEq C] {F : TreeFamily C}
    {price allowance : C → ℝ} {length : F.Link → ℝ}
    {hp : ∀ c, 0 ≤ price c} {previous P : ℝ}

structure ExactStateForest (S : F.MergeState price allowance length hp previous P) : Prop where
  forest : StateForest S
  simple : SelectedSimple F.pointLinks S.selected

theorem initial_state_exact_forest (price allowance : C → ℝ) (length : F.Link → ℝ)
    (hp : ∀ c, 0 ≤ price c) : ExactStateForest (F.initialMergeState price allowance length hp) :=
  ⟨initial_state_forest price allowance length hp, selectedSimple_empty F.pointLinks⟩

theorem advanceWithStars_exact_forest
    (S : F.MergeState price allowance length hp previous P) (hforest : ExactStateForest S)
    (W : ℝ) (hprevious : 0 ≤ previous) (hspace : 6 * previous ≤ W)
    (bucket : Finset (Fin F.count))
    (hallow : ∀ t ∈ bucket, ∀ x, allowance (F.occurrence t x) ≤ W)
    (hlink : ∀ e : F.Link, e.1 ∈ bucket →
      length e ≤ 3 * W + allowance (F.source e) + allowance (F.target e))
    (leaves : Finset C)
    (hsep : ∀ c ∈ leaves, firstNeighbor (F.candidateOrder bucket S.cluster price hp) c ∉ leaves)
    (R : StarConnections (F.projectedLinks S.cluster) leaves
      (firstNeighbor (F.candidateOrder bucket S.cluster price hp)))
    (hselected : R.selected ⊆ F.candidateLinks bucket S.cluster price hp)
    (hcost : (∑ e ∈ R.selected, F.bottleneck price e) ≤
      TreeFamily.potential S.cluster price hp - TreeFamily.potential
        (mergeMap leaves (firstNeighbor (F.candidateOrder bucket S.cluster price hp)) ∘ S.cluster) price hp)
    (edge : leaves → F.Link) (hexact : R.selected = Finset.univ.image edge)
    (endpoints : ∀ v : leaves,
      (S.cluster (F.source (edge v)) = v.val ∧ S.cluster (F.target (edge v)) =
        firstNeighbor (F.candidateOrder bucket S.cluster price hp) v.val) ∨
      (S.cluster (F.target (edge v)) = v.val ∧ S.cluster (F.source (edge v)) =
        firstNeighbor (F.candidateOrder bucket S.cluster price hp) v.val)) :
    ExactStateForest (TreeFamily.advanceWithStars S W hprevious hspace bucket hallow hlink
      leaves hsep R hselected hcost) := by
  refine ⟨advanceWithStars_forest S hforest.forest W hprevious hspace bucket hallow hlink
    leaves hsep R hselected hcost edge hexact endpoints, ?_⟩
  change SelectedSimple F.pointLinks (S.selected ∪ R.selected)
  rw [hexact]
  exact star_union_selectedSimple F.pointLinks S.cluster
    (firstNeighbor (F.candidateOrder bucket S.cluster price hp)) edge hsep endpoints
    hforest.simple hforest.forest.compatible

theorem next_exact_forest_state_exists
    (S : F.MergeState price allowance length hp previous P) (hforest : ExactStateForest S)
    (W : ℝ) (hprevious : 0 ≤ previous) (hspace : 6 * previous ≤ W)
    (bucket : Finset (Fin F.count))
    (hallow : ∀ t ∈ bucket, ∀ x, allowance (F.occurrence t x) ≤ W)
    (hlink : ∀ e : F.Link, e.1 ∈ bucket →
      length e ≤ 3 * W + allowance (F.source e) + allowance (F.target e)) :
    ∃ next : F.MergeState price allowance length hp W P,
      ExactStateForest next ∧ S.selected ⊆ next.selected ∧
      (∑ c, (F.activityNN bucket S.cluster price hp c : ℝ)) ≤
        2 * (TreeFamily.potential S.cluster price hp - TreeFamily.potential next.cluster price hp) := by
  obtain ⟨leaves, hsep, hactivity, hcost⟩ := F.tree_star_merges bucket S.cluster price hp
  obtain ⟨R, edge, hexact, endpoints, hselected, hbuy⟩ :=
    exact_star_connections F bucket S.cluster price hp leaves hsep
  have hpot := actual_merged_potential S.cluster price hp leaves
    (firstNeighbor (F.candidateOrder bucket S.cluster price hp)) hsep
  have hprice : (∑ e ∈ R.selected, F.bottleneck price e) ≤
      TreeFamily.potential S.cluster price hp - TreeFamily.potential
        (mergeMap leaves (firstNeighbor (F.candidateOrder bucket S.cluster price hp)) ∘ S.cluster) price hp :=
    hbuy.trans (by simpa only [TreeFamily.potential, hpot] using hcost)
  let next := TreeFamily.advanceWithStars S W hprevious hspace bucket hallow hlink
    leaves hsep R hselected hprice
  refine ⟨next, advanceWithStars_exact_forest S hforest W hprevious hspace bucket hallow hlink
    leaves hsep R hselected hprice edge hexact endpoints, Finset.subset_union_left, ?_⟩
  change (∑ c, (F.activityNN bucket S.cluster price hp c : ℝ)) ≤
    2 * (TreeFamily.potential S.cluster price hp - TreeFamily.potential
      (mergeMap leaves (firstNeighbor (F.candidateOrder bucket S.cluster price hp)) ∘ S.cluster) price hp)
  simpa only [TreeFamily.potential, hpot] using hactivity

theorem exact_forest_mergeRun_exists
    (S : F.MergeState price allowance length hp previous P) (hforest : ExactStateForest S)
    (levels : List ℝ) (hprevious : 0 ≤ previous)
    (hnonneg : ∀ W ∈ levels, 0 ≤ W)
    (hspacing : levels.Pairwise (fun W U => 6 * W ≤ U))
    (hfirst : ∀ W ∈ levels, 6 * previous ≤ W)
    (hallow : ∀ t x, allowance (F.occurrence t x) ≤ F.label t)
    (hlink : ∀ e : F.Link,
      length e ≤ 3 * F.label e.1 + allowance (F.source e) + allowance (F.target e)) :
    ∃ run : F.MergeRun price allowance length hp P S levels,
      (F.pointLinks.selectedGraph run.finalSelected).IsAcyclic ∧
        SelectedSimple F.pointLinks run.finalSelected := by
  induction levels generalizing previous with
  | nil => exact ⟨.nil S, hforest.forest.acyclic, hforest.simple⟩
  | cons W levels ih =>
    have hW := hnonneg W (by simp)
    have hspace := hfirst W (by simp)
    obtain ⟨next, hnext, hincluded, hdecrease⟩ :=
      next_exact_forest_state_exists S hforest W hprevious hspace (F.lengthBucket W)
        (by intro t ht x; simpa only [(F.mem_lengthBucket t W).mp ht] using hallow t x)
        (by intro e he; simpa only [(F.mem_lengthBucket e.1 W).mp he] using hlink e)
    have hpair := List.pairwise_cons.mp hspacing
    obtain ⟨rest, hrest, hsimple⟩ := ih next hnext hW (fun U hU => hnonneg U (by simp [hU]))
      hpair.2 hpair.1
    exact ⟨.step W hW hspace next hincluded
      (∑ c, (F.activityNN (F.lengthBucket W) S.cluster price hp c : ℝ)) rfl hdecrease rest,
      hrest, hsimple⟩

theorem fullExactForestMergeRun_exists (price allowance : C → ℝ) (length : F.Link → ℝ)
    (hp : ∀ c, 0 ≤ price c) (hlabel : ∀ t, 0 ≤ F.label t)
    (hspacing : ∀ s t, F.label s < F.label t → 6 * F.label s ≤ F.label t)
    (hallow : ∀ t x, allowance (F.occurrence t x) ≤ F.label t)
    (hlink : ∀ e : F.Link,
      length e ≤ 3 * F.label e.1 + allowance (F.source e) + allowance (F.target e)) :
    ∃ run : F.MergeRun price allowance length hp (∑ c, price c)
        (F.initialMergeState price allowance length hp) F.lengthLevels,
      (F.pointLinks.selectedGraph run.finalSelected).IsAcyclic ∧
      SelectedSimple F.pointLinks run.finalSelected ∧
      run.totalActivity ≤ 2 * ∑ c, price c ∧
      (∑ e ∈ run.finalSelected, F.bottleneck price e) ≤ ∑ c, price c := by
  obtain ⟨run, hforest, hsimple⟩ := exact_forest_mergeRun_exists
    (F.initialMergeState price allowance length hp) (initial_state_exact_forest price allowance length hp)
    F.lengthLevels (by norm_num) (F.lengthLevels_nonneg hlabel)
    (F.lengthLevels_separated hspacing) (by simpa using F.lengthLevels_nonneg hlabel) hallow hlink
  have ha := run.activity_le_drop
  have hb := run.buying_le
  have hn := run.finalPotential_nonneg
  change run.totalActivity ≤ 2 * (TreeFamily.potential id price hp - run.finalPotential) at ha
  rw [TreeFamily.potential_id] at ha
  exact ⟨run, hforest, hsimple, by linarith, by linarith⟩

end BuyAtBulkTight.Execution.MergeForest
