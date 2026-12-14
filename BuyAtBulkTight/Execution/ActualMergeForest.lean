import BuyAtBulkTight.Execution.MergeForestInvariant
import BuyAtBulkTight.Spanner.MergeRun

/-!
# Retaining the actual merge forest in the paper's construction

The star witness is chosen by the existing `chosen_tree_link` rule. Its selected set
is exactly the image of one edge for each leaf, as in `selected_star_connections`.
The resulting `advanceWithStars` state retains all existing buying, diameter, and
potential proofs and additionally preserves the forest invariant. Thus the forest
is proved for a concrete run of the existing construction, not postulated for the
weaker abstract `MergeRun` interface.
-/

namespace BuyAtBulkTight.Execution.MergeForest

open BuyAtBulkTight.Spanner
open scoped BigOperators

private theorem oneLink_spoke {V E : Type} (links : LinkSystem V E) (e : E) (a b : V)
    (ends : (links.left e = a ∧ links.right e = b) ∨
      (links.right e = a ∧ links.left e = b)) :
    ∃ walk : SelectedLinkWalk links a b, walk.length ≤ 1 ∧ walk.used = [e] := by
  rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨.forward e (.nil _), by simp [SelectedLinkWalk.length], rfl⟩
  · exact ⟨.backward e (.nil _), by simp [SelectedLinkWalk.length], rfl⟩

variable {C : Type} [Fintype C] [DecidableEq C] (F : TreeFamily C)

theorem exact_star_connections (bucket : Finset (Fin F.count)) (cluster : C → C)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (leaves : Finset C)
    (hsep : ∀ v ∈ leaves, firstNeighbor (F.candidateOrder bucket cluster price hp) v ∉ leaves) :
    ∃ (R : StarConnections (F.projectedLinks cluster) leaves
        (firstNeighbor (F.candidateOrder bucket cluster price hp))) (edge : leaves → F.Link),
      R.selected = Finset.univ.image edge ∧
      (∀ v : leaves,
        (cluster (F.source (edge v)) = v.val ∧ cluster (F.target (edge v)) =
          firstNeighbor (F.candidateOrder bucket cluster price hp) v.val) ∨
        (cluster (F.target (edge v)) = v.val ∧ cluster (F.source (edge v)) =
          firstNeighbor (F.candidateOrder bucket cluster price hp) v.val)) ∧
      R.selected ⊆ F.candidateLinks bucket cluster price hp ∧
      (∑ e ∈ R.selected, F.bottleneck price e) ≤
        ∑ v ∈ leaves, firstActivity (F.candidateOrder bucket cluster price hp)
          (fun p => F.candidateWeight bucket cluster price hp p) v := by
  classical
  let order := F.candidateOrder bucket cluster price hp
  let center := firstNeighbor order
  have hwitness : ∀ v : leaves,
      ∃ e ∈ F.candidateLinks bucket cluster price hp,
        ((cluster (F.source e) = v.val ∧ cluster (F.target e) = center v.val) ∨
         (cluster (F.target e) = v.val ∧ cluster (F.source e) = center v.val)) ∧
        F.bottleneck price e ≤ firstActivity order
          (fun p => F.candidateWeight bucket cluster price hp p) v.val := by
    intro v
    apply F.chosen_tree_link bucket cluster price hp v.val
    intro he
    exact hsep v.val v.property (he.symm ▸ v.property)
  choose edge member endpoints affordable using hwitness
  let selected : Finset F.Link := Finset.univ.image edge
  have hspoke : ∀ v : leaves,
      ∃ walk : SelectedLinkWalk (F.projectedLinks cluster) v.val (center v.val),
        walk.length ≤ 1 ∧ walk.used = [edge v] :=
    fun v => oneLink_spoke (F.projectedLinks cluster) (edge v) v.val (center v.val) (endpoints v)
  choose spoke short used using hspoke
  let R : StarConnections (F.projectedLinks cluster) leaves center := {
    selected := selected
    spoke := spoke
    short := short
    supported := by
      intro v e he
      rw [used v] at he
      have heq : e = edge v := by simpa using he
      exact heq.symm ▸ Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩ }
  refine ⟨R, edge, rfl, endpoints, ?_, ?_⟩
  · intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    exact member v
  · have hsum : (∑ e ∈ selected, F.bottleneck price e) ≤
        ∑ v : leaves, F.bottleneck price (edge v) :=
      Finset.sum_image_le_of_nonneg (fun e _ => walkBottleneck_nonneg _ _)
    have hprice := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => affordable v)
    exact hsum.trans (by simpa only [Finset.sum_coe_sort] using hprice)

variable {F} {price allowance : C → ℝ} {length : F.Link → ℝ}
    {hp : ∀ c, 0 ≤ price c} {previous P : ℝ}

structure StateForest (S : F.MergeState price allowance length hp previous P) : Prop where
  acyclic : (F.pointLinks.selectedGraph S.selected).IsAcyclic
  compatible : ∀ {a b}, (F.pointLinks.selectedGraph S.selected).Adj a b → S.cluster a = S.cluster b

theorem initial_state_forest (price allowance : C → ℝ) (length : F.Link → ℝ)
    (hp : ∀ c, 0 ≤ price c) : StateForest (F.initialMergeState price allowance length hp) := by
  constructor
  · change (F.pointLinks.selectedGraph ∅).IsAcyclic
    rw [selectedGraph_empty]
    exact SimpleGraph.isAcyclic_bot
  · intro a b hab
    change (F.pointLinks.selectedGraph ∅).Adj a b at hab
    rw [selectedGraph_empty] at hab
    exact False.elim hab

theorem advanceWithStars_forest
    (S : F.MergeState price allowance length hp previous P) (hforest : StateForest S)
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
    StateForest (TreeFamily.advanceWithStars S W hprevious hspace bucket hallow hlink
      leaves hsep R hselected hcost) := by
  let center := firstNeighbor (F.candidateOrder bucket S.cluster price hp)
  let ends := fun v : leaves => (F.source (edge v), F.target (edge v))
  have hg : F.pointLinks.selectedGraph (S.selected ∪ R.selected) =
      F.pointLinks.selectedGraph S.selected ⊔ addedGraph Finset.univ ends := by
    rw [selectedGraph_union, hexact, selectedGraph_image]
    rfl
  constructor
  · change (F.pointLinks.selectedGraph (S.selected ∪ R.selected)).IsAcyclic
    rw [hg]
    exact star_additions_acyclic center S.cluster ends _ hforest.acyclic
      hforest.compatible hsep endpoints Finset.univ
  · intro a b hab
    change mergeMap leaves center (S.cluster a) = mergeMap leaves center (S.cluster b)
    have hc := star_compatible center S.cluster ends _ hforest.compatible hsep endpoints
      Finset.univ (a := a) (b := b)
    rw [processed_univ] at hc
    apply hc
    rw [← hg]
    exact hab

theorem next_forest_state_exists
    (S : F.MergeState price allowance length hp previous P) (hforest : StateForest S)
    (W : ℝ) (hprevious : 0 ≤ previous) (hspace : 6 * previous ≤ W)
    (bucket : Finset (Fin F.count))
    (hallow : ∀ t ∈ bucket, ∀ x, allowance (F.occurrence t x) ≤ W)
    (hlink : ∀ e : F.Link, e.1 ∈ bucket →
      length e ≤ 3 * W + allowance (F.source e) + allowance (F.target e)) :
    ∃ next : F.MergeState price allowance length hp W P,
      StateForest next ∧ S.selected ⊆ next.selected ∧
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
  refine ⟨next, advanceWithStars_forest S hforest W hprevious hspace bucket hallow hlink
    leaves hsep R hselected hprice edge hexact endpoints, Finset.subset_union_left, ?_⟩
  change (∑ c, (F.activityNN bucket S.cluster price hp c : ℝ)) ≤
    2 * (TreeFamily.potential S.cluster price hp - TreeFamily.potential
      (mergeMap leaves (firstNeighbor (F.candidateOrder bucket S.cluster price hp)) ∘ S.cluster) price hp)
  simpa only [TreeFamily.potential, hpot] using hactivity

theorem forest_mergeRun_exists
    (S : F.MergeState price allowance length hp previous P) (hforest : StateForest S)
    (levels : List ℝ) (hprevious : 0 ≤ previous)
    (hnonneg : ∀ W ∈ levels, 0 ≤ W)
    (hspacing : levels.Pairwise (fun W U => 6 * W ≤ U))
    (hfirst : ∀ W ∈ levels, 6 * previous ≤ W)
    (hallow : ∀ t x, allowance (F.occurrence t x) ≤ F.label t)
    (hlink : ∀ e : F.Link,
      length e ≤ 3 * F.label e.1 + allowance (F.source e) + allowance (F.target e)) :
    ∃ run : F.MergeRun price allowance length hp P S levels,
      (F.pointLinks.selectedGraph run.finalSelected).IsAcyclic := by
  induction levels generalizing previous with
  | nil => exact ⟨.nil S, hforest.acyclic⟩
  | cons W levels ih =>
    have hW := hnonneg W (by simp)
    have hspace := hfirst W (by simp)
    obtain ⟨next, hnext, hincluded, hdecrease⟩ :=
      next_forest_state_exists S hforest W hprevious hspace (F.lengthBucket W)
        (by intro t ht x; simpa only [(F.mem_lengthBucket t W).mp ht] using hallow t x)
        (by intro e he; simpa only [(F.mem_lengthBucket e.1 W).mp he] using hlink e)
    have hpair := List.pairwise_cons.mp hspacing
    obtain ⟨rest, hrest⟩ := ih next hnext hW (fun U hU => hnonneg U (by simp [hU]))
      hpair.2 hpair.1
    exact ⟨.step W hW hspace next hincluded
      (∑ c, (F.activityNN (F.lengthBucket W) S.cluster price hp c : ℝ)) rfl hdecrease rest, hrest⟩

theorem fullForestMergeRun_exists (price allowance : C → ℝ) (length : F.Link → ℝ)
    (hp : ∀ c, 0 ≤ price c) (hlabel : ∀ t, 0 ≤ F.label t)
    (hspacing : ∀ s t, F.label s < F.label t → 6 * F.label s ≤ F.label t)
    (hallow : ∀ t x, allowance (F.occurrence t x) ≤ F.label t)
    (hlink : ∀ e : F.Link,
      length e ≤ 3 * F.label e.1 + allowance (F.source e) + allowance (F.target e)) :
    ∃ run : F.MergeRun price allowance length hp (∑ c, price c)
        (F.initialMergeState price allowance length hp) F.lengthLevels,
      (F.pointLinks.selectedGraph run.finalSelected).IsAcyclic ∧
      run.totalActivity ≤ 2 * ∑ c, price c ∧
      (∑ e ∈ run.finalSelected, F.bottleneck price e) ≤ ∑ c, price c := by
  obtain ⟨run, hforest⟩ := forest_mergeRun_exists
    (F.initialMergeState price allowance length hp) (initial_state_forest price allowance length hp)
    F.lengthLevels (by norm_num) (F.lengthLevels_nonneg hlabel)
    (F.lengthLevels_separated hspacing) (by simpa using F.lengthLevels_nonneg hlabel) hallow hlink
  have ha := run.activity_le_drop
  have hb := run.buying_le
  have hn := run.finalPotential_nonneg
  change run.totalActivity ≤ 2 * (TreeFamily.potential id price hp - run.finalPotential) at ha
  rw [TreeFamily.potential_id] at ha
  exact ⟨run, hforest, by linarith, by linarith⟩

end BuyAtBulkTight.Execution.MergeForest
