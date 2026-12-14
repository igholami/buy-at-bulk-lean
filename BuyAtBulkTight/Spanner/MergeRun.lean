import BuyAtBulkTight.Spanner.MergeStep
import BuyAtBulkTight.Spanner.LengthBuckets

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
namespace TreeFamily
variable {C : Type} [Fintype C] [DecidableEq C] (F : TreeFamily C)

inductive MergeRun (price allowance : C → ℝ) (length : F.Link → ℝ)
    (hp : ∀ c, 0 ≤ price c) (P : ℝ) :
    {previous : ℝ} → F.MergeState price allowance length hp previous P → List ℝ → Type
  | nil {previous} (S : F.MergeState price allowance length hp previous P) : MergeRun price allowance length hp P S []
  | step {previous} {S : F.MergeState price allowance length hp previous P}
      {levels : List ℝ} (W : ℝ) (hW : 0 ≤ W) (hspace : 6*previous ≤ W)
      (next : F.MergeState price allowance length hp W P)
      (included : S.selected ⊆ next.selected) (activity : ℝ)
      (computed : activity = ∑ c, (F.activityNN (F.lengthBucket W) S.cluster price hp c : ℝ))
      (decrease : activity ≤ 2*(potential S.cluster price hp - potential next.cluster price hp))
      (rest : MergeRun price allowance length hp P next levels) :
      MergeRun price allowance length hp P S (W :: levels)

namespace MergeRun
variable {F} {price allowance : C → ℝ} {length : F.Link → ℝ}
  {hp : ∀ c, 0 ≤ price c} {P previous : ℝ}
  {S : F.MergeState price allowance length hp previous P} {levels : List ℝ}

def totalActivity : {previous : ℝ} → {S : F.MergeState price allowance length hp previous P} →
    {levels : List ℝ} → F.MergeRun price allowance length hp P S levels → ℝ
  | _,_,_,.nil _ => 0
  | _,_,_,.step _ _ _ _ _ activity _ _ rest => activity + rest.totalActivity

noncomputable def finalPotential : {previous : ℝ} → {S : F.MergeState price allowance length hp previous P} →
    {levels : List ℝ} → F.MergeRun price allowance length hp P S levels → ℝ
  | _,S,_,.nil _ => potential S.cluster price hp
  | _,_,_,.step _ _ _ _ _ _ _ _ rest => rest.finalPotential

def finalSelected : {previous : ℝ} → {S : F.MergeState price allowance length hp previous P} →
    {levels : List ℝ} → F.MergeRun price allowance length hp P S levels → Finset F.Link
  | _,S,_,.nil _ => S.selected
  | _,_,_,.step _ _ _ _ _ _ _ _ rest => rest.finalSelected

theorem finalPotential_nonneg (run : F.MergeRun price allowance length hp P S levels) :
    0 ≤ run.finalPotential := by
  induction run with
  | nil S => exact Finset.sum_nonneg (fun c _ => (clusterMaximum S.cluster price hp c).property)
  | step W hW hspace next included activity computed decrease rest ih => exact ih

theorem activity_le_drop (run : F.MergeRun price allowance length hp P S levels) :
    run.totalActivity ≤ 2*(potential S.cluster price hp - run.finalPotential) := by
  induction run with
  | nil S => simp [totalActivity,finalPotential]
  | step W hW hspace next included activity computed decrease rest ih =>
    simp only [totalActivity,finalPotential]
    linarith

theorem selected_included (run : F.MergeRun price allowance length hp P S levels) :
    S.selected ⊆ run.finalSelected := by
  induction run with
  | nil S => exact Finset.Subset.refl _
  | step W hW hspace next included activity computed decrease rest ih => exact included.trans ih

theorem buying_le (run : F.MergeRun price allowance length hp P S levels) :
    (∑ e ∈ run.finalSelected, F.bottleneck price e) ≤ P - run.finalPotential := by
  induction run with
  | nil S => exact S.buying_bound
  | step W hW hspace next included activity computed decrease rest ih => exact ih

end MergeRun

theorem mergeRun_exists (price allowance : C → ℝ) (length : F.Link → ℝ)
    (hp : ∀ c, 0 ≤ price c) {P previous : ℝ}
    (S : F.MergeState price allowance length hp previous P)
    (levels : List ℝ) (hprevious : 0 ≤ previous)
    (hnonneg : ∀ W ∈ levels, 0 ≤ W)
    (hspacing : levels.Pairwise (fun W U => 6*W ≤ U))
    (hfirst : ∀ W ∈ levels, 6*previous ≤ W)
    (hallow : ∀ t x, allowance (F.occurrence t x) ≤ F.label t)
    (hlink : ∀ e : F.Link,
      length e ≤ 3*F.label e.1 + allowance (F.source e) + allowance (F.target e)) :
    Nonempty (F.MergeRun price allowance length hp P S levels) := by
  induction levels generalizing previous with
  | nil => exact ⟨.nil S⟩
  | cons W levels ih =>
    have hW := hnonneg W (by simp)
    have hspace := hfirst W (by simp)
    obtain ⟨next,hincluded,hdecrease⟩ := nextMergeState_exists S W hprevious hspace (F.lengthBucket W)
      (by
        intro t ht x
        have hh := hallow t x
        rwa [(F.mem_lengthBucket t W).mp ht] at hh)
      (by
        intro e he
        have hh := hlink e
        rwa [(F.mem_lengthBucket e.1 W).mp he] at hh)
    have hpair := List.pairwise_cons.mp hspacing
    obtain ⟨rest⟩ := ih next hW (fun U hU => hnonneg U (by simp [hU])) hpair.2 hpair.1
    exact ⟨.step W hW hspace next hincluded
      (∑ c, (F.activityNN (F.lengthBucket W) S.cluster price hp c : ℝ)) rfl hdecrease rest⟩

theorem fullMergeRun_exists (price allowance : C → ℝ) (length : F.Link → ℝ)
    (hp : ∀ c, 0 ≤ price c) (hlabel : ∀ t, 0 ≤ F.label t)
    (hspacing : ∀ s t, F.label s < F.label t → 6*F.label s ≤ F.label t)
    (hallow : ∀ t x, allowance (F.occurrence t x) ≤ F.label t)
    (hlink : ∀ e : F.Link,
      length e ≤ 3*F.label e.1 + allowance (F.source e) + allowance (F.target e)) :
    ∃ run : F.MergeRun price allowance length hp (∑ c, price c)
        (F.initialMergeState price allowance length hp) F.lengthLevels,
      run.totalActivity ≤ 2*∑ c, price c ∧
      (∑ e ∈ run.finalSelected, F.bottleneck price e) ≤ ∑ c, price c := by
  obtain ⟨run⟩ := F.mergeRun_exists price allowance length hp
    (F.initialMergeState price allowance length hp) F.lengthLevels (by norm_num)
    (F.lengthLevels_nonneg hlabel) (F.lengthLevels_separated hspacing)
    (by simpa using F.lengthLevels_nonneg hlabel) hallow hlink
  have ha := run.activity_le_drop
  have hb := run.buying_le
  have hn := run.finalPotential_nonneg
  change run.totalActivity ≤ 2*(potential id price hp - run.finalPotential) at ha
  rw [potential_id] at ha
  exact ⟨run,by linarith,by linarith⟩

end TreeFamily
end BuyAtBulkTight.Spanner
