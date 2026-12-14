import BuyAtBulkTight.Spanner.TreeFamily
import Mathlib.Data.Finset.Sort

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
namespace TreeFamily
variable {C : Type} (F : TreeFamily C)

noncomputable def lengthLevels : List ℝ :=
  (Finset.univ.image F.label).sort (· ≤ ·)

noncomputable def lengthBucket (W : ℝ) : Finset (Fin F.count) :=
  Finset.univ.filter (fun t => F.label t = W)

theorem mem_lengthLevels (W : ℝ) : W ∈ F.lengthLevels ↔ ∃ t, F.label t = W := by
  simp [lengthLevels]

theorem label_mem_lengthLevels (t : Fin F.count) : F.label t ∈ F.lengthLevels :=
  (F.mem_lengthLevels _).mpr ⟨t,rfl⟩

theorem lengthLevels_nodup : F.lengthLevels.Nodup := Finset.sort_nodup _ _

theorem lengthLevels_nonneg (h : ∀ t, 0 ≤ F.label t) : ∀ W ∈ F.lengthLevels, 0 ≤ W := by
  intro W hW
  obtain ⟨t,rfl⟩ := (F.mem_lengthLevels W).mp hW
  exact h t

theorem lengthLevels_separated
    (hspacing : ∀ s t, F.label s < F.label t → 6*F.label s ≤ F.label t) :
    F.lengthLevels.Pairwise (fun W U => 6*W ≤ U) := by
  have hsorted : F.lengthLevels.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  apply hsorted.imp_of_mem
  intro W U hW hU hlt
  obtain ⟨s,rfl⟩ := (F.mem_lengthLevels W).mp hW
  obtain ⟨t,rfl⟩ := (F.mem_lengthLevels U).mp hU
  exact hspacing s t hlt

@[simp] theorem mem_lengthBucket (t : Fin F.count) (W : ℝ) :
    t ∈ F.lengthBucket W ↔ F.label t = W := by simp [lengthBucket]

theorem lengthBucket_nonempty (W : ℝ) (h : W ∈ F.lengthLevels) :
    (F.lengthBucket W).Nonempty := by
  obtain ⟨t,ht⟩ := (F.mem_lengthLevels W).mp h
  exact ⟨t,(F.mem_lengthBucket t W).mpr ht⟩

theorem lengthBucket_disjoint (W U : ℝ) (h : W ≠ U) :
    Disjoint (F.lengthBucket W) (F.lengthBucket U) := by
  apply Finset.disjoint_left.mpr
  intro t ht hu
  exact h (((F.mem_lengthBucket t W).mp ht).symm.trans ((F.mem_lengthBucket t U).mp hu))

end TreeFamily
end BuyAtBulkTight.Spanner
