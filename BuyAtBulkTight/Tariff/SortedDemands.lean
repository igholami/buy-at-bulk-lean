import BuyAtBulkTight.Tariff.QueryMenus
import Mathlib.Data.Fin.Tuple.Sort

/-! Removing the order convention from the query-menu theorems. -/
noncomputable section
namespace BuyAtBulkTight.Tariff
open scoped BigOperators

def orderedDemands {h : ℕ} (demand : Fin h → ℝ) (positive : ∀ i, 0 < demand i) : OrderedDemands h where
  value n := if hn : n < h then demand (Tuple.sort demand ⟨n,hn⟩) else 0
  positive i hi := by simp only [dite_eq_left hi]; exact positive _
  monotone i j hij hj := by
    have hi : i < h := hij.trans_lt hj
    simp only [dite_eq_left hi,dite_eq_left hj]
    exact Tuple.monotone_sort demand (show (⟨i,hi⟩ : Fin h) ≤ ⟨j,hj⟩ from hij)

namespace orderedDemands
variable {h : ℕ} (demand : Fin h → ℝ) (positive : ∀ i, 0 < demand i)

@[simp] theorem value_at (j : Fin h) :
    (orderedDemands demand positive).value j.val = demand (Tuple.sort demand j) := by
  simp [Tariff.orderedDemands,j.isLt]

theorem total : demandPrefix (orderedDemands demand positive).value h = ∑ i, demand i := by
  unfold demandPrefix
  rw [Finset.sum_range]
  simp only [value_at]
  exact Equiv.sum_comp (Tuple.sort demand) demand

def subset (S : Finset (Fin h)) : Finset ℕ := S.image (fun i => ((Tuple.sort demand).symm i).val)

theorem subset_range (S : Finset (Fin h)) : subset demand S ⊆ Finset.range h := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_range.mpr ((Tuple.sort demand).symm i).isLt

theorem subset_load (S : Finset (Fin h)) :
    (∑ j ∈ subset demand S, (orderedDemands demand positive).value j) = ∑ i ∈ S, demand i := by
  classical
  unfold subset
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i _
    rw [value_at,Equiv.apply_symm_apply]
  · intro a _ b _ hab
    exact (Tuple.sort demand).symm.injective (Fin.ext hab)

end orderedDemands

/-- An arbitrary positive demand vector admits a nonempty affine menu
with linearly many options and concave approximation factor `1+1/c`. -/
theorem concave_menu_for_demands {h c : ℕ} (hh : 0 < h) (hc : 0 < c)
    (demand : Fin h → ℝ) (positive : ∀ i, 0 < demand i)
    {C : ℝ → ℝ} (h0 : C 0 = 0)
    (mono : MonotoneOn C (Set.Icc 0 (∑ i, demand i)))
    (concave : ConcaveOn ℝ (Set.Icc 0 (∑ i, demand i)) C) :
    ∃ M : IndexedMenu, M.count ≤ h * (c+1) + 1 ∧
      ∀ S : Finset (Fin h), C (∑ i ∈ S, demand i) ≤ M.value (∑ i ∈ S, demand i) ∧
        M.value (∑ i ∈ S, demand i) ≤ (1 + 1/(c : ℝ)) * C (∑ i ∈ S, demand i) := by
  let d := orderedDemands demand positive
  have mt : MonotoneOn C (Set.Icc 0 (demandPrefix d.value h)) := by
    simpa only [d,orderedDemands.total] using mono
  have ct : ConcaveOn ℝ (Set.Icc 0 (demandPrefix d.value h)) C := by
    simpa only [d,orderedDemands.total] using concave
  obtain ⟨M,size,bound⟩ := d.concave_menu_exists hh hc h0 mt ct
  refine ⟨M,size,?_⟩
  intro S
  have b := bound (orderedDemands.subset demand S) (orderedDemands.subset_range demand S)
  simpa only [d,orderedDemands.subset_load] using b

/-- The same canonical queries give factor `2+1/c` for a subadditive tariff. -/
theorem subadditive_menu_for_demands {h c : ℕ} (hh : 0 < h) (hc : 0 < c)
    (demand : Fin h → ℝ) (positive : ∀ i, 0 < demand i)
    {C : ℝ → ℝ} (h0 : C 0 = 0)
    (mono : MonotoneOn C (Set.Icc 0 (∑ i, demand i)))
    (subadditive : SubadditiveOn (∑ i, demand i) C) :
    ∃ M : IndexedMenu, M.count ≤ h * (c+1) ∧
      ∀ S : Finset (Fin h), C (∑ i ∈ S, demand i) ≤ M.value (∑ i ∈ S, demand i) ∧
        M.value (∑ i ∈ S, demand i) ≤ (2 + 1/(c : ℝ)) * C (∑ i ∈ S, demand i) := by
  let d := orderedDemands demand positive
  have mt : MonotoneOn C (Set.Icc 0 (demandPrefix d.value h)) := by
    simpa only [d,orderedDemands.total] using mono
  have st : SubadditiveOn (demandPrefix d.value h) C := by
    simpa only [d,orderedDemands.total] using subadditive
  obtain ⟨M,size,bound⟩ := d.subadditive_menu_exists hh hc h0 mt st
  refine ⟨M,size,?_⟩
  intro S
  have b := bound (orderedDemands.subset demand S) (orderedDemands.subset_range demand S)
  simpa only [d,orderedDemands.subset_load] using b

end BuyAtBulkTight.Tariff
