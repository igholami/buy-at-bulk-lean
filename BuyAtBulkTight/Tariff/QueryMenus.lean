import BuyAtBulkTight.Tariff.ConcaveMenu
import BuyAtBulkTight.Tariff.SubadditiveMenu
import BuyAtBulkTight.Tariff.MenuOperations
import Mathlib.Data.Fintype.EquivFin

/-! Actual menus with linearly many options, approximating every attainable load. -/
noncomputable section
namespace BuyAtBulkTight.Tariff
open scoped BigOperators

/-- A finite, nonempty menu with an explicit option count. -/
structure IndexedMenu where
  count : ℕ
  positive : 0 < count
  menu : FiniteMenu (Fin count)

namespace IndexedMenu
instance (M : IndexedMenu) : Nonempty (Fin M.count) := ⟨⟨0,M.positive⟩⟩
def value (M : IndexedMenu) (u : ℝ) : ℝ := M.menu.value u

def ofFinite {A : Type*} [Fintype A] [Nonempty A] (M : FiniteMenu A) : IndexedMenu where
  count := Fintype.card A
  positive := Fintype.card_pos
  menu := M.reindex (Fintype.equivFin A).symm

theorem ofFinite_value {A : Type*} [Fintype A] [Nonempty A] (M : FiniteMenu A)
    {u : ℝ} (hu : 0 ≤ u) : (ofFinite M).value u = M.value u := by
  exact M.reindex_value (Fintype.equivFin A).symm hu
end IndexedMenu

namespace OrderedDemands
variable {h : ℕ} (d : OrderedDemands h)

theorem subset_nonneg (S : Finset ℕ) (hS : S ⊆ Finset.range h) :
    0 ≤ ∑ i ∈ S, d.value i :=
  Finset.sum_nonneg (fun i hi => (d.positive i (Finset.mem_range.mp (hS hi))).le)

/-- Querying at most `h*(c+1)` positive loads gives a menu within
`2+1/c` of every attainable load for any nondecreasing subadditive tariff. -/
theorem subadditive_menu_exists {c : ℕ} (hh : 0 < h) (hc : 0 < c)
    {C : ℝ → ℝ} (h0 : C 0 = 0)
    (mono : MonotoneOn C (Set.Icc 0 (demandPrefix d.value h)))
    (subadditive : SubadditiveOn (demandPrefix d.value h) C) :
    ∃ M : IndexedMenu, M.count ≤ h * (c + 1) ∧
      ∀ S : Finset ℕ, S ⊆ Finset.range h →
        C (∑ i ∈ S, d.value i) ≤ M.value (∑ i ∈ S, d.value i) ∧
        M.value (∑ i ∈ S, d.value i) ≤ (2 + 1 / (c : ℝ)) * C (∑ i ∈ S, d.value i) := by
  classical
  let Q := d.querySet c
  have positive : ∀ t ∈ Q, 0 < t := fun _ ht => d.querySet_pos ht
  have bounded : ∀ t ∈ Q, t ≤ demandPrefix d.value h := fun _ ht => d.querySet_le_total hc ht
  letI : Nonempty {t : ℝ // t ∈ Q} := ⟨⟨demandPrefix d.value h,d.total_mem_querySet hc hh⟩⟩
  let M := subadditiveQueryMenu Q positive bounded h0 mono
  refine ⟨IndexedMenu.ofFinite M, ?_, ?_⟩
  · change Fintype.card {t : ℝ // t ∈ Q} ≤ _
    simpa only [Fintype.card_coe] using d.querySet_card c
  · intro S hS
    have hu := d.subset_nonneg S hS
    have huD := d.subset_le_total S hS
    rw [IndexedMenu.ofFinite_value M hu]
    refine ⟨subadditiveQueryMenu_dominates Q positive bounded h0 mono subadditive hu huD, ?_⟩
    by_cases hu0 : (∑ i ∈ S, d.value i) = 0
    · simp [hu0, h0]
    · obtain ⟨t,ht,_,htu,hut⟩ := d.querySet_covers hc S hS (lt_of_le_of_ne hu (Ne.symm hu0))
      exact subadditiveQueryMenu_approx Q positive bounded h0 mono hu huD ⟨t,ht,htu,hut⟩

/-- The consecutive secants through the queries, multiplied by `1+1/c`,
form an explicit menu that dominates a concave tariff and loses at most
that same factor on every attainable load. -/
theorem concave_menu_exists {c : ℕ} (hh : 0 < h) (hc : 0 < c)
    {C : ℝ → ℝ} (h0 : C 0 = 0)
    (mono : MonotoneOn C (Set.Icc 0 (demandPrefix d.value h)))
    (concave : ConcaveOn ℝ (Set.Icc 0 (demandPrefix d.value h)) C) :
    ∃ M : IndexedMenu, M.count ≤ h * (c + 1) + 1 ∧
      ∀ S : Finset ℕ, S ⊆ Finset.range h →
        C (∑ i ∈ S, d.value i) ≤ M.value (∑ i ∈ S, d.value i) ∧
        M.value (∑ i ∈ S, d.value i) ≤ (1 + 1 / (c : ℝ)) * C (∑ i ∈ S, d.value i) := by
  classical
  let Q := d.querySet c
  let knots := insert (0 : ℝ) Q
  have total_mem : demandPrefix d.value h ∈ Q := d.total_mem_querySet hc hh
  have total_pos : 0 < demandPrefix d.value h := d.querySet_pos total_mem
  have zero_mem : (0 : ℝ) ∈ knots := Finset.mem_insert_self _ _
  have total_knots : demandPrefix d.value h ∈ knots := Finset.mem_insert_of_mem total_mem
  have bounds : ∀ t ∈ knots, 0 ≤ t ∧ t ≤ demandPrefix d.value h := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨le_rfl,total_pos.le⟩
    · exact ⟨(d.querySet_pos ht).le,d.querySet_le_total hc ht⟩
  letI : Nonempty (AdjacentKnots knots) := AdjacentKnots.nonempty zero_mem total_knots total_pos
  let I := segmentMenu knots bounds h0 mono concave
  have scale_nonneg : 0 ≤ 1 + 1 / (c : ℝ) := by positivity
  let M := I.scale (1 + 1 / (c : ℝ)) scale_nonneg
  refine ⟨IndexedMenu.ofFinite M, ?_, ?_⟩
  · change Fintype.card (AdjacentKnots knots) ≤ _
    calc
      _ ≤ knots.card := AdjacentKnots.card_le knots
      _ ≤ Q.card + 1 := Finset.card_insert_le _ _
      _ ≤ h * (c + 1) + 1 := Nat.add_le_add_right (d.querySet_card c) 1
  · intro S hS
    have hu := d.subset_nonneg S hS
    have huD := d.subset_le_total S hS
    rw [IndexedMenu.ofFinite_value M hu]
    change C (∑ i ∈ S, d.value i) ≤ (I.scale _ scale_nonneg).value _ ∧ _
    rw [I.scale_value _ scale_nonneg hu]
    refine ⟨?_, mul_le_mul_of_nonneg_left
      (segmentMenu_le knots bounds h0 mono concave zero_mem total_knots hu huD) scale_nonneg⟩
    by_cases hu0 : (∑ i ∈ S, d.value i) = 0
    · simp [hu0, h0]
    · obtain ⟨t,ht,ht0,htu,hut⟩ := d.querySet_covers hc S hS (lt_of_le_of_ne hu (Ne.symm hu0))
      exact tariff_le_segmentMenu knots bounds h0 mono concave (by positivity) hu huD
        ⟨t,Finset.mem_insert_of_mem ht,ht0,htu,hut⟩

end OrderedDemands
end BuyAtBulkTight.Tariff
