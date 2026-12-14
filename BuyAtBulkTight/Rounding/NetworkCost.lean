import BuyAtBulkTight.Rounding.FinitePathLP
import Mathlib.Data.Finset.Union

/-! Buying the union of concrete walks with fixed residual prices. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open BuyAtBulkTight.Packing
open scoped BigOperators
variable {V E : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem support_price_le_walkCost (price : V → ℝ) (hp : ∀ v, 0 ≤ price v)
    {s t : V} (w : G.Walk s t) :
    (∑ v ∈ w.support.toFinset, price v) ≤ walkCost price w := by
  change (∑ v ∈ w.support.toFinset, price v) ≤ listCost price w.support
  generalize w.support = nodes
  induction nodes with
  | nil => simp [listCost]
  | cons v nodes ih =>
    rw [List.toFinset_cons, listCost_cons]
    by_cases hv : v ∈ nodes.toFinset
    · rw [Finset.insert_eq_of_mem hv]
      exact ih.trans (le_add_of_nonneg_left (hp v))
    · rw [Finset.sum_insert hv]
      exact add_le_add le_rfl ih

theorem union_price_le (price : V → ℝ) (hp : ∀ v, 0 ≤ price v) (S T : Finset V) :
    (∑ v ∈ S ∪ T, price v) ≤ (∑ v ∈ S, price v) + ∑ v ∈ T, price v := by
  have heq := Finset.sum_union_inter (f := price) (s₁ := S) (s₂ := T)
  have hpos : 0 ≤ ∑ v ∈ S ∩ T, price v := Finset.sum_nonneg (fun v _ => hp v)
  linarith

theorem biUnion_price_le (price : V → ℝ) (hp : ∀ v, 0 ≤ price v)
    (indices : Finset E) (nodes : E → Finset V) :
    (∑ v ∈ indices.biUnion nodes, price v) ≤ ∑ e ∈ indices, ∑ v ∈ nodes e, price v := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp
  | @insert e indices he ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert he]
    exact (union_price_le price hp _ _).trans (add_le_add le_rfl ih)

theorem residual_sum_eq_sdiff (price : V → ℝ) (S T : Finset V) :
    (∑ v ∈ T, residualPrice price S v) = ∑ v ∈ T \ S, price v := by
  rw [Finset.sdiff_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ S <;> simp [residualPrice, hv]

theorem purchase_union_eq (price : V → ℝ) (S T : Finset V) :
    (∑ v ∈ S ∪ T, price v) = (∑ v ∈ S, price v) + ∑ v ∈ T, residualPrice price S v := by
  rw [residual_sum_eq_sdiff]
  have hset : S ∪ T = S ∪ (T \ S) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hset, Finset.sum_union (show Disjoint S (T \ S) from
    Finset.disjoint_left.mpr (fun v hvS hv => (Finset.mem_sdiff.mp hv).2 hvS))]

theorem walkCost_toPath_le (price : V → ℝ) (hp : ∀ v, 0 ≤ price v)
    {s t : V} (w : G.Walk s t) : walkCost price w.toPath.val ≤ walkCost price w := by
  rw [pathCost_eq_sum]
  apply le_trans _ (support_price_le_walkCost price hp w)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro v hv
    exact List.mem_toFinset.mpr (w.support_toPath_subset_support (List.mem_toFinset.mp hv))
  · intro v _ _
    exact hp v

end BuyAtBulkTight.Rounding
