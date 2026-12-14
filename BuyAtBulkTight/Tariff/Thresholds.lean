import BuyAtBulkTight.Tariff.Costs
import BuyAtBulkTight.Tariff.Layers
import Mathlib.Algebra.BigOperators.Fin

/-! Linearly many query thresholds cover every positive subset demand. -/

noncomputable section
namespace BuyAtBulkTight.Tariff
open scoped BigOperators

structure OrderedDemands (h : ℕ) where
  value : ℕ → ℝ
  positive : ∀ i < h, 0 < value i
  monotone : ∀ i j, i ≤ j → j < h → value i ≤ value j

namespace OrderedDemands
variable {h : ℕ} (d : OrderedDemands h)

def lower (j : ℕ) : ℝ := max (d.value j) (demandPrefix d.value j)
def upper (j : ℕ) : ℝ := demandPrefix d.value (j + 1)

theorem prefix_nonneg {k : ℕ} (hk : k ≤ h) : 0 ≤ demandPrefix d.value k := by
  apply Finset.sum_nonneg
  intro i hi
  exact (d.positive i ((Finset.mem_range.mp hi).trans_le hk)).le

theorem lower_pos {j : ℕ} (hj : j < h) : 0 < d.lower j :=
  (d.positive j hj).trans_le (le_max_left _ _)

theorem lower_le_upper {j : ℕ} (hj : j < h) : d.lower j ≤ d.upper j := by
  unfold lower upper
  rw [demandPrefix_succ]
  exact max_le (by linarith [d.prefix_nonneg hj.le]) (by linarith [d.positive j hj])

theorem upper_le_twice_lower (j : ℕ) : d.upper j ≤ 2 * d.lower j := by
  unfold lower upper
  rw [demandPrefix_succ]
  linarith [le_max_left (d.value j) (demandPrefix d.value j),
    le_max_right (d.value j) (demandPrefix d.value j)]

theorem subset_le_total (S : Finset ℕ) (hS : S ⊆ Finset.range h) :
    (∑ i ∈ S, d.value i) ≤ demandPrefix d.value h := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hS
    (fun i hi _ => (d.positive i (Finset.mem_range.mp hi)).le)

/-- The first prefix reaching a subset load supplies an interval of
aspect ratio at most two, even when individual demands vary arbitrarily. -/
theorem positive_subset_covered (S : Finset ℕ) (hS : S ⊆ Finset.range h)
    (hpositive : 0 < ∑ i ∈ S, d.value i) :
    ∃ j < h, d.lower j ≤ ∑ i ∈ S, d.value i ∧ ∑ i ∈ S, d.value i ≤ d.upper j := by
  let u := ∑ i ∈ S, d.value i
  have reached : ∃ k, u ≤ demandPrefix d.value k := ⟨h, d.subset_le_total S hS⟩
  let k := Nat.find reached
  have kh : k ≤ h := Nat.find_min' reached (d.subset_le_total S hS)
  have upper : u ≤ demandPrefix d.value k := Nat.find_spec reached
  have kp : 0 < k := by
    by_contra hn
    have k0 : k = 0 := Nat.eq_zero_of_not_pos hn
    rw [k0, demandPrefix_zero] at upper
    exact (not_le_of_gt hpositive) upper
  have step : k - 1 + 1 = k := by omega
  have jh : k - 1 < h := by omega
  have below : demandPrefix d.value (k - 1) < u :=
    lt_of_not_ge (Nat.find_min reached (by omega : k - 1 < k))
  have large : ∃ i ∈ S, k - 1 ≤ i := by
    by_contra hn
    have small : S ⊆ Finset.range (k - 1) := by
      intro i hi
      apply Finset.mem_range.mpr
      by_contra hin
      exact hn ⟨i, hi, Nat.le_of_not_gt hin⟩
    have bound : u ≤ demandPrefix d.value (k - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg small
        (fun i hi _ => (d.positive i ((Finset.mem_range.mp hi).trans jh)).le)
    exact (not_le_of_gt below) bound
  obtain ⟨i, hi, hji⟩ := large
  have wi : d.value (k - 1) ≤ d.value i := d.monotone _ _ hji (Finset.mem_range.mp (hS hi))
  have iu : d.value i ≤ u := Finset.single_le_sum
    (fun q hq => (d.positive q (Finset.mem_range.mp (hS hq))).le) hi
  refine ⟨k - 1, jh, max_le (wi.trans iu) below.le, ?_⟩
  simpa only [OrderedDemands.upper, step] using upper

end OrderedDemands
end BuyAtBulkTight.Tariff
