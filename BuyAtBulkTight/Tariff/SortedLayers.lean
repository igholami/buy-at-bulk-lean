import BuyAtBulkTight.Tariff.SplitWeights
import Mathlib.Data.Fin.Tuple.Sort

/-! Constructing the layer order from the actual commodity throughputs. -/

noncomputable section
namespace BuyAtBulkTight.Tariff

open scoped BigOperators

def descendingOrder {h : ℕ} (z : Fin h → ℝ) : Equiv.Perm (Fin h) :=
  Tuple.sort (fun i => -z i)

theorem descendingOrder_antitone {h : ℕ} (z : Fin h → ℝ) :
    Antitone (z ∘ descendingOrder z) := by
  intro i j hij
  have h := Tuple.monotone_sort (fun i => -z i) hij
  simpa only [descendingOrder, Function.comp_apply, neg_le_neg_iff] using h

def sortedLayers {h : ℕ} (z demand : Fin h → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (hd : ∀ i, 0 < demand i) :
    ThroughputLayers h where
  throughput n := if hn : n < h then z (descendingOrder z ⟨n, hn⟩) else 0
  demand n := if hn : n < h then demand (descendingOrder z ⟨n, hn⟩) else 0
  nonnegative i hi := by simp only [dite_eq_left hi]; exact hz0 _
  bounded i hi := by simp only [dite_eq_left hi]; exact hz1 _
  decreasing i hi := by
    by_cases hn : i + 1 < h
    · simp only [dite_eq_left hi, dite_eq_left hn]
      exact descendingOrder_antitone z (show (⟨i,hi⟩ : Fin h) ≤ ⟨i+1,hn⟩ by change i ≤ i + 1; omega)
    · simp only [dite_eq_left hi, dite_eq_right hn]
      exact hz0 _
  terminal := by simp
  demand_pos i hi := by simp only [dite_eq_left hi]; exact hd _

namespace sortedLayers

variable {h : ℕ} (z demand : Fin h → ℝ)
  (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (hd : ∀ i, 0 < demand i)

@[simp] theorem throughput_at (j : Fin h) :
    (sortedLayers z demand hz0 hz1 hd).throughput j.val = z (descendingOrder z j) := by
  simp [Tariff.sortedLayers, j.isLt]

@[simp] theorem demand_at (j : Fin h) :
    (sortedLayers z demand hz0 hz1 hd).demand j.val = demand (descendingOrder z j) := by
  simp [Tariff.sortedLayers, j.isLt]

theorem throughput_rank (i : Fin h) :
    (sortedLayers z demand hz0 hz1 hd).throughput ((descendingOrder z).symm i).val = z i := by
  rw [throughput_at, Equiv.apply_symm_apply]

theorem demand_rank (i : Fin h) :
    (sortedLayers z demand hz0 hz1 hd).demand ((descendingOrder z).symm i).val = demand i := by
  rw [demand_at, Equiv.apply_symm_apply]

theorem total_demand :
    demandPrefix (sortedLayers z demand hz0 hz1 hd).demand h = ∑ i, demand i := by
  unfold demandPrefix
  rw [Finset.sum_range]
  simp only [demand_at]
  exact Equiv.sum_comp (descendingOrder z) demand

end sortedLayers
end BuyAtBulkTight.Tariff
