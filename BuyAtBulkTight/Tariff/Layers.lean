import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The throughput-layer identities

Indices `0,...,h-1` are the requests in nonincreasing throughput order.
The value at index `h` is the appended zero.  Prefixes count demands, not
requests; in particular the load attached to layer `j` is `demandPrefix (j+1)`.
-/

noncomputable section
namespace BuyAtBulkTight.Tariff

open scoped BigOperators

def demandPrefix (d : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, d i

@[simp] theorem demandPrefix_zero (d : ℕ → ℝ) : demandPrefix d 0 = 0 := by simp [demandPrefix]

theorem demandPrefix_succ (d : ℕ → ℝ) (k : ℕ) :
    demandPrefix d (k + 1) = demandPrefix d k + d k := by simp [demandPrefix, Finset.sum_range_succ]

structure ThroughputLayers (h : ℕ) where
  throughput : ℕ → ℝ
  demand : ℕ → ℝ
  nonnegative : ∀ i < h, 0 ≤ throughput i
  bounded : ∀ i < h, throughput i ≤ 1
  decreasing : ∀ i < h, throughput (i + 1) ≤ throughput i
  terminal : throughput h = 0
  demand_pos : ∀ i < h, 0 < demand i

namespace ThroughputLayers

variable {h : ℕ} (L : ThroughputLayers h)

def width (j : ℕ) : ℝ := L.throughput j - L.throughput (j + 1)

def load (j : ℕ) : ℝ := demandPrefix L.demand (j + 1)

def usage (i j : ℕ) : ℝ := if i ≤ j then L.width j else 0

def payment (C : ℝ → ℝ) : ℝ := ∑ j ∈ Finset.range h, L.width j * C (L.load j)

theorem width_nonneg {j : ℕ} (hj : j < h) : 0 ≤ L.width j :=
  sub_nonneg.mpr (L.decreasing j hj)

theorem sum_width : (∑ j ∈ Finset.range h, L.width j) = L.throughput 0 := by
  unfold width
  rw [Finset.sum_range_sub', L.terminal]
  simp

theorem tail_width {i : ℕ} (hi : i ≤ h) :
    (∑ j ∈ Finset.Ico i h, L.width j) = L.throughput i := by
  rw [Finset.sum_Ico_eq_sub _ hi]
  unfold width
  rw [Finset.sum_range_sub', Finset.sum_range_sub', L.terminal]
  ring

theorem sum_usage {i : ℕ} (hi : i < h) :
    (∑ j ∈ Finset.range h, L.usage i j) = L.throughput i := by
  have sets : (Finset.range h).filter (fun j => i ≤ j) = Finset.Ico i h := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    tauto
  unfold usage
  rw [← Finset.sum_filter, sets, L.tail_width (Nat.le_of_lt hi)]

theorem usage_nonneg {i j : ℕ} (hj : j < h) : 0 ≤ L.usage i j := by
  unfold usage
  split_ifs <;> first | exact L.width_nonneg hj | exact le_rfl

theorem usage_le_width {i j : ℕ} (hj : j < h) : L.usage i j ≤ L.width j := by
  unfold usage
  split_ifs <;> first | exact le_rfl | exact L.width_nonneg hj

theorem load_pos {j : ℕ} (hj : j < h) : 0 < L.load j := by
  have hn : ∀ i ∈ Finset.range (j + 1), 0 ≤ L.demand i := by
    intro i hi
    exact le_of_lt (L.demand_pos i (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hj))
  exact lt_of_lt_of_le (L.demand_pos j hj)
    (Finset.single_le_sum hn (Finset.mem_range.mpr (Nat.lt_succ_self j)))

theorem load_le_total {j : ℕ} (hj : j < h) : L.load j ≤ demandPrefix L.demand h := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hj))
  intro i hi _
  exact le_of_lt (L.demand_pos i (Finset.mem_range.mp hi))

theorem fractional_load {j : ℕ} (hj : j < h) :
    (∑ i ∈ Finset.range h, L.demand i * L.usage i j) = L.width j * L.load j := by
  have sets : (Finset.range h).filter (fun i => i ≤ j) = Finset.range (j + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [usage, mul_ite, mul_zero]
  rw [← Finset.sum_filter, sets, ← Finset.sum_mul]
  exact mul_comm _ _

end ThroughputLayers

/-- Summation by parts, with the terminal term retained explicitly. -/
theorem weighted_differences (z d : ℕ → ℝ) (h : ℕ) :
    (∑ j ∈ Finset.range h, (z j - z (j + 1)) * demandPrefix d (j + 1)) =
      (∑ i ∈ Finset.range h, d i * z i) - z h * demandPrefix d h := by
  induction h with
  | zero => simp
  | succ h ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, demandPrefix_succ]
      ring

namespace ThroughputLayers

variable {h : ℕ} (L : ThroughputLayers h)

theorem load_identity :
    (∑ j ∈ Finset.range h, L.width j * L.load j) =
      ∑ i ∈ Finset.range h, L.demand i * L.throughput i := by
  simpa [width, load, L.terminal] using weighted_differences L.throughput L.demand h

/-- The payment of an affine option is exactly its opening and rental LP payment. -/
theorem affine_payment (b ell : ℝ) :
    L.payment (fun u => if u = 0 then 0 else b + ell * u) =
      b * L.throughput 0 + ell * ∑ i ∈ Finset.range h, L.demand i * L.throughput i := by
  unfold payment
  calc
    _ = ∑ j ∈ Finset.range h, (b * L.width j + ell * (L.width j * L.load j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [ite_eq_right (ne_of_gt (L.load_pos (Finset.mem_range.mp hj)))]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      L.sum_width, L.load_identity]

theorem payment_nonneg {C : ℝ → ℝ} (hC : ∀ u, 0 ≤ u → u ≤ demandPrefix L.demand h → 0 ≤ C u) :
    0 ≤ L.payment C := by
  apply Finset.sum_nonneg
  intro j hj
  have jh := Finset.mem_range.mp hj
  exact mul_nonneg (L.width_nonneg jh) (hC _ (le_of_lt (L.load_pos jh)) (L.load_le_total jh))

theorem payment_mono {C E : ℝ → ℝ}
    (hCE : ∀ j < h, C (L.load j) ≤ E (L.load j)) : L.payment C ≤ L.payment E := by
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (hCE j (Finset.mem_range.mp hj))
    (L.width_nonneg (Finset.mem_range.mp hj))

end ThroughputLayers
end BuyAtBulkTight.Tariff
