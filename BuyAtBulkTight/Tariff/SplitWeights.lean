import BuyAtBulkTight.Tariff.Layers
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Option

/-!
# Copy proportions, including zero-throughput vertices

An unused dummy copy keeps every fiber nonempty.  Its opening and every
commodity usage are zero; at a vertex of zero throughput it serves only
to define a probability vector, whose product with the throughput is
still identically zero.
-/

noncomputable section
namespace BuyAtBulkTight.Tariff

open scoped BigOperators

variable {J : Type*} [Fintype J] [DecidableEq J]

def splitProbability (usage : J → ℝ) (z : ℝ) (anchor : J) (j : J) : ℝ :=
  if 0 < z then usage j / z else if j = anchor then 1 else 0

theorem splitProbability_nonneg {usage : J → ℝ} {z : ℝ} (anchor : J)
    (hu : ∀ j, 0 ≤ usage j) (hz : 0 ≤ z) (j : J) :
    0 ≤ splitProbability usage z anchor j := by
  unfold splitProbability
  split_ifs <;> first | exact div_nonneg (hu j) hz | norm_num

theorem splitProbability_total {usage : J → ℝ} {z : ℝ} (anchor : J)
    (total : ∑ j, usage j = z) : (∑ j, splitProbability usage z anchor j) = 1 := by
  by_cases hz : 0 < z
  · simp only [splitProbability, ite_eq_left hz, ← Finset.sum_div, total,
      div_self (ne_of_gt hz)]
  · simp [splitProbability, hz]

theorem splitProbability_mul {usage : J → ℝ} {z : ℝ} (anchor : J)
    (hu : ∀ j, 0 ≤ usage j) (hz : 0 ≤ z) (total : ∑ j, usage j = z) (j : J) :
    splitProbability usage z anchor j * z = usage j := by
  by_cases hpos : 0 < z
  · simp [splitProbability, hpos, ne_of_gt hpos]
  · have z0 : z = 0 := le_antisymm (le_of_not_gt hpos) hz
    have uj : usage j ≤ z := by
      rw [← total]
      exact Finset.single_le_sum (fun k _ => hu k) (Finset.mem_univ j)
    have u0 : usage j = 0 := le_antisymm (by simpa [z0] using uj) (hu j)
    simp [z0, u0]

namespace ThroughputLayers

variable {h : ℕ} (L : ThroughputLayers h)

abbrev Copy (h : ℕ) := Option (Fin h)

def copyWidth : Copy h → ℝ
  | none => 0
  | some j => L.width j.val

def copyLoad : Copy h → ℝ
  | none => 0
  | some j => L.load j.val

def copyUsage (i : Fin h) : Copy h → ℝ
  | none => 0
  | some j => L.usage i.val j.val

theorem copyWidth_nonneg (j : Copy h) : 0 ≤ L.copyWidth j := by
  cases j with
  | none => exact le_rfl
  | some j => exact L.width_nonneg j.isLt

theorem copyUsage_nonneg (i : Fin h) (j : Copy h) : 0 ≤ L.copyUsage i j := by
  cases j with
  | none => exact le_rfl
  | some j => exact L.usage_nonneg j.isLt

theorem copyUsage_le_width (i : Fin h) (j : Copy h) : L.copyUsage i j ≤ L.copyWidth j := by
  cases j with
  | none => exact le_rfl
  | some j => exact L.usage_le_width j.isLt

theorem copyUsage_total (i : Fin h) : (∑ j, L.copyUsage i j) = L.throughput i.val := by
  rw [Fintype.sum_option]
  simp only [copyUsage, zero_add]
  rw [← Finset.sum_range]
  exact L.sum_usage i.isLt

theorem copyWidth_total : (∑ j, L.copyWidth j) = L.throughput 0 := by
  rw [Fintype.sum_option]
  simp only [copyWidth, zero_add]
  rw [← Finset.sum_range]
  exact L.sum_width

theorem copyWidth_le_one (j : Copy h) : L.copyWidth j ≤ 1 := by
  cases j with
  | none => norm_num [copyWidth]
  | some j =>
      have next0 : 0 ≤ L.throughput (j.val + 1) := by
        by_cases hn : j.val + 1 < h
        · exact L.nonnegative _ hn
        · have he : j.val + 1 = h := by omega
          rw [he, L.terminal]
      have cur := L.bounded j.val j.isLt
      change L.throughput j.val - L.throughput (j.val + 1) ≤ 1
      linarith

def proportions (i : Fin h) : Copy h → ℝ :=
  splitProbability (L.copyUsage i) (L.throughput i.val) none

theorem proportions_nonneg (i : Fin h) (j : Copy h) : 0 ≤ L.proportions i j :=
  splitProbability_nonneg none (L.copyUsage_nonneg i) (L.nonnegative i.val i.isLt) j

theorem proportions_total (i : Fin h) : (∑ j, L.proportions i j) = 1 :=
  splitProbability_total none (L.copyUsage_total i)

theorem proportions_usage (i : Fin h) (j : Copy h) :
    L.proportions i j * L.throughput i.val = L.copyUsage i j :=
  splitProbability_mul none (L.copyUsage_nonneg i) (L.nonnegative i.val i.isLt)
    (L.copyUsage_total i) j

theorem copy_fractional_load (j : Copy h) :
    (∑ i : Fin h, L.demand i.val * L.copyUsage i j) = L.copyWidth j * L.copyLoad j := by
  cases j with
  | none => simp [copyUsage, copyWidth]
  | some j =>
      simp only [copyUsage, copyWidth, copyLoad]
      simpa only [Finset.sum_range] using L.fractional_load j.isLt

theorem copy_payment (C : ℝ → ℝ) :
    (∑ j, L.copyWidth j * C (L.copyLoad j)) = L.payment C := by
  rw [Fintype.sum_option]
  simp only [copyWidth, copyLoad, zero_mul, zero_add]
  exact (Finset.sum_range (n := h) (fun i => L.width i * C (L.load i))).symm

end ThroughputLayers
end BuyAtBulkTight.Tariff
