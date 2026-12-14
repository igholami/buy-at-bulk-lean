import BuyAtBulkTight.Rounding.FiniteQuantile
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite buying levels

The last active level is selected from the finite threshold list.  The
geometric count estimate includes its finite tail explicitly.
-/

noncomputable section
namespace BuyAtBulkTight.Rounding

open scoped BigOperators

def buyingLevel (base : ℝ) (j : ℕ) : ℝ := base * (4 : ℝ) ^ j

@[simp] theorem buyingLevel_zero (base : ℝ) : buyingLevel base 0 = base := by
  simp [buyingLevel]

theorem buyingLevel_succ (base : ℝ) (j : ℕ) :
    buyingLevel base (j + 1) = 4 * buyingLevel base j := by
  simp [buyingLevel, pow_succ]
  ring

theorem buyingLevel_pos {base : ℝ} (hb : 0 < base) (j : ℕ) :
    0 < buyingLevel base j := mul_pos hb (by positivity)

theorem buyingLevel_mono {base : ℝ} (hb : 0 ≤ base) {j k : ℕ} (hjk : j ≤ k) :
    buyingLevel base j ≤ buyingLevel base k := by
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hjk) hb

theorem buyingLevel_separation {base : ℝ} (hb : 0 ≤ base) {j k : ℕ} (hjk : j < k) :
    4 * buyingLevel base j ≤ buyingLevel base k := by
  rw [← buyingLevel_succ]
  exact buyingLevel_mono hb hjk

/-- The rounded number of levels reaches the cheapest-path budget. -/
theorem top_buyingLevel_reaches_budget (B ρ : ℝ) (h H J : ℕ)
    (hB : 0 ≤ B) (hρ : 0 < ρ) (hh : 0 < h)
    (hHJ : H ≤ 2 * J + 2) (hpower : (2 * h : ℝ) ≤ (2 : ℝ) ^ H) :
    B / ρ ≤ buyingLevel (2 * B / (ρ * h)) J := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hp := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hHJ
  have heq : (2 : ℝ) ^ (2 * J + 2) = 4 * (4 : ℝ) ^ J := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [heq] at hp
  have hscale : (h : ℝ) ≤ 2 * (4 : ℝ) ^ J := by linarith
  have hbscale := mul_le_mul_of_nonneg_right hscale hB
  unfold buyingLevel
  apply (div_le_iff₀ hρ).mpr
  field_simp
  nlinarith

/-- The first threshold routes a cheap request directly.  Every other
request has a largest active level strictly below the top level. -/
theorem exists_last_buying_level (base price : ℝ) (J : ℕ)
    (hactive : base < price) (htop : price ≤ buyingLevel base J) :
    ∃ k, k < J ∧ buyingLevel base k < price ∧
      price ≤ 4 * buyingLevel base k ∧
      (∀ j, buyingLevel base j < price → j ≤ J → j ≤ k) := by
  classical
  let active := (Finset.range (J + 1)).filter fun j => buyingLevel base j < price
  have hne : active.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ J), ?_⟩⟩
    simpa using hactive
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image active (fun j => j) hne
  have hkJ : k ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  have hkp : buyingLevel base k < price := (Finset.mem_filter.mp hk).2
  have hklt : k < J := by
    by_contra hn
    have heq : k = J := le_antisymm hkJ (le_of_not_gt hn)
    subst k
    exact (not_lt_of_ge htop) hkp
  refine ⟨k, hklt, hkp, ?_, ?_⟩
  · rw [← buyingLevel_succ]
    by_contra hn
    have hm := hmax (k + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), lt_of_not_ge hn⟩)
    omega
  · intro j hj hjJ
    exact hmax j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩)

theorem finite_geometric_quarters (J : ℕ) :
    (∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j) + (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ J = 4 / 3 := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith

theorem finite_geometric_quarters_le (J : ℕ) :
    (∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j) ≤ 4 / 3 := by
  have h := finite_geometric_quarters J
  have hpos : 0 ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ J := by positivity
  linarith

/-- Summing the per-level packing bounds gives the center-count bound.
The estimate uses only finitely many levels. -/
theorem total_centers_le (count : ℕ → ℕ) (J h : ℕ) (B ρ : ℝ)
    (hB : 0 < B) (hρ : 0 < ρ) (hh : 0 < h)
    (hpack : ∀ j < J, (count j : ℝ) * buyingLevel (2 * B / (ρ * h)) j ≤ 21 * B / (20 * ρ)) :
    ((∑ j ∈ Finset.range J, count j : ℕ) : ℝ) ≤ (7 / 10 : ℝ) * h := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hbase : 0 < 2 * B / (ρ * h) := by positivity
  have hbound : ∀ j < J, (count j : ℝ) ≤ (21 / 40 : ℝ) * h * (1 / 4 : ℝ) ^ j := by
    intro j hj
    have hsingle : (count j : ℝ) ≤ (21 * B / (20 * ρ)) /
        buyingLevel (2 * B / (ρ * h)) j :=
      (le_div_iff₀ (buyingLevel_pos hbase j)).mpr (hpack j hj)
    convert hsingle using 1
    simp only [buyingLevel, one_div_pow]
    field_simp
    norm_num
  calc
    ((∑ j ∈ Finset.range J, count j : ℕ) : ℝ) = ∑ j ∈ Finset.range J, (count j : ℝ) := by
      simp only [Nat.cast_sum]
    _ ≤ ∑ j ∈ Finset.range J, (21 / 40 : ℝ) * h * (1 / 4 : ℝ) ^ j :=
      Finset.sum_le_sum (fun j hj => hbound j (Finset.mem_range.mp hj))
    _ = ((21 / 40 : ℝ) * h) * ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j := by
      rw [Finset.mul_sum]
    _ ≤ ((21 / 40 : ℝ) * h) * (4 / 3) :=
      mul_le_mul_of_nonneg_left (finite_geometric_quarters_le J) (by positivity)
    _ = (7 / 10 : ℝ) * h := by ring

end BuyAtBulkTight.Rounding
