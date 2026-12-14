import BuyAtBulkTight.Covering.TruncatedCharges
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-!
# Exact logarithmic bounds for truncated greedy charges

This file proves both estimates used in the common-cover lemma, including
the `log⁺ (b/t)` estimate that complements capped center prices.
-/

noncomputable section
namespace BuyAtBulkTight.Covering

open scoped BigOperators

def logPlus (u : ℝ) : ℝ := max 0 (Real.log u)

theorem logPlus_nonneg (u : ℝ) : 0 ≤ logPlus u := le_max_left _ _

theorem sum_ratios_eq_harmonic (b : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, b / (k + 1 : ℕ)) = b * (harmonic n : ℝ) := by
  simp [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum,
    div_eq_mul_inv]

theorem truncatedSum_le_harmonic {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (n : ℕ) :
    truncatedSum b t n ≤ b * (harmonic n : ℝ) := by
  rw [← sum_ratios_eq_harmonic]
  apply Finset.sum_le_sum
  intro k _
  exact excess_le_self (div_nonneg hb (Nat.cast_nonneg _)) ht

theorem truncatedSum_le_one_add_log {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (n : ℕ) :
    truncatedSum b t n ≤ b * (1 + Real.log (n : ℝ)) :=
  (truncatedSum_le_harmonic hb ht n).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) hb)

theorem truncatedSum_eq_zero_of_le {b t : ℝ} (hb : 0 ≤ b) (hbt : b ≤ t) (n : ℕ) :
    truncatedSum b t n = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
  have hdiv : b / (k + 1 : ℕ) ≤ b := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℕ))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hk hb]
  exact max_eq_left (sub_nonpos.mpr (hdiv.trans hbt))

/-- Cut the truncated sum at the last possibly positive summand. -/
theorem truncatedSum_eq_active_harmonic {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t)
    (n : ℕ) :
    let m := min n ⌊b / t⌋₊
    truncatedSum b t n = b * (harmonic m : ℝ) - (m : ℝ) * t := by
  intro m
  have hmn : m ≤ n := Nat.min_le_left _ _
  have hmf : m ≤ ⌊b / t⌋₊ := Nat.min_le_right _ _
  have hmreal : (m : ℝ) ≤ b / t :=
    (show (m : ℝ) ≤ (⌊b / t⌋₊ : ℝ) by exact_mod_cast hmf).trans
      (Nat.floor_le (div_nonneg hb ht.le))
  have hsame : truncatedSum b t n = truncatedSum b t m := by
    apply (Finset.sum_subset (Finset.range_mono hmn) ?_).symm
    intro k hkn hkm
    have hkn' : k < n := Finset.mem_range.mp hkn
    have hmk : m ≤ k := Nat.le_of_not_gt (fun h => hkm (Finset.mem_range.mpr h))
    have hfk : ⌊b / t⌋₊ ≤ k := by dsimp only [m] at hmk; omega
    have hu : b / t < (k + 1 : ℕ) := by
      have hfloor := Nat.lt_floor_add_one (b / t)
      have hk : ((⌊b / t⌋₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast hfk
      push_cast
      linarith
    have hdiv : b / (k + 1 : ℕ) ≤ t := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℕ))).mpr
      have hu' := (div_lt_iff₀ ht).mp hu
      linarith
    exact max_eq_left (sub_nonpos.mpr hdiv)
  rw [hsame]
  calc
    truncatedSum b t m = ∑ k ∈ Finset.range m, (b / (k + 1 : ℕ) - t) := by
      apply Finset.sum_congr rfl
      intro k hk
      apply max_eq_right
      apply sub_nonneg.mpr
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℕ))).mpr
      have hkm : (k + 1 : ℕ) ≤ m := Finset.mem_range.mp hk
      have hkreal : ((k + 1 : ℕ) : ℝ) ≤ b / t :=
        (show ((k + 1 : ℕ) : ℝ) ≤ m by exact_mod_cast hkm).trans hmreal
      have hscaled := (le_div_iff₀ ht).mp hkreal
      nlinarith
    _ = b * (harmonic m : ℝ) - (m : ℝ) * t := by
      rw [Finset.sum_sub_distrib, sum_ratios_eq_harmonic]
      simp

theorem tangent_log_bound {m u : ℝ} (hm : 0 < m) (hu : 0 < u) :
    1 + Real.log m - m / u ≤ Real.log u := by
  have h := Real.log_le_sub_one_of_pos (div_pos hm hu)
  rw [Real.log_div hm.ne' hu.ne'] at h
  linarith

/-- The price-sensitive tail bound in the manuscript. -/
theorem truncatedSum_le_logPlus {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (n : ℕ) :
    truncatedSum b t n ≤ b * logPlus (b / t) := by
  by_cases hbt : b ≤ t
  · rw [truncatedSum_eq_zero_of_le hb hbt n]
    exact mul_nonneg hb (logPlus_nonneg _)
  · have htb : t < b := lt_of_not_ge hbt
    have hbpos : 0 < b := ht.trans htb
    have hu : 1 < b / t := (one_lt_div ht).mpr htb
    by_cases hn : n = 0
    · subst n
      simp only [truncatedSum_zero]
      exact mul_nonneg hb (logPlus_nonneg _)
    · let m := min n ⌊b / t⌋₊
      have hm : 0 < m := Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero hn, Nat.floor_pos.mpr hu.le⟩
      have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
      have hh := harmonic_le_one_add_log m
      have htan := tangent_log_bound hmreal (div_pos hbpos ht)
      have halgebra : b * ((m : ℝ) / (b / t)) = (m : ℝ) * t := by
        field_simp
      calc
        truncatedSum b t n = b * (harmonic m : ℝ) - (m : ℝ) * t :=
          truncatedSum_eq_active_harmonic hb ht n
        _ ≤ b * (1 + Real.log (m : ℝ)) - (m : ℝ) * t :=
          sub_le_sub_right (mul_le_mul_of_nonneg_left hh hb) _
        _ = b * (1 + Real.log (m : ℝ) - (m : ℝ) / (b / t)) := by rw [mul_sub, halgebra]
        _ ≤ b * Real.log (b / t) := mul_le_mul_of_nonneg_left htan hb
        _ = b * logPlus (b / t) := by
          rw [logPlus, max_eq_right (Real.log_nonneg hu.le)]

/-- A numerical logarithm bound using exactly the range of levels in the
manuscript.  The hypothesis on `n` can be obtained from `n ≤ 2hJ` and
`2h ≤ 2^H`. -/
theorem log_row_count_le (H J n : ℕ) (hJ : 0 < J) (hJH : 2 * J + 1 ≤ H)
    (hn : 0 < n) (hnH : (n : ℝ) ≤ (2 : ℝ) ^ H * J) :
    Real.log (n : ℝ) ≤ (7 / 8 : ℝ) * H := by
  have hJreal : (0 : ℝ) < J := by exact_mod_cast hJ
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hmain := Real.log_le_log hnreal hnH
  rw [Real.log_mul (by positivity) hJreal.ne', Real.log_pow] at hmain
  have htangent := Real.log_le_sub_one_of_pos (div_pos hJreal (by norm_num : (0 : ℝ) < 3))
  rw [Real.log_div hJreal.ne' (by norm_num)] at htangent
  have htwo : Real.log 2 ≤ (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hthree : Real.log 3 ≤ (11 / 10 : ℝ) := by linarith [Real.log_three_lt_d9]
  have hJHreal : 2 * (J : ℝ) + 1 ≤ H := by exact_mod_cast hJH
  have htwoH := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
  nlinarith

theorem truncatedSum_le_min {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t)
    (n H : ℕ) (hn : Real.log (n : ℝ) ≤ (7 / 8 : ℝ) * H) :
    truncatedSum b t n ≤ b * min (1 + (7 / 8 : ℝ) * H) (logPlus (b / t)) := by
  have hlog := truncatedSum_le_logPlus hb ht n
  have hhar : truncatedSum b t n ≤ b * (1 + (7 / 8 : ℝ) * H) :=
    (truncatedSum_le_one_add_log hb ht.le n).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hn) hb)
  by_cases h : 1 + (7 / 8 : ℝ) * H ≤ logPlus (b / t)
  · rw [min_eq_left h]
    exact hhar
  · rw [min_eq_right (le_of_not_ge h)]
    exact hlog

end BuyAtBulkTight.Covering
