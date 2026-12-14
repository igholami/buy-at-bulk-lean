import BuyAtBulkTight.Rounding.RetentionSelection
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Actual geometric-grid rounding and the two interlaced shifts. -/
noncomputable section
namespace BuyAtBulkTight.Rounding

structure PositiveScale (U : ℝ) where
  exponent : ℤ
  lower : (6 : ℝ) ^ exponent ≤ U
  upper : U < 6 * (6 : ℝ) ^ exponent

def choosePositiveScale (U : ℝ) (hU : 0 < U) : PositiveScale U := by
  apply Classical.choice
  obtain ⟨k, hlow, hupp⟩ := exists_mem_Ico_zpow hU (by norm_num : (1 : ℝ) < 6)
  refine ⟨⟨k, hlow, ?_⟩⟩
  have hp : (6 : ℝ) ^ (k + 1) = 6 * (6 : ℝ) ^ k := by
    rw [zpow_add₀ (by norm_num : (6 : ℝ) ≠ 0), zpow_one]
    ring
  rwa [hp] at hupp

namespace PositiveScale
variable {U : ℝ} (S : PositiveScale U)

def base : ℝ := (6 : ℝ) ^ S.exponent
def threshold : ℝ := U / S.base
def round (shift : ℝ) : ℝ := if shift < S.threshold then 6 * S.base * shift else S.base * shift

theorem base_pos : 0 < S.base := zpow_pos (by norm_num) _

theorem threshold_bounds : 1 ≤ S.threshold ∧ S.threshold < 6 := by
  constructor
  · exact (le_div_iff₀ S.base_pos).mpr (by simpa [base] using S.lower)
  · exact (div_lt_iff₀ S.base_pos).mpr S.upper

theorem value_eq : U = S.base * S.threshold := by
  unfold threshold
  field_simp [S.base_pos.ne']

theorem round_grid (shift : ℝ) : ∃ k : ℤ, S.round shift = shift * (6 : ℝ) ^ k := by
  unfold round
  split_ifs
  · refine ⟨S.exponent + 1, ?_⟩
    rw [zpow_add₀ (by norm_num : (6 : ℝ) ≠ 0), zpow_one]
    unfold base
    ring
  · exact ⟨S.exponent, by unfold base; ring⟩

theorem round_ge (shift : ℝ) (hshift : 1 ≤ shift) : U ≤ S.round shift := by
  have hvalue := S.value_eq
  unfold round
  split_ifs with hbranch
  · have hb := S.base_pos
    have ht := S.threshold_bounds
    nlinarith
  · have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hbranch) S.base_pos.le
    linarith

theorem round_nonneg (shift : ℝ) (hshift : 0 ≤ shift) : 0 ≤ S.round shift := by
  have hb := S.base_pos
  unfold round
  split_ifs <;> positivity

theorem round_le_six (shift : ℝ) (hshift : shift ≤ 6) : S.round shift ≤ 6 * U := by
  have hvalue := S.value_eq
  unfold round
  split_ifs with hbranch
  · have hb := S.base_pos
    nlinarith
  · have hb := S.base_pos
    have ht := S.threshold_bounds
    nlinarith

/-- The two ratios in the interlaced grid are at most `49/20`. -/
theorem interlaced_round : min (S.round 1) (S.round (49 / 20)) ≤ (49 / 20 : ℝ) * U := by
  have hvalue := S.value_eq
  have hb := S.base_pos
  have ht := S.threshold_bounds
  by_cases hlow : S.threshold ≤ 49 / 20
  · apply (min_le_right _ _).trans
    rw [round, ite_eq_right (not_lt.mpr hlow)]
    nlinarith
  · apply (min_le_left _ _).trans
    have h1 : 1 < S.threshold := by linarith
    rw [round, ite_eq_left h1]
    nlinarith

end PositiveScale

def gridRound (U shift : ℝ) : ℝ :=
  if hU : 0 < U then (choosePositiveScale U hU).round shift else 0

@[simp] theorem gridRound_zero (shift : ℝ) : gridRound 0 shift = 0 := by simp [gridRound]

theorem gridRound_ge (U shift : ℝ) (hU : 0 ≤ U) (hshift : 1 ≤ shift) : U ≤ gridRound U shift := by
  unfold gridRound
  split_ifs with hpos
  · exact (choosePositiveScale U hpos).round_ge shift hshift
  · have hz : U = 0 := le_antisymm (le_of_not_gt hpos) hU
    simp [hz]

theorem gridRound_nonneg (U shift : ℝ) (hshift : 0 ≤ shift) : 0 ≤ gridRound U shift := by
  unfold gridRound
  split_ifs with hpos
  · exact (choosePositiveScale U hpos).round_nonneg shift hshift
  · exact le_rfl

theorem gridRound_grid (U shift : ℝ) (hU : 0 < U) :
    ∃ k : ℤ, gridRound U shift = shift * (6 : ℝ) ^ k := by
  rw [gridRound, dite_eq_left hU]
  exact (choosePositiveScale U hU).round_grid shift

theorem gridRound_interlaced (U : ℝ) (hU : 0 ≤ U) :
    min (gridRound U 1) (gridRound U (49 / 20)) ≤ (49 / 20 : ℝ) * U := by
  by_cases hpos : 0 < U
  · simp only [gridRound, dite_eq_left hpos]
    exact (choosePositiveScale U hpos).interlaced_round
  · have hz : U = 0 := le_antisymm (le_of_not_gt hpos) hU
    simp [hz]

theorem gridRound_pos (U shift : ℝ) (hU : 0 < U) (hshift : 1 ≤ shift) :
    0 < gridRound U shift := hU.trans_le (gridRound_ge U shift hU.le hshift)

theorem gridRound_pos_iff (U shift : ℝ) (hshift : 1 ≤ shift) :
    0 < gridRound U shift ↔ 0 < U := by
  constructor
  · intro hr
    by_contra hU
    simp only [gridRound, dite_eq_right hU, lt_self_iff_false] at hr
  · intro hU
    exact gridRound_pos U shift hU hshift

theorem geometric_grid_separation (shift : ℝ) (hshift : 0 ≤ shift) (k l : ℤ) (hkl : k < l) :
    6 * (shift * (6 : ℝ) ^ k) ≤ shift * (6 : ℝ) ^ l := by
  have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 6) (show k + 1 ≤ l by omega)
  rw [zpow_add₀ (by norm_num : (6 : ℝ) ≠ 0), zpow_one] at hp
  have hm := mul_le_mul_of_nonneg_left hp hshift
  nlinarith

/-- Successive distinct positive rounded values are separated by a
factor of at least six, even when their original labels are arbitrary. -/
theorem gridRound_separation (U U' shift : ℝ) (hshift : 1 ≤ shift)
    (hpos : 0 < gridRound U shift) (hlt : gridRound U shift < gridRound U' shift) :
    6 * gridRound U shift ≤ gridRound U' shift := by
  have hU := (gridRound_pos_iff U shift hshift).mp hpos
  have hU' := (gridRound_pos_iff U' shift hshift).mp (hpos.trans hlt)
  obtain ⟨k, hk⟩ := gridRound_grid U shift hU
  obtain ⟨l, hl⟩ := gridRound_grid U' shift hU'
  have hshift0 : 0 ≤ shift := by linarith
  have hkl : k < l := by
    by_contra hn
    have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 6) (le_of_not_gt hn)
    have hm := mul_le_mul_of_nonneg_left hp hshift0
    rw [hk, hl] at hlt
    exact (not_lt_of_ge hm) hlt
  rw [hk, hl]
  exact geometric_grid_separation shift hshift0 k l hkl

end BuyAtBulkTight.Rounding
