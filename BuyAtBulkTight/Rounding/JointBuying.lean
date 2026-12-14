import BuyAtBulkTight.Rounding.CenterBudgets

/-! The common cover and all selected-center prices share one LP budget. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open BuyAtBulkTight.Covering
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i)

theorem weighted_joint_charge (J H : ℕ) (base A : ℝ) (hbase : 0 < base)
    (hA : (147 / 2 : ℝ) ≤ A) (hJH : 2 * J + 1 ≤ H) (hH : 3 ≤ H) :
    (∑ v, lp.buying v * lp.opening v *
      (A * cappedSum J (lp.buying v / base) +
        21 * min (1 + (7 / 8 : ℝ) * H) (logPlus (4 * (lp.buying v / base))))) ≤
      lp.buyingBudget * ((A / 2) * ((H : ℝ) - 1) + 21 * Real.log 4) := by
  calc
    _ ≤ ∑ v, lp.buying v * lp.opening v *
        ((A / 2) * ((H : ℝ) - 1) + 21 * Real.log 4) := by
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : lp.buying v = 0
      · simp [hv]
      · have hvpos : 0 < lp.buying v := lt_of_le_of_ne (lp.buying_nonneg v) (Ne.symm hv)
        exact mul_le_mul_of_nonneg_left
          (joint_charge_bound J H hA (div_pos hvpos hbase) hJH hH)
          (mul_nonneg (lp.buying_nonneg v) (lp.opening_nonneg v))
    _ = _ := by rw [← Finset.sum_mul]; rfl

/-- This theorem charges the actual common purchase together with the
actual chosen-center family. `Gfactor` is the sum of the spanner buying
multipliers, so it also covers the two-shift construction. -/
theorem common_and_centers_bound (J H : ℕ) (Gfactor : ℝ)
    (hρ : 0 < ρ) (hB : 0 < lp.buyingBudget) (hh : 0 < h)
    (hJH : 2 * J + 1 ≤ H) (hH : 3 ≤ H) (hG : 7 ≤ Gfactor)
    (bought : Finset V)
    (hcover : (∑ v ∈ bought, lp.buying v) ≤
      ((H : ℝ) - 1) * lp.buyingBudget / (2 * ρ) + (21 / ρ) *
        ∑ v, lp.buying v * lp.opening v * min (1 + (7 / 8 : ℝ) * H)
          (logPlus (lp.buying v / (lp.buyingBudget / (2 * ρ * h))))) :
    (∑ v ∈ bought, lp.buying v) +
      Gfactor * (∑ c : ChosenCenter lp ret (2 * lp.buyingBudget / (ρ * h)) J,
        centerPrice lp ret (2 * lp.buyingBudget / (ρ * h)) J c) +
      8 * lp.buyingBudget / ρ ≤
        ((21 * Gfactor / 2 + 1) / 2) * H * lp.buyingBudget / ρ := by
  let base := 2 * lp.buyingBudget / (ρ * h)
  let A := 21 * Gfactor / 2
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hbase : 0 < base := by dsimp [base]; positivity
  have hA : (147 / 2 : ℝ) ≤ A := by dsimp [A]; linarith
  have hG0 : 0 ≤ Gfactor := by linarith
  have hP := mul_le_mul_of_nonneg_left
    (chosenCenter_capped_price lp ret base J hρ hbase) hG0
  have hjoint := weighted_joint_charge lp J H base A hbase hA hJH hH
  have hscaled := mul_le_mul_of_nonneg_left hjoint (inv_nonneg.mpr hρ.le)
  have hbaseline := mul_le_mul_of_nonneg_left (baseline_absorbed hA)
    (show 0 ≤ lp.buyingBudget / ρ by positivity)
  have hlog (v : V) :
      lp.buying v / (lp.buyingBudget / (2 * ρ * h)) = 4 * (lp.buying v / base) := by
    dsimp [base]
    field_simp
    <;> ring
  simp_rw [hlog] at hcover
  simp only [mul_add, Finset.sum_add_distrib] at hscaled
  have hsplit :
      (∑ v, lp.buying v * lp.opening v * (A * cappedSum J (lp.buying v / base))) =
        A * ∑ v, lp.buying v * lp.opening v * cappedSum J (lp.buying v / base) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hsplitCover :
      (∑ v, lp.buying v * lp.opening v *
        (21 * min (1 + (7 / 8 : ℝ) * H) (logPlus (4 * (lp.buying v / base))))) =
        21 * ∑ v, lp.buying v * lp.opening v *
          min (1 + (7 / 8 : ℝ) * H) (logPlus (4 * (lp.buying v / base))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hsplit, hsplitCover] at hscaled
  have hPid : Gfactor * (21 / (2 * ρ)) = ρ⁻¹ * A := by dsimp [A]; ring
  rw [← mul_assoc, hPid] at hP
  change _ + Gfactor * (∑ c : ChosenCenter lp ret base J, centerPrice lp ret base J c) + _ ≤ _
  change _ ≤ (A + 1) / 2 * H * lp.buyingBudget / ρ
  simp only [div_eq_mul_inv, mul_inv_rev] at hP hscaled hcover hbaseline ⊢
  norm_num at hP hscaled hcover hbaseline ⊢
  nlinarith only [hP, hcover, hscaled, hbaseline]

end BuyAtBulkTight.Rounding
