import BuyAtBulkTight.Rounding.CenterConstruction
import BuyAtBulkTight.Rounding.JointCharges

/-! Cardinality and price of the actual selected-center family. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open BuyAtBulkTight.Packing
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i) (base : ℝ) (J : ℕ)

theorem chosenCenter_card :
    Fintype.card (ChosenCenter lp ret base J) =
      ∑ j ∈ Finset.range J, (levelCenters lp ret base j).length := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun j => (levelCenters lp ret base j).length) J

theorem chosenCenter_price_sum :
    (∑ c : ChosenCenter lp ret base J, centerPrice lp ret base J c) =
      ∑ j ∈ Finset.range J, 10 * (((levelCenters lp ret base j).length : ℝ) * buyingLevel base j) := by
  rw [Fintype.sum_sigma]
  simp only [centerPrice, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem chosenCenter_card_le (hρ : 0 < ρ) (hB : 0 < lp.buyingBudget) (hh : 0 < h) :
    (Fintype.card (ChosenCenter lp ret (2 * lp.buyingBudget / (ρ * h)) J) : ℝ) ≤ (7 / 10 : ℝ) * h := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hbase : 0 < 2 * lp.buyingBudget / (ρ * h) := by positivity
  rw [chosenCenter_card]
  apply total_centers_le (fun j => (levelCenters lp ret (2 * lp.buyingBudget / (ρ * h)) j).length)
    J h lp.buyingBudget ρ hB hρ hh
  intro j _
  have hp := levelCenters_packing lp ret (2 * lp.buyingBudget / (ρ * h)) hρ hbase j
  have hcap := capped_buying_le_buying lp.buying lp.opening
    (buyingLevel (2 * lp.buyingBudget / (ρ * h)) j) lp.opening_nonneg
  apply hp.trans
  calc
    (21 / (20 * ρ)) * (∑ v, min (lp.buying v)
        (buyingLevel (2 * lp.buyingBudget / (ρ * h)) j) * lp.opening v)
      ≤ (21 / (20 * ρ)) * lp.buyingBudget := mul_le_mul_of_nonneg_left hcap (by positivity)
    _ = 21 * lp.buyingBudget / (20 * ρ) := by ring

theorem capped_price_factor {b base : ℝ} (hb : 0 ≤ b) (hbase : 0 < base) (j : ℕ) :
    min b (buyingLevel base j) = b * min 1 ((4 : ℝ) ^ j / (b / base)) := by
  by_cases hbzero : b = 0
  · subst b
    simp [buyingLevel, hbase.le]
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hbzero)
    rw [mul_min_of_nonneg _ _ hb, mul_one]
    congr 1
    unfold buyingLevel
    field_simp

theorem chosenCenter_capped_price (hρ : 0 < ρ) (hbase : 0 < base) :
    (∑ c : ChosenCenter lp ret base J, centerPrice lp ret base J c) ≤
      (21 / (2 * ρ)) * ∑ v, lp.buying v * lp.opening v * cappedSum J (lp.buying v / base) := by
  rw [chosenCenter_price_sum]
  calc
    (∑ j ∈ Finset.range J, 10 * ((levelCenters lp ret base j).length * buyingLevel base j))
      ≤ ∑ j ∈ Finset.range J, (21 / (2 * ρ)) *
          ∑ v, min (lp.buying v) (buyingLevel base j) * lp.opening v := by
        apply Finset.sum_le_sum
        intro j _
        have hp := mul_le_mul_of_nonneg_left (levelCenters_packing lp ret base hρ hbase j)
          (by norm_num : (0 : ℝ) ≤ 10)
        convert hp using 1
        ring
    _ = (21 / (2 * ρ)) * ∑ v, lp.buying v * lp.opening v * cappedSum J (lp.buying v / base) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      simp only [cappedSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [capped_price_factor (lp.buying_nonneg v) hbase j]
      ring

end BuyAtBulkTight.Rounding
