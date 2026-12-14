import BuyAtBulkTight.Solver.CombinatorialRun
import BuyAtBulkTight.Solver.AveragePaths

set_option autoImplicit false

/-! The uniform average of actual successful price rounds has the claimed cost. -/
noncomputable section
namespace BuyAtBulkTight.Solver.CombinatorialRun
open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}
variable (lp : FinitePathLP G (Fin h) P) (demand : Fin h → ℝ) (eta : ℝ)

def averaged (T : ℕ) (hT : 0 < T) : FinitePathLP G (Fin h) (fun _ => Fin T) :=
  AveragePaths.averaged lp (sample lp demand eta) T hT

theorem sample_count_eq (T : ℕ) (i : Fin h) (v : V) :
    AveragePaths.count lp (sample lp demand eta) T i v =
      PriceWeights.count (used lp demand eta v) T i := by
  simp [AveragePaths.count, PriceWeights.count, used]

theorem averaged_opening_le (hh : 0 < h) (heta : 0 < eta) (T : ℕ) (hT : 0 < T) (v : V) :
    (averaged lp demand eta T hT).opening v ≤
      (1 + eta) * (PriceWeights.totalCharge eta (used lp demand eta v) T / (T : ℝ) +
        Real.log (h : ℝ) / (eta * (T : ℝ))) := by
  have hn : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hn
    (fun i => AveragePaths.count lp (sample lp demand eta) T i v)
  change (AveragePaths.maxCount lp (sample lp demand eta) T v : ℝ) / (T : ℝ) ≤ _
  change AveragePaths.maxCount lp (sample lp demand eta) T v = _ at hi
  rw [hi, sample_count_eq]
  exact PriceWeights.mean_count_bound hh eta heta _ T hT i

theorem total_buying_charge (T : ℕ) :
    (∑ v, lp.buying v * PriceWeights.totalCharge eta (used lp demand eta v) T) =
      ∑ t ∈ Finset.range T, roundBuying lp demand eta t := by
  simp only [PriceWeights.totalCharge, Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

theorem averaged_buying_le (hh : 0 < h) (heta : 0 < eta) (T : ℕ) (hT : 0 < T) :
    (averaged lp demand eta T hT).buyingBudget ≤
      (1 + eta) * ((∑ t ∈ Finset.range T, roundBuying lp demand eta t) / (T : ℝ) +
        (∑ v, lp.buying v) * Real.log (h : ℝ) / (eta * (T : ℝ))) := by
  calc
    _ ≤ ∑ v, lp.buying v * ((1 + eta) *
        (PriceWeights.totalCharge eta (used lp demand eta v) T / (T : ℝ) +
          Real.log (h : ℝ) / (eta * (T : ℝ)))) := by
      apply Finset.sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_left (averaged_opening_le lp demand eta hh heta T hT v)
        (lp.buying_nonneg v)
    _ = (1 + eta) * ((∑ v, lp.buying v * PriceWeights.totalCharge eta (used lp demand eta v) T) /
        (T : ℝ) + (∑ v, lp.buying v) * Real.log (h : ℝ) / (eta * (T : ℝ))) := by
      simp only [Finset.sum_div, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by rw [total_buying_charge]

theorem averaged_rental_eq (T : ℕ) (hT : 0 < T) :
    fractionalRental (averaged lp demand eta T hT) demand =
      (∑ t ∈ Finset.range T, roundRental lp demand eta t) / (T : ℝ) :=
  AveragePaths.averaged_rental lp (sample lp demand eta) T hT demand

theorem averaged_rental_nonneg (hd : ∀ i, 0 ≤ demand i) (T : ℕ) (hT : 0 < T) :
    0 ≤ fractionalRental (averaged lp demand eta T hT) demand := by
  rw [averaged_rental_eq]
  exact div_nonneg (Finset.sum_nonneg fun t _ => roundRental_nonneg lp demand eta hd t)
    (Nat.cast_nonneg _)

theorem mean_total_price (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T, roundBuying lp demand eta t) / (T : ℝ) +
      fractionalRental (averaged lp demand eta T hT) demand =
        (∑ t ∈ Finset.range T, roundCost lp demand eta t) / (T : ℝ) := by
  rw [averaged_rental_eq, ← add_div, ← Finset.sum_add_distrib]
  simp_rw [roundCost_decomposition]

/-- A successful test returns the actual uniform path mixture. Its cost is at
most `(1+eta)^2 G`; the hypotheses are the checked round prices and the stated
number of rounds, not an approximation-oracle premise. -/
theorem successful_cost_bound (hh : 0 < h) (heta : 0 < eta)
    (hd : ∀ i, 0 ≤ demand i) (T : ℕ) (hT : 0 < T) (Gbound : ℝ) (hG : 0 ≤ Gbound)
    (r : ℕ) (priceBudget : (∑ v, lp.buying v) ≤ (r : ℝ) * Gbound)
    (rounds : (r : ℝ) * Real.log (h : ℝ) ≤ eta ^ 2 * (T : ℝ))
    (successful : ∀ t < T, roundCost lp demand eta t ≤ Gbound) :
    Deletion.objective (averaged lp demand eta T hT) demand ≤ (1 + eta) ^ 2 * Gbound := by
  have hTp : (0 : ℝ) < T := by exact_mod_cast hT
  have hlog : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ h from hh))
  have hinitial : (∑ v, lp.buying v) * Real.log (h : ℝ) / (eta * (T : ℝ)) ≤ eta * Gbound := by
    apply (div_le_iff₀ (mul_pos heta hTp)).mpr
    have hprice := mul_le_mul_of_nonneg_right priceBudget hlog
    have htime := mul_le_mul_of_nonneg_right rounds hG
    nlinarith
  have hmean : (∑ t ∈ Finset.range T, roundCost lp demand eta t) / (T : ℝ) ≤ Gbound := by
    apply (div_le_iff₀ hTp).mpr
    calc
      _ ≤ ∑ _t ∈ Finset.range T, Gbound :=
        Finset.sum_le_sum fun t ht => successful t (Finset.mem_range.mp ht)
      _ = _ := by simp [mul_comm]
  have hr := averaged_rental_nonneg lp demand eta hd T hT
  have hb := averaged_buying_le lp demand eta hh heta T hT
  have hm := mean_total_price lp demand eta T hT
  have hfactor : 0 ≤ 1 + eta := by positivity
  have hbudget := mul_le_mul_of_nonneg_left hinitial hfactor
  have hmean' := mul_le_mul_of_nonneg_left hmean hfactor
  have hrental := mul_nonneg heta.le hr
  unfold Deletion.objective
  nlinarith

end BuyAtBulkTight.Solver.CombinatorialRun
