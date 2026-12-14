import BuyAtBulkTight.Solver.SequentialCost
import BuyAtBulkTight.Solver.PriceWeights

set_option autoImplicit false

/-! The logarithmic potential of the actual rounded and discounted iterates. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators

theorem log_update_lower (c : Parameters) {x u : ℝ} (hx : 0 < x)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.log x + (c.eta / (1+c.eta))*u ≤ Real.log (update c.denominator c.eta x u) := by
  have hf : 0 < 1+c.eta*u := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg c.eta_pos.le hu0)
  have hh := PriceWeights.eta_div_le_log (c.eta*u) (mul_nonneg c.eta_pos.le hu0)
  have hd : c.eta*u/(1+c.eta) ≤ c.eta*u/(1+c.eta*u) :=
    div_le_div_of_nonneg_left (mul_nonneg c.eta_pos.le hu0) hf (by nlinarith [c.eta_pos])
  have hg := Real.log_le_log (mul_pos hx hf) (gridRound_ge c.positive (x*(1+c.eta*u)))
  rw [Real.log_mul hx.ne' hf.ne'] at hg
  change Real.log x + Real.log (1+c.eta*u) ≤ Real.log (update c.denominator c.eta x u) at hg
  have he : c.eta*u/(1+c.eta) = (c.eta/(1+c.eta))*u := by ring
  rw [he] at hd
  linarith

theorem log_discount_lower (c : Parameters) {x : ℝ} (hx : 0 < x) :
    Real.log x + Real.log (1-c.eta) ≤ Real.log (discount c.denominator c.eta x) := by
  have he : 0 < 1-c.eta := by linarith [c.eta_lt_one]
  have hg := Real.log_le_log (mul_pos he hx) (gridRound_ge c.positive ((1-c.eta)*x))
  rw [Real.log_mul he.ne' hx.ne'] at hg
  exact (add_comm _ _).le.trans hg

theorem neg_log_discount_le (c : Parameters) : -Real.log (1-c.eta) ≤ c.eta/(1-c.eta) := by
  have hp : 0 < 1-c.eta := by linarith [c.eta_lt_one]
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have he : (1-c.eta)⁻¹-1 = c.eta/(1-c.eta) := by field_simp; ring
  linarith

theorem price_factor_le (c : Parameters) :
    (c.eta + 1/(1-c.eta))*(1+c.eta) ≤ 1+4*c.eta := by
  have hp : 0 < 1-c.eta := by linarith [c.eta_lt_one]
  have he : (c.eta + 1/(1-c.eta))*(1+c.eta) =
      ((c.eta*(1-c.eta)+1)*(1+c.eta))/(1-c.eta) := by field_simp <;> ring
  rw [he]
  apply (div_le_iff₀ hp).mpr
  have hh : 0 ≤ c.eta*(1-4*c.eta) := mul_nonneg c.eta_pos.le (by linarith [c.eta_le])
  have hc : 0 ≤ c.eta^3 := pow_nonneg c.eta_pos.le _
  nlinarith

variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
namespace ResourceSystem
variable (S : ResourceSystem R h P) (c : Parameters) (oracle : S.ExcessOracle c.denominator)

def normalizedPrice (t : ℕ) (i : Fin h) (v : R) : ℝ :=
  (S.reply c oracle t i).price v / S.buying v
def unitPriceSum (t : ℕ) (v : R) : ℝ := ∑ i, S.normalizedPrice c oracle t i v

theorem normalizedPrice_nonneg (t : ℕ) (i : Fin h) (v : R) :
    0 ≤ S.normalizedPrice c oracle t i v :=
  normalize_nonneg (S.buying_nonneg v) ((S.reply c oracle t i).price_nonneg v)

theorem normalizedPrice_le_one (t : ℕ) (i : Fin h) (v : R) :
    S.normalizedPrice c oracle t i v ≤ 1 :=
  normalize_le_one (S.buying_nonneg v) ((S.reply c oracle t i).price_le v)

theorem logarithmic_request (t : ℕ) (i : Fin h) (v : R) :
    (c.eta/(1+c.eta))*S.normalizedPrice c oracle t i v ≤
      Real.log ((S.openingAt c oracle t (i.val+1)).value v) -
        Real.log ((S.openingAt c oracle t i.val).value v) := by
  rw [S.openingAt_step c oracle t i v]
  have hl := log_update_lower c ((S.openingAt c oracle t i.val).pos c v)
    (S.normalizedPrice_nonneg c oracle t i v) (S.normalizedPrice_le_one c oracle t i v)
  exact (le_sub_iff_add_le').mpr hl

theorem logarithmic_sweep (t : ℕ) (v : R) :
    (c.eta/(1+c.eta))*S.unitPriceSum c oracle t v + Real.log (1-c.eta) ≤
      Real.log ((S.start c oracle (t+1)).value v) - Real.log ((S.start c oracle t).value v) := by
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => S.logarithmic_request c oracle t i v
  rw [sum_fin_differences (fun k => Real.log ((S.openingAt c oracle t k).value v)) h] at hs
  rw [← Finset.mul_sum] at hs
  have hd := log_discount_lower c ((S.endOpening c oracle t).pos c v)
  rw [← S.start_next c oracle t v] at hd
  change (c.eta/(1+c.eta))*S.unitPriceSum c oracle t v ≤
    Real.log ((S.endOpening c oracle t).value v) - Real.log ((S.start c oracle t).value v) at hs
  linarith

theorem logarithmic_total (T : ℕ) (v : R) :
    (c.eta/(1+c.eta))*(∑ t ∈ Finset.range T, S.unitPriceSum c oracle t v) +
      (T : ℝ)*Real.log (1-c.eta) ≤ Real.log ((S.start c oracle T).value v) - Real.log (spacing c.denominator) := by
  have hs := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => S.logarithmic_sweep c oracle t v
  rw [sum_differences (fun k => Real.log ((S.start c oracle k).value v)) T] at hs
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, start_initial] using hs

theorem log_start_range (T : ℕ) (v : R) :
    Real.log ((S.start c oracle T).value v) - Real.log (spacing c.denominator) ≤
      Real.log (2*(c.denominator : ℝ)) := by
  have hm : (0 : ℝ) < c.denominator := by exact_mod_cast c.positive
  have hb := Real.log_le_log ((S.start c oracle T).pos c v) ((S.start c oracle T).bounded c v).2
  have he : Real.log 2 - Real.log (spacing c.denominator) = Real.log (2*(c.denominator : ℝ)) := by
    simp only [spacing, one_div, Real.log_inv, sub_neg_eq_add]
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hm.ne']
  exact (sub_le_sub_right hb _).trans_eq he

/-- Total normalized price offered by one resource across the actual sweeps. -/
theorem total_unit_price_le (T : ℕ)
    (horizon : Real.log (2*(c.denominator : ℝ)) ≤ (T : ℝ)*c.eta^2) (v : R) :
    (∑ t ∈ Finset.range T, S.unitPriceSum c oracle t v) ≤ (T : ℝ)*(1+4*c.eta) := by
  have hlog := S.logarithmic_total c oracle T v
  have hrange := S.log_start_range c oracle T v
  have hdisc := mul_le_mul_of_nonneg_left (neg_log_discount_le c) (Nat.cast_nonneg T)
  have hraw : (c.eta/(1+c.eta))*(∑ t ∈ Finset.range T, S.unitPriceSum c oracle t v) ≤
      (T : ℝ)*(c.eta^2+c.eta/(1-c.eta)) := by nlinarith
  have hplus : 0 < 1+c.eta := by linarith [c.eta_pos]
  have hminus : 0 < 1-c.eta := by linarith [c.eta_lt_one]
  calc
    _ = ((1+c.eta)/c.eta)*((c.eta/(1+c.eta))*(∑ t ∈ Finset.range T, S.unitPriceSum c oracle t v)) := by
      field_simp [c.eta_pos.ne', hplus.ne']
    _ ≤ ((1+c.eta)/c.eta)*((T : ℝ)*(c.eta^2+c.eta/(1-c.eta))) :=
      mul_le_mul_of_nonneg_left hraw (div_nonneg hplus.le c.eta_pos.le)
    _ = (T : ℝ)*((c.eta+1/(1-c.eta))*(1+c.eta)) := by
      field_simp [c.eta_pos.ne', hminus.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (price_factor_le c) (Nat.cast_nonneg T)

theorem price_as_normalized (t : ℕ) (i : Fin h) (v : R) :
    (S.reply c oracle t i).price v = S.buying v * S.normalizedPrice c oracle t i v :=
  (normalize_cancel (S.buying_nonneg v) ((S.reply c oracle t i).price_nonneg v)
    ((S.reply c oracle t i).price_le v)).symm

theorem total_price_le (T : ℕ)
    (horizon : Real.log (2*(c.denominator : ℝ)) ≤ (T : ℝ)*c.eta^2) (v : R) :
    (∑ t ∈ Finset.range T, ∑ i, (S.reply c oracle t i).price v) ≤
      (T : ℝ)*(1+4*c.eta)*S.buying v := by
  simp_rw [S.price_as_normalized c oracle]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ S.buying v*((T : ℝ)*(1+4*c.eta)) := mul_le_mul_of_nonneg_left
      (S.total_unit_price_le c oracle T horizon v) (S.buying_nonneg v)
    _ = _ := by ring

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential
