import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! Actual multiplicative price updates at one resource, with logarithmic regret. -/
noncomputable section
namespace BuyAtBulkTight.Solver.PriceWeights
open scoped BigOperators
variable {h : ℕ}

def indicator (used : ℕ → Fin h → Bool) (t : ℕ) (i : Fin h) : ℝ :=
  if used t i then 1 else 0

def count (used : ℕ → Fin h → Bool) (T : ℕ) (i : Fin h) : ℕ :=
  ∑ t ∈ Finset.range T, if used t i then 1 else 0

def weight (eta : ℝ) (used : ℕ → Fin h → Bool) (T : ℕ) (i : Fin h) : ℝ :=
  (1 + eta) ^ count used T i

def mass (eta : ℝ) (used : ℕ → Fin h → Bool) (T : ℕ) : ℝ :=
  ∑ i, weight eta used T i

def share (eta : ℝ) (used : ℕ → Fin h → Bool) (T : ℕ) (i : Fin h) : ℝ :=
  weight eta used T i / mass eta used T

def charge (eta : ℝ) (used : ℕ → Fin h → Bool) (T : ℕ) : ℝ :=
  ∑ i, share eta used T i * indicator used T i

def totalCharge (eta : ℝ) (used : ℕ → Fin h → Bool) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, charge eta used t

theorem indicator_nonneg (used : ℕ → Fin h → Bool) (t : ℕ) (i : Fin h) :
    0 ≤ indicator used t i := by
  unfold indicator
  split_ifs <;> norm_num

theorem indicator_le_one (used : ℕ → Fin h → Bool) (t : ℕ) (i : Fin h) :
    indicator used t i ≤ 1 := by
  unfold indicator
  split_ifs <;> norm_num

@[simp] theorem count_zero (used : ℕ → Fin h → Bool) (i : Fin h) : count used 0 i = 0 := by
  simp [count]

theorem count_succ (used : ℕ → Fin h → Bool) (T : ℕ) (i : Fin h) :
    count used (T+1) i = count used T i + if used T i then 1 else 0 := by
  unfold count
  rw [Finset.sum_range_succ]

theorem count_cast (used : ℕ → Fin h → Bool) (T : ℕ) (i : Fin h) :
    (count used T i : ℝ) = ∑ t ∈ Finset.range T, indicator used t i := by
  simp [count, indicator, Nat.cast_sum]

@[simp] theorem weight_zero (eta : ℝ) (used : ℕ → Fin h → Bool) (i : Fin h) :
    weight eta used 0 i = 1 := by simp [weight]

theorem weight_succ (eta : ℝ) (used : ℕ → Fin h → Bool) (T : ℕ) (i : Fin h) :
    weight eta used (T+1) i = weight eta used T i * (1 + eta * indicator used T i) := by
  rw [weight, count_succ, pow_add]
  cases he : used T i <;> simp [he, indicator, weight]

theorem weight_pos (eta : ℝ) (heta : 0 ≤ eta) (used : ℕ → Fin h → Bool)
    (T : ℕ) (i : Fin h) : 0 < weight eta used T i := by
  unfold weight
  exact pow_pos (by positivity) _

theorem weight_le_mass (eta : ℝ) (heta : 0 ≤ eta) (used : ℕ → Fin h → Bool)
    (T : ℕ) (i : Fin h) : weight eta used T i ≤ mass eta used T :=
  Finset.single_le_sum (fun j _ => (weight_pos eta heta used T j).le) (Finset.mem_univ i)

theorem mass_pos (hh : 0 < h) (eta : ℝ) (heta : 0 ≤ eta)
    (used : ℕ → Fin h → Bool) (T : ℕ) : 0 < mass eta used T :=
  (weight_pos eta heta used T ⟨0, hh⟩).trans_le (weight_le_mass eta heta used T ⟨0, hh⟩)

@[simp] theorem mass_zero (eta : ℝ) (used : ℕ → Fin h → Bool) : mass eta used 0 = h := by
  simp [mass]

theorem share_nonneg (hh : 0 < h) (eta : ℝ) (heta : 0 ≤ eta)
    (used : ℕ → Fin h → Bool) (T : ℕ) (i : Fin h) : 0 ≤ share eta used T i :=
  div_nonneg (weight_pos eta heta used T i).le (mass_pos hh eta heta used T).le

theorem sum_share_eq_one (hh : 0 < h) (eta : ℝ) (heta : 0 ≤ eta)
    (used : ℕ → Fin h → Bool) (T : ℕ) : ∑ i, share eta used T i = 1 := by
  unfold share
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self (mass_pos hh eta heta used T).ne'

theorem charge_nonneg (hh : 0 < h) (eta : ℝ) (heta : 0 ≤ eta)
    (used : ℕ → Fin h → Bool) (T : ℕ) : 0 ≤ charge eta used T :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (share_nonneg hh eta heta used T i) (indicator_nonneg used T i)

theorem charge_le_one (hh : 0 < h) (eta : ℝ) (heta : 0 ≤ eta)
    (used : ℕ → Fin h → Bool) (T : ℕ) : charge eta used T ≤ 1 := by
  rw [← sum_share_eq_one hh eta heta used T]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_of_le_one_right (share_nonneg hh eta heta used T i) (indicator_le_one used T i)

theorem mass_mul_charge (hh : 0 < h) (eta : ℝ) (heta : 0 ≤ eta)
    (used : ℕ → Fin h → Bool) (T : ℕ) :
    mass eta used T * charge eta used T = ∑ i, weight eta used T i * indicator used T i := by
  unfold charge share
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(mass_pos hh eta heta used T).ne']

theorem mass_succ (hh : 0 < h) (eta : ℝ) (heta : 0 ≤ eta)
    (used : ℕ → Fin h → Bool) (T : ℕ) :
    mass eta used (T+1) = mass eta used T * (1 + eta * charge eta used T) := by
  calc
    _ = (∑ i, weight eta used T i) + eta * ∑ i, weight eta used T i * indicator used T i := by
      simp only [mass, weight_succ, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = mass eta used T + eta * (mass eta used T * charge eta used T) := by
      rw [mass_mul_charge hh eta heta used T]
      rfl
    _ = _ := by ring

theorem log_mass_step (hh : 0 < h) (eta : ℝ) (heta : 0 ≤ eta)
    (used : ℕ → Fin h → Bool) (T : ℕ) :
    Real.log (mass eta used (T+1)) ≤ Real.log (mass eta used T) + eta * charge eta used T := by
  have hfactor : 0 < 1 + eta * charge eta used T :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg heta (charge_nonneg hh eta heta used T))
  rw [mass_succ hh eta heta used T, Real.log_mul (mass_pos hh eta heta used T).ne' hfactor.ne']
  have hl := Real.log_le_sub_one_of_pos hfactor
  linarith

theorem log_mass_bound (hh : 0 < h) (eta : ℝ) (heta : 0 ≤ eta)
    (used : ℕ → Fin h → Bool) (T : ℕ) :
    Real.log (mass eta used T) ≤ Real.log (h : ℝ) + eta * totalCharge eta used T := by
  induction T with
  | zero => simp [totalCharge]
  | succ T ih =>
    have hstep := log_mass_step hh eta heta used T
    simp only [totalCharge, Finset.sum_range_succ] at *
    nlinarith

/-- The exact logarithmic potential bound, before weakening the logarithm. -/
theorem count_log_bound (hh : 0 < h) (eta : ℝ) (heta : 0 ≤ eta)
    (used : ℕ → Fin h → Bool) (T : ℕ) (i : Fin h) :
    (count used T i : ℝ) * Real.log (1 + eta) ≤
      Real.log (h : ℝ) + eta * totalCharge eta used T := by
  have hlog := Real.log_le_log (weight_pos eta heta used T i) (weight_le_mass eta heta used T i)
  rw [weight, Real.log_pow] at hlog
  exact hlog.trans (log_mass_bound hh eta heta used T)

theorem eta_div_le_log (eta : ℝ) (heta : 0 ≤ eta) :
    eta / (1 + eta) ≤ Real.log (1 + eta) := by
  have hpos : 0 < 1 + eta := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have heq : 1 - (1 + eta)⁻¹ = eta / (1 + eta) := by
    field_simp
    ring
  rwa [heq] at hlog

/-- The per-resource regret inequality used by the combinatorial LP solver. -/
theorem count_bound (hh : 0 < h) (eta : ℝ) (heta : 0 ≤ eta)
    (used : ℕ → Fin h → Bool) (T : ℕ) (i : Fin h) :
    (eta / (1 + eta)) * (count used T i : ℝ) ≤
      Real.log (h : ℝ) + eta * totalCharge eta used T := by
  calc
    _ ≤ Real.log (1 + eta) * (count used T i : ℝ) :=
      mul_le_mul_of_nonneg_right (eta_div_le_log eta heta) (Nat.cast_nonneg _)
    _ = (count used T i : ℝ) * Real.log (1 + eta) := by ring
    _ ≤ _ := count_log_bound hh eta heta used T i

/-- The same estimate in the uniform-mixture form used for the output LP. -/
theorem mean_count_bound (hh : 0 < h) (eta : ℝ) (heta : 0 < eta)
    (used : ℕ → Fin h → Bool) (T : ℕ) (hT : 0 < T) (i : Fin h) :
    (count used T i : ℝ) / (T : ℝ) ≤
      (1 + eta) * (totalCharge eta used T / (T : ℝ) +
        Real.log (h : ℝ) / (eta * (T : ℝ))) := by
  have hTp : (0 : ℝ) < T := by exact_mod_cast hT
  have hbase : 0 < 1 + eta := by positivity
  have hscale : 0 ≤ (1 + eta) / (eta * (T : ℝ)) := by positivity
  calc
    _ = ((1 + eta) / (eta * (T : ℝ))) *
        ((eta / (1 + eta)) * (count used T i : ℝ)) := by
      field_simp [heta.ne', hTp.ne', hbase.ne']
    _ ≤ ((1 + eta) / (eta * (T : ℝ))) *
        (Real.log (h : ℝ) + eta * totalCharge eta used T) :=
      mul_le_mul_of_nonneg_left (count_bound hh eta heta.le used T i) hscale
    _ = _ := by field_simp <;> ring

end BuyAtBulkTight.Solver.PriceWeights
