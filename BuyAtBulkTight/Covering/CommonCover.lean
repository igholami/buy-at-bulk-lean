import BuyAtBulkTight.Covering.GreedyCharges
import BuyAtBulkTight.Covering.LogarithmicTail

/-! The finite common covering theorem, with both the harmonic and
price-sensitive bounds proved from the minimum-ratio greedy algorithm. -/

noncomputable section
namespace BuyAtBulkTight.Covering

open scoped BigOperators

variable {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]

theorem exists_common_cover (A : R → Finset V) (U : Finset R)
    (buying opening : V → ℝ) (hb : ∀ v, 0 ≤ buying v) (hx : ∀ v, 0 ≤ opening v)
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hcover : ∀ r ∈ U, α ≤ ∑ v ∈ A r, opening v)
    (N H : ℕ) (hrows : U.card ≤ N)
    (hlog : Real.log (N : ℝ) ≤ (7 / 8 : ℝ) * H) :
    ∃ S : Finset V, (∀ r ∈ U, (S ∩ A r).Nonempty) ∧
      (∑ v ∈ S, buying v) ≤ (U.card : ℝ) * t + (1 / α) *
        ∑ v, buying v * opening v *
          min (1 + (7 / 8 : ℝ) * H) (logPlus (buying v / t)) := by
  obtain ⟨S, hS, hcost⟩ := exists_greedy_cover_truncated A U buying opening hb hx hα hcover t
  refine ⟨S, hS, hcost.trans ?_⟩
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) hα.le)
  apply Finset.sum_le_sum
  intro v _
  have hdegree : degree A U v ≤ N :=
    (Finset.card_le_card (incident_subset A U v)).trans hrows
  have htail := (truncatedSum_mono (buying v) t hdegree).trans
    (truncatedSum_le_min (hb v) ht N H hlog)
  convert mul_le_mul_of_nonneg_left htail (hx v) using 1
  ring

/-- The numerical range of levels in the manuscript implies its common
cover purchase bound.  This version uses the algebraically equal ratio
`b_v / (B/(2ρh))` for `4b_v/τ₀`. -/
theorem common_cover_purchase (A : R → Finset V) (U : Finset R)
    (buying opening : V → ℝ) (hb : ∀ v, 0 ≤ buying v) (hx : ∀ v, 0 ≤ opening v)
    (B ρ : ℝ) (hB : 0 < B) (hρ : 0 < ρ) (h H J : ℕ)
    (hh : 0 < h) (hJ : 0 < J) (hJH : 2 * J + 1 ≤ H)
    (hpower : (2 * h : ℝ) ≤ (2 : ℝ) ^ H)
    (hrows : U.card ≤ 2 * h * J)
    (hcover : ∀ r ∈ U, ρ / 21 ≤ ∑ v ∈ A r, opening v) :
    ∃ S : Finset V, (∀ r ∈ U, (S ∩ A r).Nonempty) ∧
      (∑ v ∈ S, buying v) ≤ ((H : ℝ) - 1) * B / (2 * ρ) + (21 / ρ) *
        ∑ v, buying v * opening v * min (1 + (7 / 8 : ℝ) * H)
          (logPlus (buying v / (B / (2 * ρ * h)))) := by
  have hhreal : (0 : ℝ) < h := by exact_mod_cast hh
  have ht : 0 < B / (2 * ρ * h) := by positivity
  have hN : 0 < 2 * h * J := by positivity
  have hNH : ((2 * h * J : ℕ) : ℝ) ≤ (2 : ℝ) ^ H * J := by
    push_cast
    exact mul_le_mul_of_nonneg_right hpower (Nat.cast_nonneg J)
  have hlog := log_row_count_le H J (2 * h * J) hJ hJH hN hNH
  obtain ⟨S, hS, hcost⟩ := exists_common_cover A U buying opening hb hx
    (show 0 < ρ / 21 by positivity) ht hcover (2 * h * J) H hrows hlog
  refine ⟨S, hS, ?_⟩
  have hinitial : (U.card : ℝ) * (B / (2 * ρ * h)) ≤
      ((H : ℝ) - 1) * B / (2 * ρ) := by
    have hrowsreal : (U.card : ℝ) ≤ 2 * (h : ℝ) * J := by exact_mod_cast hrows
    have hJHreal : 2 * (J : ℝ) + 1 ≤ H := by exact_mod_cast hJH
    calc
      _ ≤ (2 * (h : ℝ) * J) * (B / (2 * ρ * h)) :=
        mul_le_mul_of_nonneg_right hrowsreal ht.le
      _ = (2 * (J : ℝ)) * (B / (2 * ρ)) := by field_simp
      _ ≤ ((H : ℝ) - 1) * (B / (2 * ρ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hfactor : 1 / (ρ / 21) = 21 / ρ := by field_simp
  rw [hfactor] at hcost
  exact hcost.trans (add_le_add hinitial le_rfl)

omit [DecidableEq V] in
theorem sum_purchase_terms_positive_only (buying opening : V → ℝ)
    (hb : ∀ v, 0 ≤ buying v) (factor : V → ℝ) :
    (∑ v, buying v * opening v * factor v) =
      ∑ v ∈ Finset.univ.filter (fun v => 0 < buying v),
        buying v * opening v * factor v := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro v _ hv
  have hnot : ¬ 0 < buying v := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hv
  have hzero : buying v = 0 := le_antisymm (le_of_not_gt hnot) (hb v)
  simp [hzero]

end BuyAtBulkTight.Covering
