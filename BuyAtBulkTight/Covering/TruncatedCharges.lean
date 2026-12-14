import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The truncated harmonic charges used by the common greedy cover. -/

noncomputable section
namespace BuyAtBulkTight.Covering

open scoped BigOperators

def excess (c t : ℝ) : ℝ := max 0 (c - t)

theorem excess_nonneg (c t : ℝ) : 0 ≤ excess c t := le_max_left _ _

theorem excess_mono {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    excess a t ≤ excess b t := max_le_max_left _ (sub_le_sub_right hab t)

def truncatedSum (b t : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, excess (b / (k + 1 : ℕ)) t

@[simp] theorem truncatedSum_zero (b t : ℝ) : truncatedSum b t 0 = 0 := by
  simp [truncatedSum]

theorem truncatedSum_succ (b t : ℝ) (n : ℕ) :
    truncatedSum b t (n + 1) = truncatedSum b t n + excess (b / (n + 1 : ℕ)) t := by
  exact Finset.sum_range_succ _ _

theorem truncatedSum_nonneg (b t : ℝ) (n : ℕ) : 0 ≤ truncatedSum b t n := by
  exact Finset.sum_nonneg fun _ _ => excess_nonneg _ _

theorem truncatedSum_mono (b t : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    truncatedSum b t m ≤ truncatedSum b t n := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
  intro k _ _
  exact excess_nonneg _ _

theorem rank_excess_antitone {b : ℝ} (hb : 0 ≤ b) (t : ℝ)
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    excess (b / (n : ℝ)) t ≤ excess (b / (m : ℝ)) t := by
  apply excess_mono
  apply div_le_div_of_nonneg_left hb (by exact_mod_cast hm)
  exact_mod_cast hmn

/-- A block of `n - m` newly covered rows, each charged at the current
degree-`n` ratio, is paid by the last `n - m` truncated harmonic terms. -/
theorem block_charge_le {b : ℝ} (hb : 0 ≤ b) (t : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ((n - m : ℕ) : ℝ) * excess (b / (n : ℝ)) t + truncatedSum b t m ≤
      truncatedSum b t n := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [truncatedSum_succ]
    have hdiff : ((n + 1 - m : ℕ) : ℝ) = ((n - m : ℕ) : ℝ) + 1 := by
      have hnat : n + 1 - m = (n - m) + 1 := by omega
      exact_mod_cast hnat
    rw [hdiff]
    by_cases hn : n = 0
    · subst n
      have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst m
      simp
    · have hmono := rank_excess_antitone hb t (Nat.pos_of_ne_zero hn) (Nat.le_succ n)
      have hscaled := mul_le_mul_of_nonneg_left hmono
        (by positivity : (0 : ℝ) ≤ ((n - m : ℕ) : ℝ))
      push_cast at hmono hscaled ⊢
      nlinarith

theorem excess_le_self {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) : excess c t ≤ c := by
  exact max_le hc (by linarith)

theorem self_le_threshold_add_excess (c t : ℝ) : c ≤ t + excess c t := by
  have h := le_max_right (0 : ℝ) (c - t)
  dsimp only [excess]
  linarith

end BuyAtBulkTight.Covering
