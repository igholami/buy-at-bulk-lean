import Mathlib.Analysis.Convex.Jensen
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Costs on the declared finite load interval

Every use of subadditivity below keeps the sum of its arguments at most
`D`.  No extension of a tariff beyond the total demand is assumed.
-/

noncomputable section
namespace BuyAtBulkTight.Tariff

open scoped BigOperators

def SubadditiveOn (D : ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ D → C (x + y) ≤ C x + C y

theorem concave_share {D : ℝ} {C : ℝ → ℝ}
    (hC : ConcaveOn ℝ (Set.Icc 0 D) C) (h0 : C 0 = 0)
    {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) (ht : 0 < t) (htD : t ≤ D) :
    (x / t) * C t ≤ C x := by
  have hc : (x / t) * C t + (1 - x / t) * C 0 ≤
      C ((x / t) * t + (1 - x / t) * 0) :=
    hC.2 ⟨le_of_lt ht, htD⟩ ⟨le_rfl, (le_of_lt ht).trans htD⟩
      (div_nonneg hx (le_of_lt ht))
    (sub_nonneg.mpr ((div_le_one ht).mpr hxt)) (by ring)
  simpa only [smul_eq_mul, h0, mul_zero, add_zero, div_mul_cancel₀ _ (ne_of_gt ht)] using hc

/-- A concave zero-at-zero tariff is subadditive on its own domain. -/
theorem concave_subadditive {D : ℝ} {C : ℝ → ℝ}
    (hC : ConcaveOn ℝ (Set.Icc 0 D) C) (h0 : C 0 = 0) : SubadditiveOn D C := by
  intro x y hx hy hD
  by_cases hxy : x + y = 0
  · have x0 : x = 0 := by linarith
    have y0 : y = 0 := by linarith
    simp [x0, y0, h0]
  · have ht : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
    have hxC := concave_share hC h0 hx (by linarith : x ≤ x + y) ht hD
    have hyC := concave_share hC h0 hy (by linarith : y ≤ x + y) ht hD
    have he : (x / (x + y)) * C (x + y) + (y / (x + y)) * C (x + y) =
        C (x + y) := by field_simp
    linarith

theorem subadditive_sum {A : Type*} [DecidableEq A] {D : ℝ} {C : ℝ → ℝ}
    (hC : SubadditiveOn D C) (h0 : C 0 = 0) (s : Finset A) (x : A → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hs : ∑ i ∈ s, x i ≤ D) :
    C (∑ i ∈ s, x i) ≤ ∑ i ∈ s, C (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert a s ha ih =>
      have ha0 := hx a (Finset.mem_insert_self a s)
      have hs0 : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
      have sum0 := Finset.sum_nonneg hs0
      have small : ∑ i ∈ s, x i ≤ D := by
        rw [Finset.sum_insert ha] at hs
        linarith
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hC _ _ ha0 sum0 (by simpa [Finset.sum_insert ha] using hs)).trans
        (add_le_add le_rfl (ih hs0 small))

/-- Splitting into `ceil (x/d)` equal pieces proves the comparison used for
subadditive tariffs, without evaluating the tariff above `D`. -/
theorem subadditive_piece_bound {D : ℝ} {C : ℝ → ℝ}
    (hC : SubadditiveOn D C) (h0 : C 0 = 0)
    (mono : MonotoneOn C (Set.Icc 0 D)) {x d : ℝ}
    (hx : 0 ≤ x) (hxD : x ≤ D) (hd : 0 < d) (hdD : d ≤ D) :
    C x ≤ C d * ((if 0 < x then 1 else 0) + x / d) := by
  by_cases hxpos : 0 < x
  · let n : ℕ := ⌈x / d⌉₊
    have hn : 0 < n := Nat.ceil_pos.mpr (div_pos hxpos hd)
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnr
    have piece0 : 0 ≤ x / n := div_nonneg hx (le_of_lt hnr)
    have piece_le : x / n ≤ d := by
      apply (div_le_iff₀ hnr).mpr
      have := (div_le_iff₀ hd).mp (Nat.le_ceil (x / d))
      nlinarith
    have sum_eq : (∑ _i : Fin n, x / (n : ℝ)) = x := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have bound := subadditive_sum hC h0 (Finset.univ : Finset (Fin n))
      (fun _ => x / (n : ℝ)) (fun _ _ => piece0) (by simpa [sum_eq] using hxD)
    rw [sum_eq] at bound
    have cost_le := mono ⟨piece0, piece_le.trans hdD⟩ ⟨le_of_lt hd, hdD⟩ piece_le
    have Cd0 : 0 ≤ C d := by
      have h := mono ⟨le_rfl, (le_of_lt hd).trans hdD⟩ ⟨le_of_lt hd, hdD⟩ (le_of_lt hd)
      simpa only [h0] using h
    have ceil_le : (n : ℝ) ≤ x / d + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (div_nonneg hx (le_of_lt hd)))
    calc
      C x ≤ (n : ℝ) * C (x / (n : ℝ)) := by simpa using bound
      _ ≤ (n : ℝ) * C d := mul_le_mul_of_nonneg_left cost_le (le_of_lt hnr)
      _ ≤ (x / d + 1) * C d := mul_le_mul_of_nonneg_right ceil_le Cd0
      _ = _ := by simp [hxpos]; ring
  · have x0 : x = 0 := le_antisymm (le_of_not_gt hxpos) hx
    simp [x0, h0]

end BuyAtBulkTight.Tariff
