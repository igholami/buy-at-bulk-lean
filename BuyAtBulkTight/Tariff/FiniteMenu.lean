import BuyAtBulkTight.Tariff.MenuAllocation
import Mathlib.Data.Finset.Lattice.Fold

/-! Finite affine menus, including their zero-cost value at zero traffic. -/

noncomputable section
namespace BuyAtBulkTight.Tariff
open scoped BigOperators

structure FiniteMenu (A : Type*) where
  buying : A → ℝ
  rental : A → ℝ
  buying_nonneg : ∀ a, 0 ≤ buying a
  rental_nonneg : ∀ a, 0 ≤ rental a

namespace FiniteMenu
variable {A : Type*} [Fintype A] [Nonempty A] (M : FiniteMenu A)

def line (a : A) (u : ℝ) : ℝ := M.buying a + M.rental a * u

def value (u : ℝ) : ℝ :=
  if u = 0 then 0 else Finset.univ.inf' Finset.univ_nonempty (fun a => M.line a u)

@[simp] theorem value_zero : M.value 0 = 0 := by simp [value]

theorem value_le_line (a : A) {u : ℝ} (hu : 0 ≤ u) : M.value u ≤ M.line a u := by
  by_cases hzero : u = 0
  · simpa [hzero, line] using M.buying_nonneg a
  · simp only [value, ite_eq_right hzero]
    exact Finset.inf'_le _ (Finset.mem_univ a)

theorem value_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ M.value u := by
  by_cases hzero : u = 0
  · simp [hzero]
  · simp only [value, ite_eq_right hzero]
    apply Finset.le_inf'
    intro a _
    exact add_nonneg (M.buying_nonneg a) (mul_nonneg (M.rental_nonneg a) hu)

theorem value_attained {u : ℝ} (hu : u ≠ 0) : ∃ a, M.value u = M.line a u := by
  have h : Finset.univ.inf' Finset.univ_nonempty (fun a => M.line a u) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun a => M.line a u) := le_rfl
  obtain ⟨a, ha, ham⟩ := (Finset.inf'_le_iff Finset.univ_nonempty).mp h
  refine ⟨a, ?_⟩
  simp only [value, ite_eq_right hu]
  exact le_antisymm (Finset.inf'_le _ ha) ham

theorem monotone (D : ℝ) : MonotoneOn M.value (Set.Icc 0 D) := by
  intro x hx y hy hxy
  by_cases hy0 : y = 0
  · have hx0 : x = 0 := le_antisymm (by simpa [hy0] using hxy) hx.1
    simp [hx0, hy0]
  · obtain ⟨a, ha⟩ := M.value_attained hy0
    rw [ha]
    refine (M.value_le_line a hx.1).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (M.rental_nonneg a))

theorem concave (D : ℝ) : ConcaveOn ℝ (Set.Icc 0 D) M.value := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  by_cases hz : a * x + b * y = 0
  · have ax : a * x = 0 := by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
    have by0 : b * y = 0 := by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
    have aC : a * M.value x = 0 := by
      rcases mul_eq_zero.mp ax with ha0 | hx0
      · simp [ha0]
      · simp [hx0]
    have bC : b * M.value y = 0 := by
      rcases mul_eq_zero.mp by0 with hb0 | hy0
      · simp [hb0]
      · simp [hy0]
    simp [hz, aC, bC]
  · obtain ⟨k, hk⟩ := M.value_attained hz
    rw [hk]
    calc
      _ ≤ a * M.line k x + b * M.line k y := add_le_add
        (mul_le_mul_of_nonneg_left (M.value_le_line k hx.1) ha)
        (mul_le_mul_of_nonneg_left (M.value_le_line k hy.1) hb)
      _ = M.line k (a * x + b * y) := by
        unfold line
        calc
          _ = (a + b) * M.buying k + M.rental k * (a * x + b * y) := by ring
          _ = _ := by rw [hab, one_mul]

/-- The actual finite-menu value has an attained local LP optimum equal
to the layer benchmark, for all numbers of requests and options. -/
theorem local_lp_exact {h : ℕ} (L : ThroughputLayers h) :
    ∃ optimum : LocalMenuSolution L A, optimum.cost M.buying M.rental = L.payment M.value ∧
      ∀ other : LocalMenuSolution L A, L.payment M.value ≤ other.cost M.buying M.rental := by
  apply L.menu_lp_exact M.buying M.rental M.value_zero (M.concave _)
  · intro a u hu _
    exact M.value_le_line a hu
  · intro j
    exact M.value_attained (ne_of_gt (L.load_pos j.isLt))

end FiniteMenu
end BuyAtBulkTight.Tariff
