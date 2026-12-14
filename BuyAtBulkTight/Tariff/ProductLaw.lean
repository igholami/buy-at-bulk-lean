import BuyAtBulkTight.Tariff.FiniteExpectation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Independent finite choices at the vertices, with exact single-copy marginals. -/

noncomputable section
namespace BuyAtBulkTight.Tariff

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → Type*} [∀ v, Fintype (J v)] [∀ v, DecidableEq (J v)]

def productWeight (q : ∀ v, J v → ℝ) (σ : ∀ v, J v) : ℝ := ∏ v, q v (σ v)

theorem productWeight_nonneg {q : ∀ v, J v → ℝ} (hq : ∀ v j, 0 ≤ q v j) (σ : ∀ v, J v) :
    0 ≤ productWeight q σ := Finset.prod_nonneg (fun v _ => hq v (σ v))

theorem sum_productWeight {q : ∀ v, J v → ℝ} (hq : ∀ v, ∑ j, q v j = 1) :
    (∑ σ, productWeight q σ) = 1 := by
  classical
  have h := Finset.prod_univ_sum (fun v => (Finset.univ : Finset (J v))) q
  simpa [productWeight, hq] using h.symm

def productLaw (q : ∀ v, J v → ℝ) (nonnegative : ∀ v j, 0 ≤ q v j)
    (total : ∀ v, ∑ j, q v j = 1) : FiniteLaw (∀ v, J v) where
  weight := productWeight q
  nonnegative := productWeight_nonneg nonnegative
  total := sum_productWeight total

/-- Restricting the product space to one prescribed copy gives exactly
that copy's prescribed probability. -/
theorem productWeight_marginal {q : ∀ v, J v → ℝ} (hq : ∀ v, ∑ j, q v j = 1)
    (v : V) (j : J v) :
    (∑ σ, if σ v = j then productWeight q σ else 0) = q v j := by
  classical
  let sets : ∀ u, Finset (J u) := fun u => Finset.univ
  have hsets : Fintype.piFinset (Function.update sets v {j}) =
      (Finset.univ : Finset (∀ u, J u)).filter (fun σ => σ v = j) := by
    simpa [sets] using Fintype.piFinset_update_singleton_eq_filter_piFinset_eq sets v
      (a := j) (Finset.mem_univ j)
  rw [← Finset.sum_filter, ← hsets]
  unfold productWeight
  rw [← Finset.prod_univ_sum]
  calc
    _ = ∏ u : V, if u = v then q v j else 1 := by
      apply Finset.prod_congr rfl
      intro u _
      by_cases huv : u = v
      · subst u
        simp
      · simp [Function.update_of_ne huv, sets, hq, huv]
    _ = q v j := by simp

end BuyAtBulkTight.Tariff
