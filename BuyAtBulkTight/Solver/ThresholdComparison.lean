import BuyAtBulkTight.Solver.CombinatorialRun

set_option autoImplicit false

/-! Pricing comparisons depend on available paths and costs, independently of seed flows. -/
noncomputable section
namespace BuyAtBulkTight.Solver
open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}

namespace PricedPaths
variable (lp other : FinitePathLP G (Fin h) P)

theorem pathCost_eq_of_support (support : ∀ i p,
    (lp.path i p).val.support = (other.path i p).val.support)
    (charges : Fin h → V → ℝ) (i : Fin h) (p : P i) :
    pathCost lp charges i p = pathCost other charges i p := by
  unfold pathCost walkCost
  rw [support]

theorem totalPrice_eq_of_data
    (paths : ∀ i, lp.paths i = other.paths i)
    (support : ∀ i p, (lp.path i p).val.support = (other.path i p).val.support)
    (length : lp.length = other.length) (demand : Fin h → ℝ) (shares : Fin h → V → ℝ) :
    totalPrice lp demand shares = totalPrice other demand shares := by
  have hc : charges lp demand shares = charges other demand shares := by
    funext i v
    simp [charges, length]
  unfold totalPrice
  rw [← hc]
  apply Finset.sum_congr rfl
  intro i _
  apply le_antisymm
  · calc
      _ ≤ pathCost lp (charges lp demand shares) i (chooseIndex other (charges lp demand shares) i) := by
        apply choose_le
        rw [paths]
        exact choose_mem other _ i
      _ = _ := pathCost_eq_of_support lp other support _ i _
  · calc
      _ ≤ pathCost other (charges lp demand shares) i (chooseIndex lp (charges lp demand shares) i) := by
        apply choose_le
        rw [← paths]
        exact choose_mem lp _ i
      _ = _ := (pathCost_eq_of_support lp other support _ i _).symm

/-- A second feasible solution on the same path inventory bounds the price of
the chosen routes, irrespective of the first solution's seed flow/opening. -/
theorem totalPrice_le_comparator
    (paths : ∀ i, lp.paths i = other.paths i)
    (support : ∀ i p, (lp.path i p).val.support = (other.path i p).val.support)
    (length : lp.length = other.length) (demand : Fin h → ℝ) (shares : Fin h → V → ℝ)
    (hnon : ∀ i v, 0 ≤ shares i v) (hsum : ∀ v, ∑ i, shares i v = other.buying v) :
    totalPrice lp demand shares ≤ Deletion.objective other demand := by
  rw [totalPrice_eq_of_data lp other paths support length]
  exact totalPrice_le_objective other demand shares hnon hsum

end PricedPaths

namespace CombinatorialRun

theorem roundCost_le_comparator (lp other : FinitePathLP G (Fin h) P)
    (paths : ∀ i, lp.paths i = other.paths i)
    (support : ∀ i p, (lp.path i p).val.support = (other.path i p).val.support)
    (length : lp.length = other.length) (buying : lp.buying = other.buying)
    (demand : Fin h → ℝ) (eta : ℝ) (heta : 0 ≤ eta) (hh : 0 < h) (t : ℕ) :
    roundCost lp demand eta t ≤ Deletion.objective other demand := by
  apply PricedPaths.totalPrice_le_comparator lp other paths support length demand
    (roundShares lp demand eta t) (roundShares_nonneg lp demand eta hh heta t)
  intro v
  rw [roundShares_sum lp demand eta hh heta t, buying]

end CombinatorialRun
end BuyAtBulkTight.Solver
