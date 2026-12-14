import BuyAtBulkTight.Solver.SequentialModel

set_option autoImplicit false

/-! Weak duality is proved directly from finite path flows. Consequently the
oracle's exact single-request identity really certifies a minimum excess flow. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators

theorem excess_charge_le {beta p y x : ℝ} (hp0 : 0 ≤ p) (hpb : p ≤ beta) :
    p*(y-x) ≤ beta*max (y-x) 0 := by
  by_cases hxy : 0 ≤ y-x
  · rw [max_eq_left hxy]
    exact mul_le_mul_of_nonneg_right hpb hxy
  · rw [max_eq_right (le_of_not_ge hxy)]
    simp only [mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hp0 (le_of_not_ge hxy)

variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
namespace ResourceSystem
variable (S : ResourceSystem R h P)

theorem excess_weak_duality (i : Fin h) (x price : R → ℝ)
    (pnonneg : ∀ v, 0 ≤ price v) (pbound : ∀ v, price v ≤ S.buying v)
    (f : UnitFlow (P i)) : S.distance i price - ∑ v, price v*x v ≤ S.excessCost i x f := by
  have hd := S.distance_le_flow i price f
  have hc : (∑ v, (S.rental i v+price v)*S.load i f v) - (∑ v, price v*x v) ≤
      S.excessCost i x f := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro v _
    have he := excess_charge_le (y := S.load i f v) (x := x v) (pnonneg v) (pbound v)
    nlinarith
  exact (sub_le_sub_right hd _).trans hc

theorem ExcessResponse.minimizes {i : Fin h} {x : R → ℝ} (response : S.ExcessResponse i x)
    (f : UnitFlow (P i)) : S.excessCost i x response.flow ≤ S.excessCost i x f := by
  rw [response.primal_dual]
  exact S.excess_weak_duality i x response.price response.price_nonneg response.price_le f

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential
