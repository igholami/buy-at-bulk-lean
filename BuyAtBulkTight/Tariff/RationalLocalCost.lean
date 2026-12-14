import BuyAtBulkTight.Tariff.RationalLocal

/-! Exact cost of rational allocations and the converse local bound. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff
open scoped BigOperators

namespace RationalAllocation
variable {h : ℕ} {A : Type*} [Fintype A] (z demand : Fin h → ℚ)
  (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (hd : ∀ i, 0 < demand i) (pick : Fin h → A)

theorem rental_cast (a : A) :
    ((∑ i, demand i * (solution z demand hz0 hz1 hd pick).usage i a : ℚ) : ℝ) =
      ∑ j : Fin h, (rationalLayers z demand hz0 hz1 hd).demand j.val *
        ((rationalLayers z demand hz0 hz1 hd).menuAllocation pick).usage j a := by
  simp only [Rat.cast_sum,Rat.cast_mul,solution]
  simp_rw [usage_cast z demand hz0 hz1 hd pick]
  have hdemand : ∀ i, (demand i : ℝ) =
      (rationalLayers z demand hz0 hz1 hd).demand ((rationalLayerOrder z).symm i).val := by
    intro i
    exact (sortedLayers.demand_rank (fun j => (z j : ℝ)) (fun j => (demand j : ℝ))
      (fun j => by exact_mod_cast hz0 j) (fun j => by exact_mod_cast hz1 j)
      (fun j => by exact_mod_cast hd j) i).symm
  simp_rw [hdemand]
  exact Equiv.sum_comp (rationalLayerOrder z).symm (fun j =>
    (rationalLayers z demand hz0 hz1 hd).demand j.val *
      ((rationalLayers z demand hz0 hz1 hd).menuAllocation pick).usage j a)

theorem cost_cast (M : RationalMenu A) :
    ((solution z demand hz0 hz1 hd pick).cost demand M : ℝ) =
      ((rationalLayers z demand hz0 hz1 hd).menuAllocation pick).cost M.toReal.buying M.toReal.rental := by
  unfold RationalMenuSolution.cost LocalMenuSolution.cost
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_mul,rental_cast]
  change (M.buying a : ℝ) * (rationalOpening z pick a : ℝ) + _ = _
  rw [opening_cast z demand hz0 hz1 hd pick]
  rfl

end RationalAllocation
end BuyAtBulkTight.Tariff
