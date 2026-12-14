import BuyAtBulkTight.Tariff.RationalLocalLower

/-! The local optimum is attained with rational openings and usages. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff
open scoped BigOperators

theorem rational_local_exact {h : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (z demand : Fin h → ℚ) (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1)
    (hd : ∀ i, 0 < demand i) (M : RationalMenu A) :
    ∃ s : RationalMenuSolution z A,
      (s.cost demand M : ℝ) = (rationalLayers z demand hz0 hz1 hd).payment M.toReal.value ∧
      ∀ other : RationalMenuSolution z A,
        (rationalLayers z demand hz0 hz1 hd).payment M.toReal.value ≤ (other.cost demand M : ℝ) := by
  let L := rationalLayers z demand hz0 hz1 hd
  have attains : ∀ j : Fin h, ∃ a : A, M.toReal.value (L.load j.val) = M.toReal.line a (L.load j.val) :=
    fun j => M.toReal.value_attained (ne_of_gt (L.load_pos j.isLt))
  let pick := fun j => Classical.choose (attains j)
  refine ⟨RationalAllocation.solution z demand hz0 hz1 hd pick,?_,?_⟩
  · rw [RationalAllocation.cost_cast]
    exact L.menuAllocation_cost pick M.toReal.buying M.toReal.rental (fun j => Classical.choose_spec (attains j))
  · intro other
    exact other.payment_le_cost z demand hz0 hz1 hd M

namespace RationalMenu
theorem toIndexed_payment {h : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (M : RationalMenu A) (L : ThroughputLayers h) : L.payment M.toIndexed.value = L.payment M.toReal.value := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [M.toIndexed_value (L.load_pos (Finset.mem_range.mp hj)).le]
end RationalMenu

#print axioms rational_local_exact
end BuyAtBulkTight.Tariff
