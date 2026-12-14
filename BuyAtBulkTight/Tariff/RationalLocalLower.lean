import BuyAtBulkTight.Tariff.RationalLocalCost

set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.RationalMenuSolution
open scoped BigOperators
variable {h : ℕ} {A : Type*} [Fintype A] (z demand : Fin h → ℚ)
  (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (hd : ∀ i, 0 < demand i)
  (s : RationalMenuSolution z A)

def toRealSorted : LocalMenuSolution (rationalLayers z demand hz0 hz1 hd) A where
  opening a := s.opening a
  usage j a := s.usage (rationalLayerOrder z j) a
  opening_nonneg a := by exact_mod_cast s.opening_nonneg a
  usage_nonneg j a := by exact_mod_cast s.usage_nonneg (rationalLayerOrder z j) a
  capacity j a := by exact_mod_cast s.capacity (rationalLayerOrder z j) a
  throughput j := by
    simp only [rationalLayers,sortedLayers.throughput_at]
    exact_mod_cast s.throughput (rationalLayerOrder z j)
  opening_total := by exact_mod_cast s.opening_total

theorem sorted_rental_cast (a : A) :
    (∑ j : Fin h, (rationalLayers z demand hz0 hz1 hd).demand j.val *
      (toRealSorted z demand hz0 hz1 hd s).usage j a) =
        ((∑ i, demand i * s.usage i a : ℚ) : ℝ) := by
  simp only [toRealSorted,rationalLayers,sortedLayers.demand_at,Rat.cast_sum,Rat.cast_mul]
  exact Equiv.sum_comp (rationalLayerOrder z) (fun i => (demand i : ℝ) * (s.usage i a : ℝ))

theorem cost_cast (M : RationalMenu A) :
    (toRealSorted z demand hz0 hz1 hd s).cost M.toReal.buying M.toReal.rental = (s.cost demand M : ℝ) := by
  unfold LocalMenuSolution.cost RationalMenuSolution.cost
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [sorted_rental_cast,Rat.cast_add,Rat.cast_mul,Rat.cast_mul]
  rfl

theorem payment_le_cost [Nonempty A] (M : RationalMenu A) :
    (rationalLayers z demand hz0 hz1 hd).payment M.toReal.value ≤ (s.cost demand M : ℝ) := by
  obtain ⟨_,_,bound⟩ := M.toReal.local_lp_exact (rationalLayers z demand hz0 hz1 hd)
  exact (bound (toRealSorted z demand hz0 hz1 hd s)).trans_eq (cost_cast z demand hz0 hz1 hd s M)

end BuyAtBulkTight.Tariff.RationalMenuSolution
