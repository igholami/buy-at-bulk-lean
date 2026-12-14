import BuyAtBulkTight.Solver.SequentialDeletionFlow

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! A rental coefficient above the total optimum cannot carry positive
flow. The proof constructs the improved fractional routing explicitly. -/

noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]

namespace ResourceSystem
variable (S : ResourceSystem R h P)

def deleteRental (f : S.FractionalRouting) (i : Fin h) (v : R)
    (less : S.load i (f.flow i) v < 1) : S.FractionalRouting where
  flow := Function.update f.flow i (S.avoidingFlow i (f.flow i) v less)
  opening w := min 1 (f.opening w/(1-S.load i (f.flow i) v))
  opening_nonneg w := le_min zero_le_one
    (div_nonneg (f.opening_nonneg w) (sub_pos.mpr less).le)
  opening_le_one w := min_le_left _ _
  capacity j w := by
    apply le_min
    · exact S.load_le_one _ _ _
    · apply (le_div_iff₀ (sub_pos.mpr less)).mpr
      rw [mul_comm]
      by_cases same : j=i
      · subst j
        rw [Function.update_self]
        exact (S.avoidingFlow_scaled_load i (f.flow i) v less w).trans (f.capacity i w)
      · rw [Function.update_of_ne same]
        have nonnegative := mul_nonneg (S.load_nonneg i (f.flow i) v)
          (S.load_nonneg j (f.flow j) w)
        have capacity := f.capacity j w
        nlinarith only [nonnegative,capacity]

theorem deleteRental_load_zero (f : S.FractionalRouting) (i : Fin h) (v : R)
    (less : S.load i (f.flow i) v < 1) :
    S.load i ((S.deleteRental f i v less).flow i) v = 0 := by
  simp only [deleteRental,Function.update_self,S.avoidingFlow_load_zero]

theorem deleteRental_buying (f : S.FractionalRouting) (i : Fin h) (v : R)
    (less : S.load i (f.flow i) v < 1) :
    (1-S.load i (f.flow i) v)*(S.deleteRental f i v less).buyingCost ≤ f.buyingCost := by
  unfold FractionalRouting.buyingCost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  have opening_bound : (1-S.load i (f.flow i) v)*
      min 1 (f.opening w/(1-S.load i (f.flow i) v)) ≤ f.opening w := by
    calc
      _ ≤ (1-S.load i (f.flow i) v)*(f.opening w/(1-S.load i (f.flow i) v)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_pos.mpr less).le
      _ = f.opening w := by field_simp [(sub_pos.mpr less).ne']
  have bound := mul_le_mul_of_nonneg_left opening_bound (S.buying_nonneg w)
  change (1-S.load i (f.flow i) v)*(S.buying w*
    min 1 (f.opening w/(1-S.load i (f.flow i) v))) ≤ _
  nlinarith only [bound]

theorem deleteRental_rental (f : S.FractionalRouting) (i : Fin h) (v : R)
    (less : S.load i (f.flow i) v < 1) :
    (1-S.load i (f.flow i) v)*(S.deleteRental f i v less).rentalCost+
      S.rental i v*S.load i (f.flow i) v ≤ f.rentalCost := by
  have row (j : Fin h) :
      (1-S.load i (f.flow i) v)*S.rentalOfFlow j ((S.deleteRental f i v less).flow j)+
        (if j=i then S.rental i v*S.load i (f.flow i) v else 0) ≤
      S.rentalOfFlow j (f.flow j) := by
    by_cases same : j=i
    · subst j
      simpa only [deleteRental,Function.update_self,ite_true] using
        S.avoidingFlow_rental_saving i (f.flow i) v less
    · simp only [deleteRental,Function.update_of_ne same,if_neg same,add_zero]
      have nonnegative := mul_nonneg (S.load_nonneg i (f.flow i) v)
        (S.rentalOfFlow_nonnegative j (f.flow j))
      nlinarith only [nonnegative]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun j _ => row j)
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,rentalOfFlow,FractionalRouting.rentalCost] using bound

/-- The exact cost saving used in the manuscript's rental deletion. -/
theorem deleteRental_cost (f : S.FractionalRouting) (i : Fin h) (v : R)
    (less : S.load i (f.flow i) v < 1) :
    (1-S.load i (f.flow i) v)*(S.deleteRental f i v less).cost+
      S.rental i v*S.load i (f.flow i) v ≤ f.cost := by
  have buying := S.deleteRental_buying f i v less
  have rental := S.deleteRental_rental f i v less
  unfold FractionalRouting.cost
  nlinarith only [buying,rental]

theorem rental_charge_le_cost (f : S.FractionalRouting) (i : Fin h) (v : R) :
    S.rental i v*S.load i (f.flow i) v ≤ f.cost := by
  have first : S.rental i v*S.load i (f.flow i) v ≤ S.rentalOfFlow i (f.flow i) :=
    Finset.single_le_sum (s := Finset.univ)
      (fun w _ => mul_nonneg (S.rental_nonneg i w) (S.load_nonneg i (f.flow i) w))
      (Finset.mem_univ v)
  have second : S.rentalOfFlow i (f.flow i) ≤ f.rentalCost :=
    Finset.single_le_sum (s := Finset.univ)
      (fun j _ => S.rentalOfFlow_nonnegative j (f.flow j)) (Finset.mem_univ i)
  exact first.trans (second.trans (le_add_of_nonneg_left f.buying_nonneg))

theorem rental_load_lt_one_of_expensive (f : S.FractionalRouting) (i : Fin h) (v : R)
    (expensive : f.cost < S.rental i v) : S.load i (f.flow i) v < 1 := by
  apply lt_of_le_of_ne (S.load_le_one i (f.flow i) v)
  intro equal
  have charge := S.rental_charge_le_cost f i v
  rw [equal,mul_one] at charge
  exact (not_lt_of_ge charge) expensive

/-- Optimal support avoids every rental coefficient above the total optimum.
The support restriction is a conclusion, not an input hypothesis. -/
theorem optimal_rental_load_zero (f : S.FractionalRouting)
    (optimal : ∀ g : S.FractionalRouting, f.cost ≤ g.cost)
    (i : Fin h) (v : R) (expensive : f.cost < S.rental i v) :
    S.load i (f.flow i) v = 0 := by
  have less := S.rental_load_lt_one_of_expensive f i v expensive
  by_contra different
  have positive : 0 < S.load i (f.flow i) v :=
    lt_of_le_of_ne (S.load_nonneg i (f.flow i) v) (Ne.symm different)
  have saving := S.deleteRental_cost f i v less
  have comparison := mul_le_mul_of_nonneg_left (optimal (S.deleteRental f i v less))
    (sub_pos.mpr less).le
  have strict := mul_pos positive (sub_pos.mpr expensive)
  nlinarith only [saving,comparison,strict]

theorem optimal_rental_path_bound (f : S.FractionalRouting)
    (optimal : ∀ g : S.FractionalRouting, f.cost ≤ g.cost)
    (threshold : ℝ) (bound : f.cost ≤ threshold) (i : Fin h) (p : P i)
    (positive : 0 < (f.flow i).mass p) (v : R) (member : v ∈ S.uses i p) :
    S.rental i v ≤ threshold := by
  by_contra larger
  have zero := S.optimal_rental_load_zero f optimal i v (bound.trans_lt (lt_of_not_ge larger))
  have mass_bound := S.mass_le_load i (f.flow i) p v member
  rw [zero] at mass_bound
  exact (not_lt_of_ge mass_bound) positive

#print axioms deleteRental_cost
#print axioms optimal_rental_load_zero

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential
