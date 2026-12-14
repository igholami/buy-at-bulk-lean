import BuyAtBulkTight.Solver.SequentialDeletionRental

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Constructive deletion of a buying resource in the finite resource-path
system. Every commodity's surviving paths are separately renormalized. -/

noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]

namespace ResourceSystem
variable (S : ResourceSystem R h P)

def deleteBuying (f : S.FractionalRouting) (v : R) (less : f.opening v < 1) :
    S.FractionalRouting where
  flow i := S.avoidingFlow i (f.flow i) v ((f.capacity i v).trans_lt less)
  opening w := if w=v then 0 else min 1 (f.opening w/(1-f.opening v))
  opening_nonneg w := by
    split_ifs
    · rfl
    · exact le_min zero_le_one (div_nonneg (f.opening_nonneg w) (sub_pos.mpr less).le)
  opening_le_one w := by
    split_ifs
    · exact zero_le_one
    · exact min_le_left _ _
  capacity i w := by
    by_cases same : w=v
    · subst w
      simp only [ite_true,S.avoidingFlow_load_zero,le_refl]
    · rw [if_neg same]
      apply le_min (S.load_le_one _ _ _)
      apply (le_div_iff₀ (sub_pos.mpr less)).mpr
      rw [mul_comm]
      calc
        _ ≤ (1-S.load i (f.flow i) v)*S.load i
            (S.avoidingFlow i (f.flow i) v ((f.capacity i v).trans_lt less)) w :=
          mul_le_mul_of_nonneg_right (by linarith only [f.capacity i v])
            (S.load_nonneg _ _ _)
        _ ≤ S.load i (f.flow i) w :=
          S.avoidingFlow_scaled_load i (f.flow i) v ((f.capacity i v).trans_lt less) w
        _ ≤ f.opening w := f.capacity i w

theorem deleteBuying_opening_zero (f : S.FractionalRouting) (v : R)
    (less : f.opening v < 1) : (S.deleteBuying f v less).opening v = 0 := by
  simp only [deleteBuying,ite_true]

theorem deleteBuying_scaled_opening (f : S.FractionalRouting) (v : R)
    (less : f.opening v < 1) (w : R) :
    (1-f.opening v)*(S.deleteBuying f v less).opening w+
      (if w=v then f.opening v else 0) ≤ f.opening w := by
  by_cases same : w=v
  · subst w
    simp only [S.deleteBuying_opening_zero,ite_true,mul_zero,zero_add,le_refl]
  · simp only [deleteBuying,if_neg same,add_zero]
    calc
      _ ≤ (1-f.opening v)*(f.opening w/(1-f.opening v)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_pos.mpr less).le
      _ = f.opening w := by field_simp [(sub_pos.mpr less).ne']

theorem deleteBuying_buying (f : S.FractionalRouting) (v : R)
    (less : f.opening v < 1) :
    (1-f.opening v)*(S.deleteBuying f v less).buyingCost+
      S.buying v*f.opening v ≤ f.buyingCost := by
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun w _ =>
    mul_le_mul_of_nonneg_left (S.deleteBuying_scaled_opening f v less w) (S.buying_nonneg w))
  simp only [mul_add,Finset.sum_add_distrib] at bound
  have saving : (∑ w, S.buying w*(if w=v then f.opening v else 0)) =
      S.buying v*f.opening v := by simp [mul_ite]
  rw [saving] at bound
  have scaled : (∑ w, S.buying w*((1-f.opening v)*(S.deleteBuying f v less).opening w)) =
      (1-f.opening v)*(S.deleteBuying f v less).buyingCost := by
    unfold FractionalRouting.buyingCost
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [scaled] at bound
  exact bound

theorem deleteBuying_rental (f : S.FractionalRouting) (v : R)
    (less : f.opening v < 1) :
    (1-f.opening v)*(S.deleteBuying f v less).rentalCost ≤ f.rentalCost := by
  change (1-f.opening v)*(∑ i, S.rentalOfFlow i ((S.deleteBuying f v less).flow i)) ≤
    ∑ i, S.rentalOfFlow i (f.flow i)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have saving := S.avoidingFlow_rental_saving i (f.flow i) v ((f.capacity i v).trans_lt less)
  have charge := mul_nonneg (S.rental_nonneg i v) (S.load_nonneg i (f.flow i) v)
  have compare := mul_le_mul_of_nonneg_right (show 1-f.opening v ≤ 1-S.load i (f.flow i) v by
      linarith only [f.capacity i v])
    (S.rentalOfFlow_nonnegative i ((S.deleteBuying f v less).flow i))
  change (1-f.opening v)*S.rentalOfFlow i
    (S.avoidingFlow i (f.flow i) v ((f.capacity i v).trans_lt less)) ≤ _
  change (1-f.opening v)*S.rentalOfFlow i
    (S.avoidingFlow i (f.flow i) v ((f.capacity i v).trans_lt less)) ≤
      (1-S.load i (f.flow i) v)*S.rentalOfFlow i
        (S.avoidingFlow i (f.flow i) v ((f.capacity i v).trans_lt less)) at compare
  linarith only [saving,charge,compare]

theorem deleteBuying_cost (f : S.FractionalRouting) (v : R)
    (less : f.opening v < 1) :
    (1-f.opening v)*(S.deleteBuying f v less).cost+
      S.buying v*f.opening v ≤ f.cost := by
  have buying := S.deleteBuying_buying f v less
  have rental := S.deleteBuying_rental f v less
  unfold FractionalRouting.cost
  nlinarith only [buying,rental]

theorem buying_charge_le_cost (f : S.FractionalRouting) (v : R) :
    S.buying v*f.opening v ≤ f.cost := by
  have first : S.buying v*f.opening v ≤ f.buyingCost :=
    Finset.single_le_sum (s := Finset.univ)
      (fun w _ => mul_nonneg (S.buying_nonneg w) (f.opening_nonneg w)) (Finset.mem_univ v)
  exact first.trans (le_add_of_nonneg_right f.rental_nonneg)

theorem buying_opening_lt_one_of_expensive (f : S.FractionalRouting) (v : R)
    (expensive : f.cost < S.buying v) : f.opening v < 1 := by
  apply lt_of_le_of_ne (f.opening_le_one v)
  intro equal
  have charge := S.buying_charge_le_cost f v
  rw [equal,mul_one] at charge
  exact (not_lt_of_ge charge) expensive

theorem optimal_buying_opening_zero (f : S.FractionalRouting)
    (optimal : ∀ g : S.FractionalRouting, f.cost ≤ g.cost)
    (v : R) (expensive : f.cost < S.buying v) : f.opening v = 0 := by
  have less := S.buying_opening_lt_one_of_expensive f v expensive
  by_contra different
  have positive : 0 < f.opening v :=
    lt_of_le_of_ne (f.opening_nonneg v) (Ne.symm different)
  have saving := S.deleteBuying_cost f v less
  have comparison := mul_le_mul_of_nonneg_left (optimal (S.deleteBuying f v less))
    (sub_pos.mpr less).le
  have strict := mul_pos positive (sub_pos.mpr expensive)
  nlinarith only [saving,comparison,strict]

theorem optimal_buying_path_bound (f : S.FractionalRouting)
    (optimal : ∀ g : S.FractionalRouting, f.cost ≤ g.cost)
    (threshold : ℝ) (bound : f.cost ≤ threshold) (i : Fin h) (p : P i)
    (positive : 0 < (f.flow i).mass p) (v : R) (member : v ∈ S.uses i p) :
    S.buying v ≤ threshold := by
  by_contra larger
  have zero := S.optimal_buying_opening_zero f optimal v (bound.trans_lt (lt_of_not_ge larger))
  have mass_bound := (S.mass_le_load i (f.flow i) p v member).trans (f.capacity i v)
  rw [zero] at mass_bound
  exact (not_lt_of_ge mass_bound) positive

#print axioms deleteBuying_cost
#print axioms optimal_buying_opening_zero

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential
