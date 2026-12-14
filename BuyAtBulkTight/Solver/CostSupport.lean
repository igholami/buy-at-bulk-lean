import BuyAtBulkTight.Solver.SequentialScaling
import BuyAtBulkTight.Solver.SequentialRestriction

/-!
# Cost support and the original resource parameter

Subdivision vertices and private terminal leaves need not be charged as paid
resources.  The support below is a proved property of the coefficients, not an
extra feasibility restriction.  Both coefficient rounding and deletion preserve
it.  All additive rounding losses and grid errors can consequently be charged
to the original resource bound.
-/

set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators

variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type}

namespace ResourceSystem

/-- A finite cover of every coefficient that can contribute to the objective. -/
structure CostSupport (S : ResourceSystem R h P) (r : ℕ) where
  carrier : Finset R
  card_le : carrier.card ≤ r
  buying_off : ∀ v, v ∉ carrier → S.buying v = 0
  rental_off : ∀ i v, v ∉ carrier → S.rental i v = 0

variable {S : ResourceSystem R h P} {r : ℕ}

theorem CostSupport.sum_eq (support : S.CostSupport r) (f : R → ℝ)
    (off : ∀ v, v ∉ support.carrier → f v = 0) :
    (∑ v, f v) = ∑ v ∈ support.carrier, f v := by
  exact (Finset.sum_subset (Finset.subset_univ _) (by
    intro v _ outside
    exact off v outside)).symm

def CostSupport.rounded (support : S.CostSupport r) (Q : ℕ) (L : ℝ) :
    (S.rounded Q L).CostSupport r where
  carrier := support.carrier
  card_le := support.card_le
  buying_off := by
    intro v outside
    simp [ResourceSystem.rounded, roundedCoefficient, support.buying_off v outside]
  rental_off := by
    intro i v outside
    simp [ResourceSystem.rounded, roundedCoefficient, support.rental_off i v outside]

def CostSupport.restricted (support : S.CostSupport r) (B : ℝ) :
    (S.restrictedSystem B).CostSupport r where
  carrier := support.carrier
  card_le := support.card_le
  buying_off := by
    intro v outside
    simp [restrictedSystem, support.buying_off v outside]
  rental_off := by
    intro i v outside
    simp [restrictedSystem, support.rental_off i v outside]

variable [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]

theorem CostSupport.buyingMass_le (support : S.CostSupport r) (Q : ℝ)
    (hQ : 0 ≤ Q) (bound : ∀ v, S.buying v ≤ (h : ℝ) * Q) :
    S.buyingMass ≤ (r : ℝ) * (h : ℝ) * Q := by
  calc
    _ = ∑ v ∈ support.carrier, S.buying v :=
      support.sum_eq S.buying support.buying_off
    _ ≤ ∑ _v ∈ support.carrier, (h : ℝ) * Q :=
      Finset.sum_le_sum fun v _ => bound v
    _ = (support.carrier.card : ℝ) * ((h : ℝ) * Q) := by simp
    _ ≤ (r : ℝ) * ((h : ℝ) * Q) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast support.card_le) (by positivity)
    _ = _ := by ring

theorem CostSupport.grid_error (support : S.CostSupport r) (K : ℕ)
    (hr : 0 < r) (hh : 0 < h) (hK : 4 ≤ K) (Q : ℝ) (hQ : 0 ≤ Q)
    (bound : ∀ v, S.buying v ≤ (h : ℝ) * Q) :
    S.gridError (parameters r h K hr hh hK) ≤ 2 * ((1 : ℝ) / K) ^ 2 * Q := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hkR : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have mass := support.buyingMass_le Q hQ bound
  change ((h : ℝ) + 1) * spacing (denominator r h K) * S.buyingMass ≤ _
  have factor : 0 ≤ ((h : ℝ) + 1) * spacing (denominator r h K) := by
    exact mul_nonneg (by positivity) (spacing_pos (denominator_pos hr hh (by omega))).le
  calc
    _ ≤ ((h : ℝ) + 1) * spacing (denominator r h K) *
        ((r : ℝ) * (h : ℝ) * Q) := mul_le_mul_of_nonneg_left mass factor
    _ = (((h : ℝ) + 1) / (h : ℝ)) * ((1 : ℝ) / K) ^ 2 * Q := by
      simp only [spacing, denominator, Nat.cast_mul, Nat.cast_pow]
      field_simp [hrR.ne', hhR.ne', hkR.ne']
    _ ≤ _ := by
      have ratio : ((h : ℝ) + 1) / (h : ℝ) ≤ 2 :=
        (div_le_iff₀ hhR).mpr (by linarith)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ratio (sq_nonneg _)) hQ

theorem CostSupport.toRounded_cost_upper (support : S.CostSupport r)
    (Q : ℕ) {L : ℝ} (hL : 0 < L) (f : S.FractionalRouting) :
    (S.toRounded Q L f).cost ≤ (Q : ℝ) / L * f.cost + (r : ℝ) + (h : ℝ) * r := by
  have buyingSum : (∑ v, S.buying v * f.opening v) =
      ∑ v ∈ support.carrier, S.buying v * f.opening v :=
    support.sum_eq _ (by intro v hv; rw [support.buying_off v hv, zero_mul])
  have roundedBuyingSum :
      (∑ v, roundedCoefficient Q L (S.buying v) * f.opening v) =
      ∑ v ∈ support.carrier, roundedCoefficient Q L (S.buying v) * f.opening v :=
    support.sum_eq _ (by
      intro v hv
      simp [support.buying_off v hv, roundedCoefficient])
  have rentalSum (i : Fin h) : (∑ v, S.rental i v * S.load i (f.flow i) v) =
      ∑ v ∈ support.carrier, S.rental i v * S.load i (f.flow i) v :=
    support.sum_eq _ (by intro v hv; rw [support.rental_off i v hv, zero_mul])
  have roundedRentalSum (i : Fin h) :
      (∑ v, roundedCoefficient Q L (S.rental i v) * S.load i (f.flow i) v) =
      ∑ v ∈ support.carrier, roundedCoefficient Q L (S.rental i v) * S.load i (f.flow i) v :=
    support.sum_eq _ (by
      intro v hv
      simp [support.rental_off i v hv, roundedCoefficient])
  have hb : (S.toRounded Q L f).buyingCost ≤
      (Q : ℝ) / L * f.buyingCost + (support.carrier.card : ℝ) := by
    change (∑ v, roundedCoefficient Q L (S.buying v) * f.opening v) ≤ _
    rw [roundedBuyingSum]
    calc
      _ ≤ ∑ v ∈ support.carrier, ((Q : ℝ) / L * S.buying v * f.opening v + 1) :=
        Finset.sum_le_sum fun v _ => roundedCoefficient_mul_upper Q hL
          (S.buying_nonneg v) (f.opening_nonneg v) (f.opening_le_one v)
      _ = _ := by
        simp only [FractionalRouting.buyingCost, buyingSum, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum, mul_assoc]
  have hc : (S.toRounded Q L f).rentalCost ≤
      (Q : ℝ) / L * f.rentalCost + (h : ℝ) * support.carrier.card := by
    change (∑ i : Fin h, ∑ v, roundedCoefficient Q L (S.rental i v) *
      S.load i (f.flow i) v) ≤ _
    simp_rw [roundedRentalSum]
    calc
      _ ≤ ∑ i : Fin h, ∑ v ∈ support.carrier,
          ((Q : ℝ) / L * S.rental i v * S.load i (f.flow i) v + 1) := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum fun v _ => roundedCoefficient_mul_upper Q hL
          (S.rental_nonneg i v) (S.load_nonneg i (f.flow i) v)
          (S.load_le_one i (f.flow i) v)
      _ = _ := by
        simp [FractionalRouting.rentalCost, rentalSum, Finset.sum_add_distrib,
          Finset.mul_sum, mul_assoc]
  have card : (support.carrier.card : ℝ) ≤ r := by exact_mod_cast support.card_le
  have hcard := mul_le_mul_of_nonneg_left card (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
  unfold FractionalRouting.cost
  nlinarith

theorem CostSupport.toRounded_cost_relative (support : S.CostSupport r)
    (K : ℕ) (hK : 0 < K) (hh : 0 < h) {L : ℝ} (hL : 0 < L)
    (f : S.FractionalRouting) (lower : L ≤ f.cost) :
    (S.toRounded (costScale r h K) L f).cost ≤
      (1 + (1 : ℝ) / K) * ((costScale r h K : ℝ) / L * f.cost) := by
  let Q := costScale r h K
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hql : 0 ≤ (Q : ℝ) / L := div_nonneg (Nat.cast_nonneg Q) hL.le
  have hqf : (Q : ℝ) ≤ (Q : ℝ) / L * f.cost := by
    calc
      _ = (Q : ℝ) / L * L := by field_simp [hL.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left lower hql
  have error : (r : ℝ) + (h : ℝ) * r ≤
      ((1 : ℝ) / K) * ((Q : ℝ) / L * f.cost) := by
    calc
      _ ≤ 2 * (r : ℝ) * h := by nlinarith
      _ = ((1 : ℝ) / K) * (Q : ℝ) := by
        dsimp only [Q, costScale]
        push_cast
        field_simp [hk.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hqf (by positivity)
  have upper := support.toRounded_cost_upper Q hL f
  change (S.toRounded Q L f).cost ≤ _
  nlinarith

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.CostSupport.grid_error
#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.CostSupport.toRounded_cost_relative
