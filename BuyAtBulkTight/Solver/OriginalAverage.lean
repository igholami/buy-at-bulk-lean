import BuyAtBulk.Model.NodeReduction.Transport
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

/-! A finite list of actual original-model routings gives a rational feasible
path LP. Openings are maximum commodity frequencies, not averages of unions. -/
noncomputable section
namespace BuyAtBulkTight.Solver.OriginalAverage
open BuyAtBulk
open scoped BigOperators

variable (I : Instance) {T : ℕ} (samples : Fin T → I.IntegralRouting)

def count (i : Fin I.requestCount) (a : Fin I.resourceCount) : ℕ :=
  ∑ t, if a ∈ I.uses ((samples t).path i) then 1 else 0

def maxCount (a : Fin I.resourceCount) : ℕ :=
  Finset.univ.sup (fun i => count I samples i a)

def average : I.FractionalSolution where
  opening a := (maxCount I samples a : ℚ) / T
  flow i := NodeReduction.pushflow (fun t => (samples t).path i) (fun _ => (1:ℚ)/T)

theorem count_le_rounds (i : Fin I.requestCount) (a : Fin I.resourceCount) :
    count I samples i a ≤ T := by
  calc
    _ ≤ ∑ _t : Fin T, 1 := Finset.sum_le_sum fun t _ => by split_ifs <;> omega
    _ = T := by simp

theorem count_le_max (i : Fin I.requestCount) (a : Fin I.resourceCount) :
    count I samples i a ≤ maxCount I samples a :=
  Finset.le_sup (f := fun j => count I samples j a) (Finset.mem_univ i)

theorem maxCount_le_rounds (a : Fin I.resourceCount) :
    maxCount I samples a ≤ T :=
  Finset.sup_le fun i _ => count_le_rounds I samples i a

theorem weighted (i : Fin I.requestCount) (weight : Fin I.pathCount → ℚ) :
    (∑ p, weight p * (average I samples).flow i p) =
      (∑ t, weight ((samples t).path i)) / T := by
  rw [show (∑ p, weight p * (average I samples).flow i p) =
      ∑ t, weight ((samples t).path i) * ((1:ℚ)/T) from
    NodeReduction.weighted_pushflow _ _ weight]
  simp only [mul_one_div, Finset.sum_div]

theorem resourceFlow (i : Fin I.requestCount) (a : Fin I.resourceCount) :
    I.resourceFlow (average I samples) i a = (count I samples i a : ℚ)/T := by
  have hw := weighted I samples i (fun p => if a ∈ I.uses p then 1 else 0)
  simpa only [Instance.resourceFlow, ite_mul, one_mul, zero_mul,
    count, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hw

theorem feasible (hT : 0 < T) : I.Feasible (average I samples) := by
  have hpos : (0:ℚ)<T := by exact_mod_cast hT
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hpos.le
    · change (maxCount I samples a : ℚ)/T ≤ 1
      apply (div_le_one hpos).mpr
      exact_mod_cast maxCount_le_rounds I samples a
  · intro i p
    change 0 ≤ ∑ t, if (samples t).path i = p then (1:ℚ)/T else 0
    apply Finset.sum_nonneg
    intro t _
    split_ifs
    · exact div_nonneg (by norm_num) hpos.le
    · exact le_rfl
  · intro i p hp
    change (∑ t, if (samples t).path i = p then (1:ℚ)/T else 0) = 0
    apply Finset.sum_eq_zero
    intro t _
    split_ifs with heq
    · have ha := (samples t).allowed_path i
      rw [heq,hp] at ha
      cases ha
    · rfl
  · intro i
    have hw := weighted I samples i (fun _ => 1)
    simp only [one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hw
    rw [hw]
    exact div_self hpos.ne'
  · intro i a
    rw [resourceFlow]
    apply div_le_div_of_nonneg_right _ hpos.le
    exact_mod_cast count_le_max I samples i a

theorem length_identity (i : Fin I.requestCount) :
    I.fractionalLength (average I samples) i =
      (∑ t, I.pathLength ((samples t).path i))/T := weighted I samples i I.pathLength

theorem rental_identity : I.rentalCost (average I samples) =
    (∑ t, I.integralRentalCost (samples t))/T := by
  simp only [Instance.rentalCost,length_identity,Instance.integralRentalCost,
    Finset.sum_div,Finset.mul_sum,← mul_div_assoc]
  rw [Finset.sum_comm]

theorem buying_identity : I.buyingCost (average I samples) =
    (∑ a, I.buying a * (maxCount I samples a : ℚ))/T := by
  simp only [Instance.buyingCost,average,mul_div_assoc,Finset.sum_div]

#print axioms feasible
#print axioms rental_identity

end BuyAtBulkTight.Solver.OriginalAverage
