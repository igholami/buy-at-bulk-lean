import BuyAtBulkTight.Tariff.FiniteExpectation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-! The exact finite probability law associated with a nonempty routing list. -/

noncomputable section
namespace BuyAtBulkTight.Tariff

open scoped BigOperators

def uniformLaw (n : ℕ) (hn : 0 < n) : FiniteLaw (Fin n) where
  weight := fun _ => 1 / n
  nonnegative := fun _ => by positivity
  total := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

theorem uniformLaw_expect {O : Type*} (objects : List O) (hn : 0 < objects.length) (f : O → ℝ) :
    (uniformLaw objects.length hn).expect (fun i => f (objects.get i)) =
      (objects.map f).sum / (objects.length : ℝ) := by
  unfold FiniteLaw.expect uniformLaw
  rw [← Finset.mul_sum]
  have hsum : (∑ i : Fin objects.length, f (objects.get i)) = (objects.map f).sum := by
    calc
      _ = (List.ofFn (fun i => f (objects.get i))).sum := by rw [List.sum_ofFn]
      _ = (List.map f (List.ofFn objects.get)).sum := by rw [List.map_ofFn]; rfl
      _ = _ := by rw [List.ofFn_get]
  rw [hsum]
  ring

theorem uniformLaw_positive {O : Type*} (objects : List O) (hn : 0 < objects.length) (f : O → ℝ) :
    (uniformLaw objects.length hn).positive (fun i => f (objects.get i)) =
      (objects.map (fun o => if 0 < f o then (1 : ℝ) else 0)).sum / (objects.length : ℝ) := by
  rw [← uniformLaw_expect objects hn (fun o => if 0 < f o then (1 : ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro i _
  change (if 0 < f (objects.get i) then 1 / (objects.length : ℝ) else 0) =
    (1 / (objects.length : ℝ)) * (if 0 < f (objects.get i) then 1 else 0)
  split_ifs <;> simp

end BuyAtBulkTight.Tariff
