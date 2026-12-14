import BuyAtBulkTight.Solver.SequentialModel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Actual deletion and renormalization of one commodity's resource-using
paths. The original path type and every retained path are preserved. -/

noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]

namespace ResourceSystem
variable (S : ResourceSystem R h P)

theorem mass_le_load (i : Fin h) (f : UnitFlow (P i)) (p : P i)
    (v : R) (member : v ∈ S.uses i p) : f.mass p ≤ S.load i f v := by
  have bound := Finset.single_le_sum (s := Finset.univ)
    (f := fun q => if v ∈ S.uses i q then f.mass q else 0)
    (fun q _ => by split_ifs; exact f.nonneg q; rfl) (Finset.mem_univ p)
  simpa only [load,if_pos member] using bound

theorem avoiding_mass (i : Fin h) (f : UnitFlow (P i)) (v : R) :
    (∑ p, if v ∈ S.uses i p then 0 else f.mass p) = 1-S.load i f v := by
  classical
  calc
    _ = ∑ p, (f.mass p-(if v ∈ S.uses i p then f.mass p else 0)) := by
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> ring
    _ = _ := by rw [Finset.sum_sub_distrib,f.unit]; rfl

def avoidingFlow (i : Fin h) (f : UnitFlow (P i)) (v : R)
    (less : S.load i f v < 1) : UnitFlow (P i) where
  mass p := if v ∈ S.uses i p then 0 else f.mass p/(1-S.load i f v)
  nonneg p := by
    split_ifs
    · rfl
    · exact div_nonneg (f.nonneg p) (sub_pos.mpr less).le
  unit := by
    calc
      _ = (∑ p, if v ∈ S.uses i p then 0 else f.mass p)/(1-S.load i f v) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro p _
        split_ifs <;> simp
      _ = 1 := by rw [S.avoiding_mass,div_self (sub_pos.mpr less).ne']

theorem avoidingFlow_scaled_mass (i : Fin h) (f : UnitFlow (P i)) (v : R)
    (less : S.load i f v < 1) (p : P i) :
    (1-S.load i f v)*(S.avoidingFlow i f v less).mass p =
      if v ∈ S.uses i p then 0 else f.mass p := by
  by_cases member : v ∈ S.uses i p
  · simp only [avoidingFlow,if_pos member,mul_zero]
  · simp only [avoidingFlow,if_neg member]
    field_simp [(sub_pos.mpr less).ne']

theorem avoidingFlow_mass_le (i : Fin h) (f : UnitFlow (P i)) (v : R)
    (less : S.load i f v < 1) (p : P i) :
    (1-S.load i f v)*(S.avoidingFlow i f v less).mass p ≤ f.mass p := by
  rw [S.avoidingFlow_scaled_mass]
  split_ifs
  · exact f.nonneg p
  · rfl

theorem avoidingFlow_scaled_load (i : Fin h) (f : UnitFlow (P i)) (v : R)
    (less : S.load i f v < 1) (w : R) :
    (1-S.load i f v)*S.load i (S.avoidingFlow i f v less) w ≤ S.load i f w := by
  unfold load
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  by_cases member : w ∈ S.uses i p
  · simpa only [load,if_pos member] using S.avoidingFlow_mass_le i f v less p
  · simp only [if_neg member,mul_zero,le_refl]

theorem avoidingFlow_load_zero (i : Fin h) (f : UnitFlow (P i)) (v : R)
    (less : S.load i f v < 1) : S.load i (S.avoidingFlow i f v less) v = 0 := by
  unfold load
  apply Finset.sum_eq_zero
  intro p _
  by_cases member : v ∈ S.uses i p
  · simp only [if_pos member,avoidingFlow,if_pos member]
  · simp only [if_neg member]

theorem avoidingFlow_scaled_load_saving (i : Fin h) (f : UnitFlow (P i)) (v : R)
    (less : S.load i f v < 1) (w : R) :
    (1-S.load i f v)*S.load i (S.avoidingFlow i f v less) w +
      (if w=v then S.load i f v else 0) ≤ S.load i f w := by
  by_cases same : w=v
  · subst w
    rw [S.avoidingFlow_load_zero]
    simp
  · simp only [if_neg same,add_zero]
    exact S.avoidingFlow_scaled_load i f v less w

def rentalOfFlow (i : Fin h) (f : UnitFlow (P i)) : ℝ :=
  ∑ v, S.rental i v*S.load i f v

theorem rentalOfFlow_nonnegative (i : Fin h) (f : UnitFlow (P i)) :
    0 ≤ S.rentalOfFlow i f :=
  Finset.sum_nonneg (fun v _ => mul_nonneg (S.rental_nonneg i v) (S.load_nonneg i f v))

theorem avoidingFlow_rental_saving (i : Fin h) (f : UnitFlow (P i)) (v : R)
    (less : S.load i f v < 1) :
    (1-S.load i f v)*S.rentalOfFlow i (S.avoidingFlow i f v less)+
      S.rental i v*S.load i f v ≤ S.rentalOfFlow i f := by
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun w _ =>
    mul_le_mul_of_nonneg_left (S.avoidingFlow_scaled_load_saving i f v less w)
      (S.rental_nonneg i w))
  have sum_saving : (∑ w, S.rental i w*(if w=v then S.load i f v else 0)) =
      S.rental i v*S.load i f v := by simp [mul_ite]
  simp only [mul_add,Finset.sum_add_distrib] at bound
  rw [sum_saving] at bound
  have sum_scaled : (∑ w, S.rental i w*((1-S.load i f v)*
      S.load i (S.avoidingFlow i f v less) w)) =
      (1-S.load i f v)*S.rentalOfFlow i (S.avoidingFlow i f v less) := by
    unfold rentalOfFlow
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [sum_scaled] at bound
  exact bound

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential
