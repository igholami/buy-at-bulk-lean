import BuyAtBulkTight.Solver.SequentialModel

set_option autoImplicit false

/-! Actual finite pushforward of a unit path distribution, including all
weights that collide under the path map. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.UnitFlow
open scoped BigOperators
variable {A B : Type} [Fintype A] [Fintype B]

def push (map : A → B) (f : UnitFlow A) : UnitFlow B := by
  classical
  exact {
    mass := fun b => ∑ a, if map a = b then f.mass a else 0
    nonneg := fun b => Finset.sum_nonneg fun a _ => by
      split_ifs
      · exact f.nonneg a
      · rfl
    unit := by
      rw [Finset.sum_comm]
      simpa using f.unit }

theorem push_weighted (map : A → B) (f : UnitFlow A) (weight : B → ℝ) :
    (∑ b, weight b * (f.push map).mass b) = ∑ a, weight (map a) * f.mass a := by
  classical
  simp only [push, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

theorem push_indicator (map : A → B) (f : UnitFlow A) (test : B → Prop)
    [DecidablePred test] :
    (∑ b, if test b then (f.push map).mass b else 0) =
      ∑ a, if test (map a) then f.mass a else 0 := by
  have h := push_weighted map f (fun b => if test b then 1 else 0)
  simpa only [ite_mul, one_mul, zero_mul] using h

end BuyAtBulkTight.Solver.Sequential.UnitFlow
