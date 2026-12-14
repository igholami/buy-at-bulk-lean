import BuyAtBulkTight.LowerBound.EdgeGraph
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-! Exact finite counts and summation identities for the edge instance. -/

namespace BuyAtBulkTight.LowerBound.EdgeGap

open scoped BigOperators

def resourceEquiv (m u : ℕ) :
    Resource m u ≃ Fin (pathSize m u) ⊕ ((Request m × Choice u) ⊕ (Request m × Choice u)) where
  toFun a := match a with
    | .paid x => .inl x
    | .sourceConnector i c => .inr (.inl (i, c))
    | .rootConnector i c => .inr (.inr (i, c))
  invFun a := match a with
    | .inl x => .paid x
    | .inr (.inl (i, c)) => .sourceConnector i c
    | .inr (.inr (i, c)) => .rootConnector i c
  left_inv := by intro a; cases a <;> rfl
  right_inv := by intro a; rcases a with x | (⟨i,c⟩ | ⟨i,c⟩) <;> rfl

theorem sum_resources {m u : ℕ} {A : Type*} [AddCommMonoid A] (f : Resource m u → A) :
    (∑ a, f a) = (∑ x, f (.paid x)) +
      (∑ i : Request m, ∑ c : Choice u, f (.sourceConnector i c)) +
      (∑ i : Request m, ∑ c : Choice u, f (.rootConnector i c)) := by
  rw [← (resourceEquiv m u).symm.sum_comp f]
  simp [resourceEquiv, Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc]

theorem request_count (m : ℕ) : Fintype.card (Request m) = 2 ^ m - 1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_range]
  cases m with
  | zero => simp
  | succ s => exact DyadicInterval.sum_widths s

theorem total_weight (m : ℕ) : (∑ i : Request m, halfWidth i) = m * 2 ^ (m - 1) := by
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ j : Fin m, 2 ^ j.val * 2 ^ (m - j.val - 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [halfWidth, halfScale]
    _ = ∑ _j : Fin m, 2 ^ (m - 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact level_weight ⟨j, ⟨0, by positivity⟩⟩
    _ = _ := by simp

theorem twice_total_weight (m : ℕ) :
    2 * (∑ i : Request m, halfWidth i) = m * 2 ^ m := by
  rw [total_weight]
  cases m with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel, pow_succ]; ring

theorem total_weight_rat (m : ℕ) :
    (∑ i : Request m, (halfWidth i : ℚ)) = (m : ℚ) * (2 : ℚ) ^ m / 2 := by
  have h := twice_total_weight m
  have hq : 2 * (∑ i : Request m, (halfWidth i : ℚ)) = (m : ℚ) * (2 : ℚ) ^ m := by
    exact_mod_cast h
  linarith

theorem connectorLength_pos {q m : ℕ} (hq : 0 < q) (i : Request m) :
    0 < connectorLength q i := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  dsimp [connectorLength]
  positivity

theorem demand_times_two_connectors {q m : ℕ} (hq : 0 < q) (i : Request m) :
    demand q i * (2 * connectorLength q i) = 2 * (halfWidth i : ℚ) / q := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have hW : connectorLength q i ≠ 0 := ne_of_gt (connectorLength_pos hq i)
  unfold demand
  field_simp [hq', hW]

/-- The sum of the rental upper bounds of the exhibited routes. -/
theorem rental_budget {q : ℕ} (hq : 0 < q) (m : ℕ) :
    (∑ i : Request m, demand q i * (2 * connectorLength q i)) =
      (m : ℚ) * (2 : ℚ) ^ m / q := by
  simp_rw [demand_times_two_connectors hq, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum, total_weight_rat]
  ring

end BuyAtBulkTight.LowerBound.EdgeGap
