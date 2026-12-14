import BuyAtBulkTight.Solver.SequentialCompact

set_option autoImplicit false

/-! Sparse one-request instance sizes and explicit integer-data bounds. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {V : Type} [Fintype V] (G : SimpleGraph V)
local instance networkBoundsDecEq : DecidableEq V := Classical.decEq _
local instance networkBoundsDecRel : DecidableRel G.Adj := Classical.decRel _

theorem splitCapacity_nonnegative (M : ℕ) (x : V → ℝ) (e : SplitArc G) :
    0 ≤ splitCapacity G M x e := by
  cases e with
  | inl z => cases z with
    | mk v b => cases b <;> simp [splitCapacity]
  | inr d => simp [splitCapacity]

theorem splitCapacity_le {M : ℕ} (hM : 0 < M) (x : V → ℝ)
    (grid : ∀ v, OnGrid M (x v)) (upper : ∀ v, x v ≤ 2) (e : SplitArc G) :
    splitCapacity G M x e ≤ 2*M := by
  rcases e with ⟨v,b⟩ | d
  · cases b
    · have hc := openingUnits_cast hM x grid v
      have hmr : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have hreal : (openingUnits M x v : ℝ) ≤ 2*(M : ℝ) := by
        rw [hc]
        nlinarith [upper v]
      change (openingUnits M x v : ℤ) ≤ 2*(M : ℤ)
      exact_mod_cast hreal
    · exact le_rfl
  · exact le_rfl

theorem splitDemand_abs_le (M : ℕ) (s t : V) (w : SplitVertex V) :
    |splitDemand M s t w| ≤ (M : ℤ) := by
  by_cases hs : w=(s,false) <;> by_cases ht : w=(t,true)
  all_goals simp [splitDemand,hs,ht,Int.natCast_nonneg]

theorem splitDemand_balanced (M : ℕ) (s t : V) :
    ∑ w : SplitVertex V, splitDemand M s t w = 0 := by
  simp [splitDemand,Finset.sum_sub_distrib]

theorem splitCost_bounds (buying rental : V → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (hb : ∀ v, 0 ≤ buying v ∧ buying v ≤ B)
    (ha : ∀ v, 0 ≤ rental v ∧ rental v ≤ B) (e : SplitArc G) :
    0 ≤ splitCost G buying rental e ∧ splitCost G buying rental e ≤ 2*B := by
  rcases e with ⟨v,b⟩ | d
  · cases b
    · change 0 ≤ rental v+0 ∧ rental v+0 ≤ 2*B
      constructor <;> linarith [(ha v).1,(ha v).2]
    · change 0 ≤ rental v+buying v ∧ rental v+buying v ≤ 2*B
      constructor <;> linarith [(ha v).1,(ha v).2,(hb v).1,(hb v).2]
  · simp only [splitCost]
    constructor <;> omega

end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.splitCapacity_le
#print axioms BuyAtBulkTight.Solver.Sequential.splitCost_bounds
