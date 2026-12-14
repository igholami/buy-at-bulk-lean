import BuyAtBulkTight.Solver.GraphAverage
import BuyAtBulkTight.Solver.ThresholdInventory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! The iteration count charges priced resources only. The complete
subdivision carrier may contain extra zero-price vertices. -/
noncomputable section
namespace BuyAtBulkTight.Solver.GraphPriceBudget
open BuyAtBulk BuyAtBulk.NodeReduction BuyAtBulkTight.Rounding
open BuyAtBulkTight.Rounding.GraphBridge
open scoped BigOperators
local instance graphBudgetNodeDecEq (D : GraphData) :
    DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
attribute [local instance] Classical.propDecidable

def resourceBound (D : GraphData) : ℕ := max 1 D.resourceCount

theorem resourceBound_pos (D : GraphData) : 0 < resourceBound D := by
  unfold resourceBound
  omega

theorem nodeCost_resource (D : GraphData) (cost : Fin D.resourceCount → ℚ)
    (a : Fin D.resourceCount) : nodeCost D cost (resourceVertex D a) = cost a := by
  simp only [nodeCost,(resourceVertex_injective D).eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem retained_price_budget (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (G : ℝ) (hG : 0 ≤ G) :
    (∑ v, Threshold.retainedPrice (nodeInput D f hf) G v) ≤ (resourceBound D : ℝ)*G := by
  have hid : (∑ v, Threshold.retainedPrice (nodeInput D f hf) G v) =
      ∑ v, (nodeCost D D.buying v : ℝ) *
        (if (nodeCost D D.buying v : ℝ) ≤ G then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro v _
    unfold Threshold.retainedPrice
    have hm := Deletion.mem_expensiveResources (nodeInput D f hf) G v
    change (v ∈ Deletion.expensiveResources (nodeInput D f hf) G) ↔
      G < (nodeCost D D.buying v : ℝ) at hm
    by_cases hv : (nodeCost D D.buying v : ℝ) ≤ G
    · have hn : v ∉ Deletion.expensiveResources (nodeInput D f hf) G :=
        fun hx => not_lt_of_ge hv (hm.mp hx)
      simp only [ite_eq_right hn,ite_eq_left hv,mul_one]
      rfl
    · have hn := hm.mpr (lt_of_not_ge hv)
      simp only [ite_eq_left hn,ite_eq_right hv,mul_zero]
  rw [hid,GraphAverage.real_node_cost_budget]
  simp_rw [nodeCost_resource]
  calc
    _ ≤ ∑ _a : Fin D.resourceCount,G := by
      apply Finset.sum_le_sum
      intro a _
      split_ifs with ha
      · simpa only [mul_one] using ha
      · simpa only [mul_zero] using hG
    _ = (D.resourceCount:ℝ)*G := by simp
    _ ≤ (resourceBound D:ℝ)*G := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (le_max_right 1 D.resourceCount)) hG

#print axioms retained_price_budget

end BuyAtBulkTight.Solver.GraphPriceBudget
