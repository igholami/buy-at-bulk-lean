import BuyAtBulkTight.Solver.OriginalAverage
import BuyAtBulkTight.Solver.AveragePaths
import BuyAtBulkTight.Marginal.GraphResources

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-! Projecting the solver's uniform path samples to the original rational
node-and-edge LP preserves every load, opening, and objective value. -/
noncomputable section
namespace BuyAtBulkTight.Solver.GraphAverage
open BuyAtBulk BuyAtBulk.NodeReduction BuyAtBulkTight.Rounding
open BuyAtBulkTight.Rounding.GraphBridge
open scoped BigOperators
local instance graphAverageNodeDecEq (D : GraphData) :
    DecidableEq (NodeReduction.Vertex D) := Classical.decEq _

variable (D : GraphData) (f : D.toInstance.FractionalSolution)
  (hf : D.toInstance.Feasible f)

def output (samples : AveragePaths.Samples (nodeInput D f hf)) (t : ℕ) :
    IntegralOutput (nodeInput D f hf) where
  path := samples t
  bought := Finset.univ
  supported := fun _ _ _ => Finset.mem_univ _

def routing (samples : AveragePaths.Samples (nodeInput D f hf)) (t : ℕ) :
    D.toInstance.IntegralRouting := projectOutput D f hf (output D f hf samples t)

def average (samples : AveragePaths.Samples (nodeInput D f hf)) (T : ℕ) :
    D.toInstance.FractionalSolution :=
  OriginalAverage.average D.toInstance (fun t : Fin T => routing D f hf samples t)

theorem feasible (samples : AveragePaths.Samples (nodeInput D f hf))
    (T : ℕ) (hT : 0 < T) : D.toInstance.Feasible (average D f hf samples T) :=
  OriginalAverage.feasible _ _ hT

theorem count_eq (samples : AveragePaths.Samples (nodeInput D f hf))
    (T : ℕ) (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    OriginalAverage.count D.toInstance (fun t : Fin T => routing D f hf samples t) i a =
      AveragePaths.count (nodeInput D f hf) samples T i (resourceVertex D a) := by
  unfold OriginalAverage.count AveragePaths.count
  calc
    _ = ∑ t : Fin T, if resourceVertex D a ∈ (samples t i).val.support then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      have he := Marginal.GraphResources.project_resource_mem D f hf (output D f hf samples t) i a
      change (a ∈ D.toInstance.uses ((routing D f hf samples t).path i)) ↔
        resourceVertex D a ∈ (samples t i).val.support at he
      by_cases hm : a ∈ D.toInstance.uses ((routing D f hf samples t).path i)
      · simp only [ite_eq_left hm,ite_eq_left (he.mp hm)]
      · simp only [ite_eq_right hm,ite_eq_right (fun hn => hm (he.mpr hn))]
    _ = _ := Fin.sum_univ_eq_sum_range
      (fun t : ℕ => if resourceVertex D a ∈ (samples t i).val.support then 1 else 0) T

theorem maxCount_eq (samples : AveragePaths.Samples (nodeInput D f hf))
    (T : ℕ) (a : Fin D.resourceCount) :
    OriginalAverage.maxCount D.toInstance (fun t : Fin T => routing D f hf samples t) a =
      AveragePaths.maxCount (nodeInput D f hf) samples T (resourceVertex D a) := by
  unfold OriginalAverage.maxCount AveragePaths.maxCount
  congr 1
  funext i
  exact count_eq D f hf samples T i a

theorem opening_eq (samples : AveragePaths.Samples (nodeInput D f hf))
    (T : ℕ) (hT : 0 < T) (a : Fin D.resourceCount) :
    ((average D f hf samples T).opening a : ℝ) =
      (AveragePaths.averaged (nodeInput D f hf) samples T hT).opening (resourceVertex D a) := by
  change (((OriginalAverage.maxCount D.toInstance
    (fun t : Fin T => routing D f hf samples t) a : ℚ)/T : ℚ):ℝ) =
    (AveragePaths.maxCount (nodeInput D f hf) samples T (resourceVertex D a) : ℝ)/T
  simp only [Rat.cast_div,Rat.cast_natCast,maxCount_eq D f hf samples T a]

theorem real_node_cost_budget (cost : Fin D.resourceCount → ℚ)
    (opening : NodeReduction.Vertex D → ℝ) :
    (∑ v, (nodeCost D cost v : ℝ)*opening v) =
      ∑ a, (cost a : ℝ)*opening (resourceVertex D a) := by
  simp only [nodeCost,Rat.cast_sum,apply_ite,Rat.cast_zero,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

theorem buying_eq (samples : AveragePaths.Samples (nodeInput D f hf))
    (T : ℕ) (hT : 0 < T) :
    (D.toInstance.buyingCost (average D f hf samples T) : ℝ) =
      (AveragePaths.averaged (nodeInput D f hf) samples T hT).buyingBudget := by
  simp only [Instance.buyingCost,Rat.cast_sum,Rat.cast_mul]
  change (∑ a, (D.buying a : ℝ)*((average D f hf samples T).opening a : ℝ)) =
    ∑ v, (nodeCost D D.buying v : ℝ) *
      (AveragePaths.averaged (nodeInput D f hf) samples T hT).opening v
  rw [real_node_cost_budget]
  apply Finset.sum_congr rfl
  intro a _
  rw [opening_eq D f hf samples T hT a]

theorem length_eq (samples : AveragePaths.Samples (nodeInput D f hf))
    (T : ℕ) (hT : 0 < T) (i : Fin D.requestCount) :
    (D.toInstance.fractionalLength (average D f hf samples T) i : ℝ) =
      (AveragePaths.averaged (nodeInput D f hf) samples T hT).fractionalLength i := by
  rw [AveragePaths.averaged_length]
  change (D.toInstance.fractionalLength (OriginalAverage.average D.toInstance
    (fun t : Fin T => routing D f hf samples t)) i : ℝ) = _
  rw [OriginalAverage.length_identity]
  push_cast
  congr 1
  calc
    _ = ∑ t : Fin T, walkCost (nodeInput D f hf).length (samples t i).val := by
      apply Finset.sum_congr rfl
      intro t _
      exact projectOutput_length D f hf (output D f hf samples t) i
    _ = _ := Fin.sum_univ_eq_sum_range
      (fun t : ℕ => walkCost (nodeInput D f hf).length (samples t i).val) T

theorem rental_eq (samples : AveragePaths.Samples (nodeInput D f hf))
    (T : ℕ) (hT : 0 < T) :
    (D.toInstance.rentalCost (average D f hf samples T) : ℝ) =
      fractionalRental (AveragePaths.averaged (nodeInput D f hf) samples T hT)
        (fun i => (D.demand i : ℝ)) := by
  simp only [Instance.rentalCost,Rat.cast_sum,Rat.cast_mul,fractionalRental]
  apply Finset.sum_congr rfl
  intro i _
  rw [length_eq D f hf samples T hT i]

theorem objective_eq (samples : AveragePaths.Samples (nodeInput D f hf))
    (T : ℕ) (hT : 0 < T) :
    (D.toInstance.buyingCost (average D f hf samples T) : ℝ) +
        D.toInstance.rentalCost (average D f hf samples T) =
      Deletion.objective (AveragePaths.averaged (nodeInput D f hf) samples T hT)
        (fun i => (D.demand i : ℝ)) := by
  rw [buying_eq D f hf samples T hT,rental_eq D f hf samples T hT]
  rfl

#print axioms feasible
#print axioms objective_eq

end BuyAtBulkTight.Solver.GraphAverage
