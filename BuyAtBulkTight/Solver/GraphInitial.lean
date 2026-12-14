import BuyAtBulkTight.Solver.InitialBounds
import BuyAtBulkTight.Solver.ThresholdReference
import BuyAtBulkTight.Rounding.RealOptimum
import BuyAtBulk.Model.IntegralEmbedding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! The initial scale and the zero-cost case in the original node-and-edge
model. The algorithmic path choices use only the seed's input data. -/
noncomputable section
namespace BuyAtBulkTight.Solver.GraphInitial
open BuyAtBulk BuyAtBulk.EdgeOnlyGap BuyAtBulkTight.Rounding
open BuyAtBulkTight.Rounding.GraphBridge
open scoped BigOperators
local instance graphInitialNodeDecEq (D : GraphData) :
    DecidableEq (NodeReduction.Vertex D) := Classical.decEq _

variable (D : GraphData) (seed : D.toInstance.FractionalSolution)
  (hseed : D.toInstance.Feasible seed)

abbrev demand (i : Fin D.requestCount) : ℝ := D.demand i

theorem demand_nonneg (i : Fin D.requestCount) : 0 ≤ demand D i := by
  change (0:ℝ) ≤ (D.demand i : ℝ)
  exact_mod_cast (D.demand_pos i).le

def lower : ℝ := PricedPaths.lowerBound (nodeInput D seed hseed) (demand D)

def initialRouting : D.toInstance.IntegralRouting :=
  projectOutput D seed hseed (PricedPaths.initialOutput (nodeInput D seed hseed) (demand D))

def initialFractional : D.toInstance.FractionalSolution :=
  D.toInstance.toFractional (initialRouting D seed hseed)

theorem initialFractional_feasible : D.toInstance.Feasible (initialFractional D seed hseed) :=
  D.toInstance.toFractional_feasible _

theorem node_objective (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f) :
    Deletion.objective (nodeInput D f hf) (demand D) = (lpObjective D.toInstance f : ℝ) := by
  change (nodeInput D f hf).buyingBudget +
    fractionalRental (nodeInput D f hf) (fun i => (D.demand i : ℝ)) = _
  rw [nodeInput_buying,nodeInput_rental]
  simp only [lpObjective,Rat.cast_add]

theorem same_data (other : D.toInstance.FractionalSolution) (hother : D.toInstance.Feasible other) :
    Threshold.SameData (nodeInput D seed hseed) (nodeInput D other hother) :=
  ⟨fun _ => rfl,fun _ _ => rfl,rfl,rfl⟩

theorem lower_nonneg : 0 ≤ lower D seed hseed := by
  unfold lower PricedPaths.lowerBound PricedPaths.totalPrice
  apply Finset.sum_nonneg
  intro i _
  apply walkCost_nonneg
  intro v
  exact add_nonneg (PricedPaths.uniformShares_nonneg (nodeInput D seed hseed) i v)
    (mul_nonneg (demand_nonneg D i) ((nodeInput D seed hseed).length_nonneg v))

theorem initial_cost_bound (hh : 0 < D.requestCount) :
    (integralObjective D.toInstance (initialRouting D seed hseed) : ℝ) ≤
      D.requestCount * lower D seed hseed := by
  have hb := projectOutput_buying D seed hseed
    (PricedPaths.initialOutput (nodeInput D seed hseed) (demand D))
  have hr := projectOutput_rental D seed hseed
    (PricedPaths.initialOutput (nodeInput D seed hseed) (demand D))
  have hc := PricedPaths.initialOutput_cost_le (nodeInput D seed hseed) (demand D)
    (demand_nonneg D) hh
  have he : (integralObjective D.toInstance (initialRouting D seed hseed) : ℝ) =
      (D.toInstance.integralBuyingCost (initialRouting D seed hseed) : ℝ) +
      (PricedPaths.initialOutput (nodeInput D seed hseed) (demand D)).rental (demand D) := by
    simp only [integralObjective,Rat.cast_add,initialRouting,hr]
  rw [he]
  exact (add_le_add hb (le_refl _)).trans hc

theorem initialFractional_objective :
    lpObjective D.toInstance (initialFractional D seed hseed) =
      integralObjective D.toInstance (initialRouting D seed hseed) := by
  simp only [lpObjective,initialFractional,Instance.toFractional_buyingCost,
    Instance.toFractional_rentalCost,integralObjective]

theorem minimum_upper (hh : 0 < D.requestCount)
    (f : D.toInstance.FractionalSolution)
    (minimum : ∀ g, D.toInstance.Feasible g →
      lpObjective D.toInstance f ≤ lpObjective D.toInstance g) :
    (lpObjective D.toInstance f : ℝ) ≤ D.requestCount * lower D seed hseed := by
  have hm := minimum (initialFractional D seed hseed) (initialFractional_feasible D seed hseed)
  rw [initialFractional_objective] at hm
  have hc : (lpObjective D.toInstance f : ℝ) ≤
      (integralObjective D.toInstance (initialRouting D seed hseed) : ℝ) := by exact_mod_cast hm
  exact hc.trans (initial_cost_bound D seed hseed hh)

theorem zero_initial (hh : 0 < D.requestCount) (hzero : lower D seed hseed = 0) :
    lpObjective D.toInstance (initialFractional D seed hseed) = 0 := by
  have hu := initial_cost_bound D seed hseed hh
  rw [hzero,mul_zero,← initialFractional_objective] at hu
  have hl := Deletion.objective_nonneg (nodeInput D (initialFractional D seed hseed)
    (initialFractional_feasible D seed hseed)) (demand D) (demand_nonneg D)
  rw [node_objective] at hl
  have hz := le_antisymm hu hl
  exact_mod_cast hz

#print axioms minimum_upper
#print axioms zero_initial

end BuyAtBulkTight.Solver.GraphInitial
