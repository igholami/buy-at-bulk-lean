import BuyAtBulkTight.Solver.SequentialGraphBridgeReal
import BuyAtBulkTight.Solver.GraphInitial
import BuyAtBulkTight.Solver.CombinatorialSolver

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! The actual uniform-price baseline controls an attained minimum in the
full subdivision node model. The zero-baseline solution is constructed too. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.GraphBridge
open BuyAtBulk BuyAtBulk.NodeReduction BuyAtBulk.EdgeOnlyGap
open BuyAtBulkTight.Rounding.GraphBridge
open scoped BigOperators
local instance graphBoundsDecEq (D : GraphData) : DecidableEq (NodeReduction.Vertex D) :=
  Classical.decEq _
local instance graphBoundsDecRel (D : GraphData) : DecidableRel (NodeReduction.graph D).Adj :=
  Classical.decRel _

variable (D : GraphData) (seed : D.toInstance.FractionalSolution)
  (hseed : D.toInstance.Feasible seed) (hh : 0 < D.requestCount)

include hh in
theorem lower_le_lifted (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f) :
    GraphInitial.lower D seed hseed ≤ (ofRational D f hf).cost := by
  rw [ofRational_cost, ← GraphInitial.node_objective D f hf]
  exact CombinatorialSolver.lowerBound_le_reference (nodeInput D seed hseed)
    (GraphInitial.demand D) hh (nodeInput D f hf) (GraphInitial.same_data D seed hseed f hf)

include hh in
theorem lifted_minimum_bounds (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (minimum : ∀ g, D.toInstance.Feasible g →
      lpObjective D.toInstance f ≤ lpObjective D.toInstance g) :
    (∀ g : (system D).FractionalRouting, (ofRational D f hf).cost ≤ g.cost) ∧
      GraphInitial.lower D seed hseed ≤ (ofRational D f hf).cost ∧
      (ofRational D f hf).cost ≤ (D.requestCount : ℝ) * GraphInitial.lower D seed hseed := by
  refine ⟨rational_minimum D f hf minimum, lower_le_lifted D seed hseed hh f hf, ?_⟩
  rw [ofRational_cost]
  exact GraphInitial.minimum_upper D seed hseed hh f minimum

theorem lifted_minimum_value (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (minimum : ∀ g, D.toInstance.Feasible g →
      lpObjective D.toInstance f ≤ lpObjective D.toInstance g) :
    (ofRational D f hf).cost = realLPValue D.toInstance := by
  rw [ofRational_cost]
  exact (naturalLPScalarOptimum D.toInstance f hf minimum).2.2.2.2.symm

include hh in
/-- The comparator is obtained from the attained original rational optimum;
its optimality ranges over every real subdivision routing. -/
theorem exists_minimum_with_scale :
    ∃ f : (system D).FractionalRouting,
      (∀ g : (system D).FractionalRouting, f.cost ≤ g.cost) ∧
      f.cost = realLPValue D.toInstance ∧
      GraphInitial.lower D seed hseed ≤ f.cost ∧
      f.cost ≤ (D.requestCount : ℝ) * GraphInitial.lower D seed hseed := by
  obtain ⟨f, hf, minimum⟩ := NodeReduction.exists_optimal_canonical D seed hseed
  have bounds := lifted_minimum_bounds D seed hseed hh f hf (fun g hg => minimum g hg)
  exact ⟨ofRational D f hf, bounds.1,
    lifted_minimum_value D f hf (fun g hg => minimum g hg), bounds.2⟩

def zeroRouting : (system D).FractionalRouting :=
  ofRational D (GraphInitial.initialFractional D seed hseed)
    (GraphInitial.initialFractional_feasible D seed hseed)

include hh in
theorem zeroRouting_cost (hzero : GraphInitial.lower D seed hseed = 0) :
    (zeroRouting D seed hseed).cost = 0 := by
  rw [zeroRouting, ofRational_cost, GraphInitial.zero_initial D seed hseed hh hzero]
  norm_num

include hh in
theorem zeroRouting_minimum (hzero : GraphInitial.lower D seed hseed = 0)
    (g : (system D).FractionalRouting) : (zeroRouting D seed hseed).cost ≤ g.cost := by
  letI : ∀ i, Nonempty (NodePath D i) := nodePath_nonempty D (castFractional D.toInstance seed)
    ((realLPCast D.toInstance seed).1.mpr hseed)
  rw [zeroRouting_cost D seed hseed hh hzero]
  exact add_nonneg g.buying_nonneg g.rental_nonneg

include hh in
theorem zero_value (hzero : GraphInitial.lower D seed hseed = 0) :
    realLPValue D.toInstance = 0 := by
  obtain ⟨f, minimal, value, lower, upper⟩ := exists_minimum_with_scale D seed hseed hh
  simp only [hzero, mul_zero] at lower upper
  exact value.symm.trans (le_antisymm upper lower)

end BuyAtBulkTight.Solver.Sequential.GraphBridge
