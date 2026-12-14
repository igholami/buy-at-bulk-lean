import BuyAtBulkTight.Solver.SequentialGraphBridgePaths

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Exact real fractional-flow transport through the actual subdivision graph.
Unassigned free vertices are opened to one in the lifted comparator. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.GraphBridge
open BuyAtBulk BuyAtBulk.NodeReduction BuyAtBulk.EdgeOnlyGap
open scoped BigOperators
local instance graphBridgeDecEq (D : GraphData) : DecidableEq (NodeReduction.Vertex D) :=
  Classical.decEq _
local instance graphBridgeDecRel (D : GraphData) : DecidableRel (NodeReduction.graph D).Adj :=
  Classical.decRel _
attribute [local instance] Classical.propDecidable

def system (D : GraphData) : ResourceSystem (NodeReduction.Vertex D) D.requestCount (NodePath D) :=
  nodeResourceSystem (fun _ => NodeReduction.graph D)
    (fun i => .leaf i false) (fun i => .leaf i true)
    (fun v => (nodeCost D D.buying v : ℝ))
    (fun i v => (D.demand i : ℝ) * (nodeCost D D.length v : ℝ))
    (fun v => by exact_mod_cast nodeCost_nonneg D D.buying D.buying_nonneg v)
    (fun i v => mul_nonneg (by exact_mod_cast (D.demand_pos i).le)
      (by exact_mod_cast nodeCost_nonneg D D.length D.length_nonneg v))

@[simp] theorem system_load (D : GraphData) (i : Fin D.requestCount)
    (f : UnitFlow (NodePath D i)) (v : NodeReduction.Vertex D) :
    (system D).load i f v = f.nodeLoad (NodeReduction.graph D) v := by
  rw [f.nodeLoad_eq]
  simp only [system, nodeResourceSystem, ResourceSystem.load, List.mem_toFinset]

def projectFlow (D : GraphData) (i : Fin D.requestCount) (f : UnitFlow (NodePath D i)) :
    UnitFlow (NaturalLP.Allowed D.toInstance i) := f.push (projectAllowed D i)

def liftFlow (D : GraphData) (i : Fin D.requestCount)
    (f : UnitFlow (NaturalLP.Allowed D.toInstance i)) : UnitFlow (NodePath D i) :=
  f.push (liftAllowed D i)

theorem projectFlow_load (D : GraphData) (i : Fin D.requestCount)
    (f : UnitFlow (NodePath D i)) (a : Fin D.resourceCount) :
    (NaturalLP.system D.toInstance).load i (projectFlow D i f) a =
      (system D).load i f (resourceVertex D a) := by
  rw [system_load, f.nodeLoad_eq]
  change (∑ p, if a ∈ D.toInstance.uses p.val then
    (f.push (projectAllowed D i)).mass p else 0) = _
  rw [UnitFlow.push_indicator]
  apply Finset.sum_congr rfl
  intro p _
  exact if_congr (projectAllowed_resource D i p a) rfl rfl

theorem liftFlow_load (D : GraphData) (i : Fin D.requestCount)
    (f : UnitFlow (NaturalLP.Allowed D.toInstance i)) (a : Fin D.resourceCount) :
    (system D).load i (liftFlow D i f) (resourceVertex D a) =
      (NaturalLP.system D.toInstance).load i f a := by
  rw [system_load, UnitFlow.nodeLoad_eq]
  change (∑ p, if resourceVertex D a ∈ p.val.support then
    (f.push (liftAllowed D i)).mass p else 0) = _
  rw [UnitFlow.push_indicator]
  simp only [liftAllowed_resource]
  rfl

def liftOpening (D : GraphData) (opening : Fin D.resourceCount → ℝ)
    (v : NodeReduction.Vertex D) : ℝ :=
  if h : ∃ a, resourceVertex D a = v then opening (Classical.choose h) else 1

@[simp] theorem liftOpening_resource (D : GraphData) (opening : Fin D.resourceCount → ℝ)
    (a : Fin D.resourceCount) : liftOpening D opening (resourceVertex D a) = opening a := by
  have hex : ∃ b, resourceVertex D b = resourceVertex D a := ⟨a, rfl⟩
  rw [liftOpening, dif_pos hex]
  exact congrArg opening (resourceVertex_injective D (Classical.choose_spec hex))

end BuyAtBulkTight.Solver.Sequential.GraphBridge
