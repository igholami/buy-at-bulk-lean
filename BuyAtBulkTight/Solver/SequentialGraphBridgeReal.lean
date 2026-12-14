import BuyAtBulkTight.Solver.SequentialGraphBridgeRouting
import BuyAtBulk.EdgeOnlyGap.Items.RealLPCast

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! The subdivision resource model and the original real natural LP have
exactly the same feasible objective values. These are concrete path transports,
not a supplied correspondence hypothesis. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.GraphBridge
open BuyAtBulk BuyAtBulk.NodeReduction BuyAtBulk.EdgeOnlyGap
open scoped BigOperators
local instance bridgeRealDecEq (D : GraphData) : DecidableEq (NodeReduction.Vertex D) :=
  Classical.decEq _
local instance bridgeRealDecRel (D : GraphData) : DecidableRel (NodeReduction.graph D).Adj :=
  Classical.decRel _
attribute [local instance] Classical.propDecidable

def toReal (D : GraphData) (f : (system D).FractionalRouting) :
    RealFractionalSolution D.toInstance := NaturalLP.toReal D.toInstance (projectRouting D f)

theorem toReal_feasible (D : GraphData) (f : (system D).FractionalRouting) :
    RealFeasible D.toInstance (toReal D f) := NaturalLP.toReal_feasible _ _

@[simp] theorem toReal_opening (D : GraphData) (f : (system D).FractionalRouting)
    (a : Fin D.resourceCount) : (toReal D f).1 a = f.opening (resourceVertex D a) := rfl

theorem toReal_resourceLoad (D : GraphData) (f : (system D).FractionalRouting)
    (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    (∑ p, if a ∈ D.toInstance.uses p then (toReal D f).2 i p else 0) =
      (system D).load i (f.flow i) (resourceVertex D a) := by
  rw [toReal, NaturalLP.toReal_load]
  exact projectFlow_load D i (f.flow i) a

theorem toReal_cost (D : GraphData) (f : (system D).FractionalRouting) :
    realLPObjective D.toInstance (toReal D f) = f.cost := by
  rw [toReal, NaturalLP.toReal_cost, projectRouting_cost]

def ofReal (D : GraphData) (f : RealFractionalSolution D.toInstance)
    (hf : RealFeasible D.toInstance f) : (system D).FractionalRouting :=
  liftRouting D (NaturalLP.toRouting D.toInstance f hf)

@[simp] theorem ofReal_opening (D : GraphData) (f : RealFractionalSolution D.toInstance)
    (hf : RealFeasible D.toInstance f) (a : Fin D.resourceCount) :
    (ofReal D f hf).opening (resourceVertex D a) = f.1 a :=
  liftOpening_resource D f.1 a

theorem ofReal_resourceLoad (D : GraphData) (f : RealFractionalSolution D.toInstance)
    (hf : RealFeasible D.toInstance f) (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    (system D).load i ((ofReal D f hf).flow i) (resourceVertex D a) =
      ∑ p, if a ∈ D.toInstance.uses p then f.2 i p else 0 := by
  change (system D).load i (liftFlow D i ((NaturalLP.toRouting D.toInstance f hf).flow i))
    (resourceVertex D a) = _
  rw [liftFlow_load]
  have h := NaturalLP.toReal_load D.toInstance (NaturalLP.toRouting D.toInstance f hf) i a
  rw [NaturalLP.toReal_toRouting] at h
  exact h.symm

theorem ofReal_cost (D : GraphData) (f : RealFractionalSolution D.toInstance)
    (hf : RealFeasible D.toInstance f) :
    (ofReal D f hf).cost = realLPObjective D.toInstance f := by
  rw [ofReal, liftRouting_cost, NaturalLP.toRouting_cost]

theorem nodePath_nonempty (D : GraphData) (f : RealFractionalSolution D.toInstance)
    (hf : RealFeasible D.toInstance f) (i : Fin D.requestCount) : Nonempty (NodePath D i) :=
  ⟨liftAllowed D i (Classical.choice (NaturalLP.allowed_nonempty D.toInstance f hf i))⟩

def ofRational (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) : (system D).FractionalRouting :=
  ofReal D (castFractional D.toInstance f) ((realLPCast D.toInstance f).1.mpr hf)

theorem ofRational_cost (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) :
    (ofRational D f hf).cost = (lpObjective D.toInstance f : ℝ) := by
  rw [ofRational, ofReal_cost, (realLPCast D.toInstance f).2]

theorem minimum_iff (D : GraphData) (f : RealFractionalSolution D.toInstance)
    (hf : RealFeasible D.toInstance f) :
    (∀ g, RealFeasible D.toInstance g →
      realLPObjective D.toInstance f ≤ realLPObjective D.toInstance g) ↔
      (∀ g : (system D).FractionalRouting, (ofReal D f hf).cost ≤ g.cost) := by
  constructor
  · intro hm g
    rw [ofReal_cost, ← toReal_cost D g]
    exact hm _ (toReal_feasible D g)
  · intro hm g hg
    simpa only [ofReal_cost] using hm (ofReal D g hg)

/-- A rational optimum of the original LP is an optimal comparator against
every real subdivision routing; no restriction to rational competitors remains. -/
theorem rational_minimum (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f)
    (minimum : ∀ g, D.toInstance.Feasible g →
      lpObjective D.toInstance f ≤ lpObjective D.toInstance g)
    (g : (system D).FractionalRouting) : (ofRational D f hf).cost ≤ g.cost := by
  have scalar := naturalLPScalarOptimum D.toInstance f hf minimum
  rw [ofRational_cost, ← toReal_cost D g]
  exact scalar.2.2.1 (toReal D g) (toReal_feasible D g)

end BuyAtBulkTight.Solver.Sequential.GraphBridge
