import BuyAtBulk.EdgeOnlyGap.Items.RealLPCast

set_option autoImplicit false
/-! Exact recovery of rational natural-LP data from rational real coordinates. -/
noncomputable section
namespace BuyAtBulkTight.Solver
open BuyAtBulk BuyAtBulk.EdgeOnlyGap

def RationalCoordinates (I : Instance) (f : RealFractionalSolution I) : Prop :=
  (∀ a, ∃ q : ℚ, f.1 a = q) ∧ ∀ i p, ∃ q : ℚ, f.2 i p = q

def rationalize (I : Instance) (f : RealFractionalSolution I)
    (rational : RationalCoordinates I f) : I.FractionalSolution where
  opening a := (rational.1 a).choose
  flow i p := (rational.2 i p).choose

theorem rationalize_cast (I : Instance) (f : RealFractionalSolution I)
    (rational : RationalCoordinates I f) :
    castFractional I (rationalize I f rational) = f := by
  apply Prod.ext
  · funext a
    exact (rational.1 a).choose_spec.symm
  · funext i p
    exact (rational.2 i p).choose_spec.symm

theorem rationalize_feasible (I : Instance) (f : RealFractionalSolution I)
    (rational : RationalCoordinates I f) (feasible : RealFeasible I f) :
    I.Feasible (rationalize I f rational) := by
  apply (realLPCast I (rationalize I f rational)).1.mp
  rw [rationalize_cast]
  exact feasible

theorem rationalize_objective (I : Instance) (f : RealFractionalSolution I)
    (rational : RationalCoordinates I f) :
    (lpObjective I (rationalize I f rational) : ℝ) = realLPObjective I f := by
  rw [← (realLPCast I (rationalize I f rational)).2,rationalize_cast]

theorem cast_rational_coordinates (I : Instance) (f : I.FractionalSolution) :
    RationalCoordinates I (castFractional I f) :=
  ⟨fun a => ⟨f.opening a,rfl⟩,fun i p => ⟨f.flow i p,rfl⟩⟩

end BuyAtBulkTight.Solver

#print axioms BuyAtBulkTight.Solver.rationalize_feasible
#print axioms BuyAtBulkTight.Solver.rationalize_objective
