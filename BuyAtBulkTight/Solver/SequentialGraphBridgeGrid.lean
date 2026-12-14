import BuyAtBulkTight.Solver.SequentialGraphBounds
import BuyAtBulkTight.Solver.SequentialRoutingGrid
import BuyAtBulkTight.Solver.RealRationalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Grid and rational-coordinate preservation through actual path pushforwards. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators

namespace UnitFlow
variable {A B : Type} [Fintype A] [Fintype B]

theorem push_onGrid (map : A → B) (f : UnitFlow A) (M : ℕ)
    (grid : ∀ a, OnGrid M (f.mass a)) (b : B) : OnGrid M ((f.push map).mass b) := by
  classical
  apply onGrid_sum
  intro a
  split_ifs
  · exact grid a
  · exact ⟨0, by simp⟩

theorem push_rational (map : A → B) (f : UnitFlow A)
    (rational : ∀ a, ∃ q : ℚ, f.mass a = q) (b : B) :
    ∃ q : ℚ, (f.push map).mass b = q := by
  classical
  choose q hq using rational
  refine ⟨∑ a, if map a = b then q a else 0, ?_⟩
  simp only [push, hq, Rat.cast_sum, apply_ite, Rat.cast_zero]

end UnitFlow

namespace GraphBridge
open BuyAtBulk BuyAtBulk.NodeReduction BuyAtBulk.EdgeOnlyGap
local instance bridgeGridDecEq (D : GraphData) : DecidableEq (NodeReduction.Vertex D) :=
  Classical.decEq _
local instance bridgeGridDecRel (D : GraphData) : DecidableRel (NodeReduction.graph D).Adj :=
  Classical.decRel _
attribute [local instance] Classical.propDecidable

theorem toReal_onGrid (D : GraphData) (M : ℕ) (f : (system D).FractionalRouting)
    (grid : ResourceSystem.FractionalRouting.OnGrid (system D) M f) :
    (∀ a, OnGrid M ((toReal D f).1 a)) ∧ ∀ i p, OnGrid M ((toReal D f).2 i p) := by
  refine ⟨fun a => grid.2 (resourceVertex D a), ?_⟩
  intro i p
  change OnGrid M (NaturalLP.extend D.toInstance i (projectFlow D i (f.flow i)).mass p)
  unfold NaturalLP.extend
  split_ifs with hp
  · exact UnitFlow.push_onGrid (projectAllowed D i) (f.flow i) M (grid.1 i) ⟨p, hp⟩
  · exact ⟨0, by simp⟩

theorem toReal_rational (D : GraphData) (M : ℕ) (f : (system D).FractionalRouting)
    (grid : ResourceSystem.FractionalRouting.OnGrid (system D) M f) :
    RationalCoordinates D.toInstance (toReal D f) := by
  have hg := toReal_onGrid D M f grid
  exact ⟨fun a => onGrid_rational (hg.1 a), fun i p => onGrid_rational (hg.2 i p)⟩

theorem toReal_rational_of_coordinates (D : GraphData) (f : (system D).FractionalRouting)
    (opening : ∀ v, ∃ q : ℚ, f.opening v = q)
    (mass : ∀ i p, ∃ q : ℚ, (f.flow i).mass p = q) :
    RationalCoordinates D.toInstance (toReal D f) := by
  refine ⟨fun a => opening (resourceVertex D a), ?_⟩
  intro i p
  change ∃ q : ℚ, NaturalLP.extend D.toInstance i (projectFlow D i (f.flow i)).mass p = q
  unfold NaturalLP.extend
  split_ifs with hp
  · exact UnitFlow.push_rational (projectAllowed D i) (f.flow i) (mass i) ⟨p, hp⟩
  · exact ⟨0, by simp⟩

theorem ofRational_coordinates (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) :
    (∀ v, ∃ q : ℚ, (ofRational D f hf).opening v = q) ∧
      ∀ i p, ∃ q : ℚ, ((ofRational D f hf).flow i).mass p = q := by
  constructor
  · intro v
    change ∃ q : ℚ, liftOpening D (fun a => (f.opening a : ℝ)) v = q
    unfold liftOpening
    split_ifs with hv
    · exact ⟨f.opening (Classical.choose hv), rfl⟩
    · exact ⟨1, by simp⟩
  · intro i p
    change ∃ q : ℚ, (liftFlow D i
      ((NaturalLP.toRouting D.toInstance (castFractional D.toInstance f)
        ((realLPCast D.toInstance f).1.mpr hf)).flow i)).mass p = q
    exact UnitFlow.push_rational (liftAllowed D i) _
      (fun q => ⟨f.flow i q.val, rfl⟩) p

theorem toReal_ofRational_rational (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) :
    RationalCoordinates D.toInstance (toReal D (ofRational D f hf)) := by
  have rational := ofRational_coordinates D f hf
  exact toReal_rational_of_coordinates D _ rational.1 rational.2

/-- The zero-case path solution remains rational after both actual path maps. -/
theorem zeroRouting_rational (D : GraphData) (seed : D.toInstance.FractionalSolution)
    (hseed : D.toInstance.Feasible seed) :
    RationalCoordinates D.toInstance (toReal D (zeroRouting D seed hseed)) :=
  toReal_ofRational_rational D (GraphInitial.initialFractional D seed hseed)
    (GraphInitial.initialFractional_feasible D seed hseed)

end GraphBridge
end BuyAtBulkTight.Solver.Sequential
