import BuyAtBulkTight.Solver.SparseOriginal
import BuyAtBulkTight.Solver.SparsePreprocessedGrid
import BuyAtBulkTight.Solver.SequentialGraphBridgeGrid

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
/-! Rational original-LP output of the actual sequential optimization run. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.SparseOriginal
open BuyAtBulk BuyAtBulk.EdgeOnlyGap
local instance sequentialRationalDecEq (D : GraphData) :
    DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance sequentialRationalDecRel (D : GraphData) :
    DecidableRel (NodeReduction.graph D).Adj := Classical.decRel _
attribute [local instance] Classical.propDecidable
variable (D : GraphData) (seed : D.toInstance.FractionalSolution)
  (hseed : D.toInstance.Feasible seed) (hh : 0 < D.requestCount)
  (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1)

def outputDenominator : ℕ :=
  denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount (accuracyReciprocal eps)

include hh heps heps1 in
theorem outputDenominator_pos : 0 < outputDenominator D eps := by
  have hv : 0 < Fintype.card (NodeReduction.Vertex D) :=
    Fintype.card_pos_iff.mpr ⟨NodeReduction.Vertex.leaf ⟨0,hh⟩ false⟩
  have hK : 0 < accuracyReciprocal eps := by
    have := accuracyReciprocal_ge heps heps1
    omega
  exact denominator_pos hv hh hK

theorem positiveNode_onGrid :
    ResourceSystem.FractionalRouting.OnGrid (GraphBridge.system D) (outputDenominator D eps)
      (positiveNode D seed hseed hh eps heps heps1) := by
  letI : ∀ i, Nonempty (GraphBridge.NodePath D i) :=
    GraphBridge.nodePath_nonempty D (castFractional D.toInstance seed)
      ((realLPCast D.toInstance seed).1.mpr hseed)
  obtain ⟨f,minimum,_,_,upper⟩ := GraphBridge.exists_minimum_with_scale D seed hseed hh
  let S := GraphBridge.system D
  exact SparsePreprocessed.run_onGrid_of_minimum D
    S.buying S.rental S.buying_nonneg S.rental_nonneg
    (accuracyReciprocal eps) hh (accuracyReciprocal_ge heps heps1)
    (GraphInitial.lower D seed hseed) (GraphBridge.ofRational D seed hseed) f minimum upper

theorem realRun_onGrid_of_positive (hzero : GraphInitial.lower D seed hseed ≠ 0) :
    (∀ a, OnGrid (outputDenominator D eps) ((realRun D seed hseed hh eps heps heps1).1 a)) ∧
      ∀ i p, OnGrid (outputDenominator D eps) ((realRun D seed hseed hh eps heps heps1).2 i p) := by
  rw [realRun,ite_eq_right hzero]
  exact GraphBridge.toReal_onGrid D _ _ (positiveNode_onGrid D seed hseed hh eps heps heps1)

theorem realRun_rational : RationalCoordinates D.toInstance (realRun D seed hseed hh eps heps heps1) := by
  unfold realRun
  split_ifs
  · exact cast_rational_coordinates D.toInstance _
  · exact GraphBridge.toReal_rational D _ _ (positiveNode_onGrid D seed hseed hh eps heps heps1)

def run : D.toInstance.FractionalSolution :=
  rationalize D.toInstance (realRun D seed hseed hh eps heps heps1)
    (realRun_rational D seed hseed hh eps heps heps1)

theorem run_cast : castFractional D.toInstance (run D seed hseed hh eps heps heps1) =
    realRun D seed hseed hh eps heps heps1 := rationalize_cast _ _ _

theorem run_feasible : D.toInstance.Feasible (run D seed hseed hh eps heps heps1) :=
  rationalize_feasible _ _ _ (realRun_feasible D seed hseed hh eps heps heps1)

/-- A rational feasible solution of the original natural LP, with full
fractional accuracy, produced by the defined sequential run. -/
theorem run_accuracy :
    D.toInstance.Feasible (run D seed hseed hh eps heps heps1) ∧
      (lpObjective D.toInstance (run D seed hseed hh eps heps heps1) : ℝ) ≤
        (1+eps)*realLPValue D.toInstance := by
  refine ⟨run_feasible D seed hseed hh eps heps heps1,?_⟩
  rw [run,rationalize_objective]
  exact (realRun_accuracy D seed hseed hh eps heps heps1).2

end BuyAtBulkTight.Solver.Sequential.SparseOriginal

#print axioms BuyAtBulkTight.Solver.Sequential.SparseOriginal.positiveNode_onGrid
#print axioms BuyAtBulkTight.Solver.Sequential.SparseOriginal.realRun_rational
#print axioms BuyAtBulkTight.Solver.Sequential.SparseOriginal.run_accuracy
