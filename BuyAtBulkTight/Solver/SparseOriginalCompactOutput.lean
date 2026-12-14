import BuyAtBulkTight.Solver.SparseOriginalCompact
import BuyAtBulkTight.Solver.SequentialSupportTransport

/-! A complete integer-numerator encoding of the actual rational output in
the original graph path inventory, including the zero-cost branch. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.SparseOriginal
open BuyAtBulk BuyAtBulk.EdgeOnlyGap
local instance outputCompactDecEq (D : GraphData) :
    DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance outputCompactDecRel (D : GraphData) :
    DecidableRel (NodeReduction.graph D).Adj := Classical.decRel _
attribute [local instance] Classical.propDecidable

variable (D : GraphData) (seed : D.toInstance.FractionalSolution)
  (hseed : D.toInstance.Feasible seed) (hh : 0 < D.requestCount)
  (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1)

def outputFlow (i : Fin D.requestCount) : UnitFlow (Fin D.toInstance.pathCount) where
  mass := (realRun D seed hseed hh eps heps heps1).2 i
  nonneg := (realRun_feasible D seed hseed hh eps heps heps1).2.1 i
  unit := (realRun_feasible D seed hseed hh eps heps heps1).2.2.2.1 i

theorem outputFlow_zero (zero : GraphInitial.lower D seed hseed = 0) (i : Fin D.requestCount) :
    outputFlow D seed hseed hh eps heps heps1 i =
      UnitFlow.dirac ((GraphInitial.initialRouting D seed hseed).path i) := by
  apply UnitFlow.ext
  intro p
  change (realRun D seed hseed hh eps heps heps1).2 i p = _
  rw [realRun, ite_eq_left zero]
  by_cases equal : p = (GraphInitial.initialRouting D seed hseed).path i <;>
    simp [castFractional, GraphInitial.initialFractional, Instance.toFractional,
      UnitFlow.dirac, equal]

theorem outputFlow_positive (positive : GraphInitial.lower D seed hseed ≠ 0)
    (i : Fin D.requestCount) :
    outputFlow D seed hseed hh eps heps heps1 i =
      ((positiveNode D seed hseed hh eps heps heps1).flow i).push
        (fun p => (GraphBridge.projectAllowed D i p).val) := by
  apply UnitFlow.ext
  intro p
  change (realRun D seed hseed hh eps heps heps1).2 i p = _
  rw [realRun, ite_eq_right positive]
  exact (UnitFlow.push_subtype (fun q => D.toInstance.allowed i q = true)
    (GraphBridge.projectAllowed D i) ((positiveNode D seed hseed hh eps heps heps1).flow i) p).symm

theorem outputFlow_sparse (i : Fin D.requestCount) :
    (outputFlow D seed hseed hh eps heps heps1 i).positiveSupport.card ≤
      4*D.graph.edgeFinset.card+5 := by
  by_cases zero : GraphInitial.lower D seed hseed = 0
  · rw [outputFlow_zero D seed hseed hh eps heps heps1 zero i, UnitFlow.dirac_support_card]
    omega
  · rw [outputFlow_positive D seed hseed hh eps heps heps1 zero i]
    exact (UnitFlow.push_support_card_le _ _).trans
      (positiveNode_sparse D seed hseed hh eps heps heps1 i)

theorem outputFlow_grid (i : Fin D.requestCount) (p : Fin D.toInstance.pathCount) :
    OnGrid (outputDenominator D eps) ((outputFlow D seed hseed hh eps heps heps1 i).mass p) := by
  by_cases zero : GraphInitial.lower D seed hseed = 0
  · rw [outputFlow_zero D seed hseed hh eps heps heps1 zero i]
    by_cases equal : p = (GraphInitial.initialRouting D seed hseed).path i
    · have positive := outputDenominator_pos D hh eps heps heps1
      have nonzero : (outputDenominator D eps : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
      have oneGrid : OnGrid (outputDenominator D eps) (1 : ℝ) :=
        ⟨outputDenominator D eps, by simp only [div_self nonzero]⟩
      simpa [UnitFlow.dirac, equal] using oneGrid
    · have zeroGrid : OnGrid (outputDenominator D eps) (0 : ℝ) := ⟨0, by simp⟩
      simpa [UnitFlow.dirac, equal] using zeroGrid
  · exact (realRun_onGrid_of_positive D seed hseed hh eps heps heps1 zero).2 i p

def compactPaths (i : Fin D.requestCount) : List (ℕ × Fin D.toInstance.pathCount) :=
  (outputFlow D seed hseed hh eps heps heps1 i).compactList (outputDenominator D eps)

theorem outputFlow_mass_cast (i : Fin D.requestCount) (p : Fin D.toInstance.pathCount) :
    ((run D seed hseed hh eps heps heps1).flow i p : ℝ) =
      (outputFlow D seed hseed hh eps heps heps1 i).mass p :=
  congrArg (fun f : RealFractionalSolution D.toInstance => f.2 i p)
    (run_cast D seed hseed hh eps heps heps1)

theorem compactPaths_spec (i : Fin D.requestCount) :
    (compactPaths D seed hseed hh eps heps heps1 i).length ≤ 4*D.graph.edgeFinset.card+5 ∧
    ((compactPaths D seed hseed hh eps heps heps1 i).map Prod.fst).sum = outputDenominator D eps ∧
    (∀ entry ∈ compactPaths D seed hseed hh eps heps heps1 i,
      0 < entry.1 ∧ entry.1 ≤ outputDenominator D eps ∧
      (run D seed hseed hh eps heps heps1).flow i entry.2 =
        (entry.1 : ℚ)/(outputDenominator D eps : ℚ)) ∧
    ∀ p, (run D seed hseed hh eps heps heps1).flow i p ≠ 0 ↔
      ∃ numerator, (numerator,p) ∈ compactPaths D seed hseed hh eps heps heps1 i := by
  have hM := outputDenominator_pos D hh eps heps heps1
  have grid := outputFlow_grid D seed hseed hh eps heps heps1 i
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [compactPaths, UnitFlow.compactList_length]
    exact outputFlow_sparse D seed hseed hh eps heps heps1 i
  · exact UnitFlow.compactList_total _ hM grid
  · intro entry member
    obtain ⟨positive, bounded, value⟩ := UnitFlow.compactList_entry _ hM grid entry member
    refine ⟨positive, bounded, ?_⟩
    have realValue := (outputFlow_mass_cast D seed hseed hh eps heps heps1 i entry.2).trans value
    apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_div, Rat.cast_natCast] using realValue
  · intro p
    have castEqual := outputFlow_mass_cast D seed hseed hh eps heps heps1 i p
    change _ ↔ ∃ numerator, (numerator,p) ∈
      (outputFlow D seed hseed hh eps heps heps1 i).compactList (outputDenominator D eps)
    simp only [UnitFlow.compactList_mem, exists_eq_right]
    rw [← castEqual]
    exact Rat.cast_ne_zero.symm

end BuyAtBulkTight.Solver.Sequential.SparseOriginal

#print axioms BuyAtBulkTight.Solver.Sequential.SparseOriginal.compactPaths_spec
