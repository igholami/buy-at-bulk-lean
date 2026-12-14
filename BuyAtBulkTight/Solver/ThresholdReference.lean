import BuyAtBulkTight.Solver.ThresholdTest
import BuyAtBulkTight.Solver.ThresholdComparison

set_option autoImplicit false

/-! The implemented test is compared to any second feasible solution on the same input data. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Threshold
open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}

structure SameData (lp other : FinitePathLP G (Fin h) P) : Prop where
  paths : ∀ i, lp.paths i = other.paths i
  support : ∀ i p, (lp.path i p).val.support = (other.path i p).val.support
  buying : lp.buying = other.buying
  length : lp.length = other.length

variable (lp other : FinitePathLP G (Fin h) P) (same : SameData lp other) (threshold : ℝ)

include same

theorem retainedPaths_eq (i : Fin h) : retainedPaths lp threshold i = retainedPaths other threshold i := by
  classical
  ext p
  simp only [mem_retainedPaths, same.paths, same.support, same.buying]

theorem retainedPrice_eq : retainedPrice lp threshold = retainedPrice other threshold := by
  funext v
  simp [retainedPrice, Deletion.mem_expensiveResources, same.buying]

theorem connected_iff : Connected lp threshold ↔ Connected other threshold := by
  unfold Connected
  simp_rw [retainedPaths_eq lp other same threshold]

theorem connected_of_reference (demand : Fin h → ℝ) (hd : ∀ i, 0 ≤ demand i)
    (hbound : Deletion.objective other demand ≤ threshold) : Connected lp threshold :=
  (connected_iff lp other same threshold).mpr
    (connected_of_objective_le other demand hd threshold hbound)

theorem roundCost_le_external_reference (connected : Connected lp threshold)
    (demand : Fin h → ℝ) (hd : ∀ i, 0 ≤ demand i)
    (hbound : Deletion.objective other demand ≤ threshold)
    (eta : ℝ) (heta : 0 ≤ eta) (hh : 0 < h) (t : ℕ) :
    CombinatorialRun.roundCost (seed lp threshold connected) demand eta t ≤
      Deletion.objective other demand := by
  apply (CombinatorialRun.roundCost_le_comparator
    (seed lp threshold connected) (comparator other demand hd threshold hbound)
    (retainedPaths_eq lp other same threshold) same.support same.length
    (retainedPrice_eq lp other same threshold) demand eta heta hh t).trans
  exact comparator_objective_le other demand hd threshold hbound

/-- A low-cost comparator is used only in the proof. The tested seed and its
feedback paths are generated from the original input's inventories and prices. -/
theorem test_succeeds_with_reference (demand : Fin h → ℝ) (hd : ∀ i, 0 ≤ demand i)
    (eta : ℝ) (heta : 0 ≤ eta) (hh : 0 < h) (T : ℕ) (hT : 0 < T)
    (hbound : Deletion.objective other demand ≤ threshold) :
    ∃ result, test lp demand eta T hT threshold = some result := by
  let connected := connected_of_reference lp other same threshold demand hd hbound
  have hp : passedRounds lp demand eta T threshold connected = true := by
    apply (passedRounds_iff lp demand eta T threshold connected).mpr
    intro t _
    exact (roundCost_le_external_reference lp other same threshold connected demand hd
      hbound eta heta hh t).trans hbound
  refine ⟨output lp threshold connected demand eta T hT, ?_⟩
  simp only [test, dite_eq_left connected, hp, ↓reduceIte]

/-- Failure lies below every feasible comparison objective on the same data,
and hence below an attained optimum when that comparator is chosen. -/
theorem test_failure_with_reference (demand : Fin h → ℝ) (hd : ∀ i, 0 ≤ demand i)
    (eta : ℝ) (heta : 0 ≤ eta) (hh : 0 < h) (T : ℕ) (hT : 0 < T)
    (failed : test lp demand eta T hT threshold = none) :
    threshold < Deletion.objective other demand := by
  by_contra hn
  obtain ⟨result, returned⟩ := test_succeeds_with_reference lp other same threshold demand hd
    eta heta hh T hT (le_of_not_gt hn)
  rw [failed] at returned
  cases returned

end BuyAtBulkTight.Solver.Threshold
