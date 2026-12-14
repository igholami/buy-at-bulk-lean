import BuyAtBulkTight.Solver.ThresholdReference
import BuyAtBulkTight.Solver.GuessSelection
import BuyAtBulkTight.Solver.InitialBounds

set_option autoImplicit false

/-! The actual geometric-guess solver with exact parameters and fractional accuracy. -/
noncomputable section
namespace BuyAtBulkTight.Solver.CombinatorialSolver
open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators

def roundCount (r h : ℕ) (epsilon : ℝ) : ℕ :=
  Numerics.iterations r h (Numerics.reciprocalSteps epsilon)

def upperIndex (h : ℕ) (epsilon : ℝ) : ℕ :=
  Numerics.reciprocalSteps epsilon * roundingHeight h

theorem roundCount_pos (r h : ℕ) (epsilon : ℝ) (hr : 0 < r) (hh : 0 < h) (heps : 0 < epsilon) :
    0 < roundCount r h epsilon :=
  Numerics.iterations_pos r h _ hr hh (Numerics.reciprocalSteps_pos heps)

theorem upperIndex_pos (h : ℕ) (epsilon : ℝ) (hh : 0 < h) (heps : 0 < epsilon) :
    0 < upperIndex h epsilon :=
  Nat.mul_pos (Numerics.reciprocalSteps_pos heps) (roundingHeight_pos h hh)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}
variable (lp : FinitePathLP G (Fin h) P) (demand : Fin h → ℝ)
  (epsilon : ℝ) (r : ℕ) (hr : 0 < r) (hh : 0 < h) (heps : 0 < epsilon) (L : ℝ)

def testAt (j : ℕ) : Option (FinitePathLP G (Fin h) (fun _ => Fin (roundCount r h epsilon))) :=
  Threshold.test lp demand (Numerics.stepSize epsilon) (roundCount r h epsilon)
    (roundCount_pos r h epsilon hr hh heps) (GuessSearch.geometricGuess L (Numerics.stepSize epsilon) j)

def flag (j : ℕ) : Bool := (testAt lp demand epsilon r hr hh heps L j).isSome

def selectedIndex : ℕ :=
  GuessSearch.selected (flag lp demand epsilon r hr hh heps L) (upperIndex h epsilon)

def selectedTest : Option (FinitePathLP G (Fin h) (fun _ => Fin (roundCount r h epsilon))) :=
  testAt lp demand epsilon r hr hh heps L (selectedIndex lp demand epsilon r hr hh heps L)

def selectedGuess : ℝ :=
  GuessSearch.geometricGuess L (Numerics.stepSize epsilon) (selectedIndex lp demand epsilon r hr hh heps L)

theorem flag_true_iff (j : ℕ) : flag lp demand epsilon r hr hh heps L j = true ↔
    ∃ result, testAt lp demand epsilon r hr hh heps L j = some result := by
  cases ht : testAt lp demand epsilon r hr hh heps L j <;> simp [flag, ht]

theorem flag_false_iff (j : ℕ) : flag lp demand epsilon r hr hh heps L j = false ↔
    testAt lp demand epsilon r hr hh heps L j = none := by
  cases ht : testAt lp demand epsilon r hr hh heps L j <;> simp [flag, ht]

include hh in
theorem lowerBound_le_reference (other : FinitePathLP G (Fin h) P)
    (same : Threshold.SameData lp other) :
    PricedPaths.lowerBound lp demand ≤ Deletion.objective other demand := by
  apply PricedPaths.totalPrice_le_comparator lp other same.paths same.support same.length demand
    (PricedPaths.uniformShares lp) (PricedPaths.uniformShares_nonneg lp)
  intro v
  rw [PricedPaths.uniformShares_sum lp hh, same.buying]

variable (other : FinitePathLP G (Fin h) P) (same : Threshold.SameData lp other)
  (hd : ∀ i, 0 ≤ demand i) (hL : 0 < L)

include same hd hL in
theorem last_flag_true (hupper : Deletion.objective other demand ≤ (h : ℝ) * L) :
    flag lp demand epsilon r hr hh heps L (upperIndex h epsilon) = true := by
  have hlast := Numerics.last_guess_bounds_benchmark h (Numerics.reciprocalSteps epsilon)
    hL.le hupper (Numerics.reciprocalSteps_pos heps)
  have hbound : Deletion.objective other demand ≤
      GuessSearch.geometricGuess L (Numerics.stepSize epsilon) (upperIndex h epsilon) := hlast
  apply (flag_true_iff lp demand epsilon r hr hh heps L _).mpr
  exact Threshold.test_succeeds_with_reference lp other same _ demand hd
    (Numerics.stepSize epsilon) (Numerics.stepSize_pos heps).le hh _
    (roundCount_pos r h epsilon hr hh heps) hbound

include same hd in
theorem failure_bound (j : ℕ) (failed : flag lp demand epsilon r hr hh heps L j = false) :
    GuessSearch.geometricGuess L (Numerics.stepSize epsilon) j < Deletion.objective other demand := by
  have hnone := (flag_false_iff lp demand epsilon r hr hh heps L j).mp failed
  exact Threshold.test_failure_with_reference lp other same _ demand hd
    (Numerics.stepSize epsilon) (Numerics.stepSize_pos heps).le hh _
    (roundCount_pos r h epsilon hr hh heps) hnone

include same hd hL in
theorem selected_succeeds (hupper : Deletion.objective other demand ≤ (h : ℝ) * L) :
    ∃ result, selectedTest lp demand epsilon r hr hh heps L = some result := by
  have hgood := last_flag_true lp demand epsilon r hr hh heps L other same hd hL hupper
  have hs := GuessSearch.selected_spec (flag lp demand epsilon r hr hh heps L)
    (upperIndex h epsilon) (upperIndex_pos h epsilon hh heps) hgood
  exact (flag_true_iff lp demand epsilon r hr hh heps L _).mp hs.2.1

include same hd hL in
theorem selected_cost (heps1 : epsilon ≤ 1)
    (hlower : L ≤ Deletion.objective other demand)
    (hupper : Deletion.objective other demand ≤ (h : ℝ) * L)
    (priceBudget : ∀ q : ℝ, 0 ≤ q → (∑ v, Threshold.retainedPrice lp q v) ≤ (r : ℝ) * q)
    (result : FinitePathLP G (Fin h) (fun _ => Fin (roundCount r h epsilon)))
    (returned : selectedTest lp demand epsilon r hr hh heps L = some result) :
    Deletion.objective result demand ≤ (1 + epsilon) * Deletion.objective other demand := by
  have hgood := last_flag_true lp demand epsilon r hr hh heps L other same hd hL hupper
  have hguess : 0 < selectedGuess lp demand epsilon r hr hh heps L :=
    GuessSearch.geometricGuess_pos hL (Numerics.stepSize_pos heps).le _
  have hrounds : (r : ℝ) * Real.log (h : ℝ) ≤
      (Numerics.stepSize epsilon) ^ 2 * (roundCount r h epsilon : ℝ) :=
    Numerics.iterations_suffice r h _ hh (Numerics.reciprocalSteps_pos heps)
  have hcost := Threshold.test_some_cost_general lp demand (Numerics.stepSize epsilon)
    (roundCount r h epsilon) (roundCount_pos r h epsilon hr hh heps)
    (selectedGuess lp demand epsilon r hr hh heps L) hh (Numerics.stepSize_pos heps) hd
    hguess.le r (priceBudget _ hguess.le) hrounds result returned
  exact GuessSearch.selected_cost_accuracy (flag lp demand epsilon r hr hh heps L)
    (upperIndex h epsilon) (upperIndex_pos h epsilon hh heps) hgood
    (Deletion.objective_nonneg other demand hd) hlower heps heps1
    (failure_bound lp demand epsilon r hr hh heps L other same hd) hcost

theorem selected_connected_witness
    (result : FinitePathLP G (Fin h) (fun _ => Fin (roundCount r h epsilon)))
    (returned : selectedTest lp demand epsilon r hr hh heps L = some result) :
    ∃ connected : Threshold.Connected lp (selectedGuess lp demand epsilon r hr hh heps L),
      (∀ t < roundCount r h epsilon,
        CombinatorialRun.roundCost (Threshold.seed lp _ connected) demand (Numerics.stepSize epsilon) t ≤
          selectedGuess lp demand epsilon r hr hh heps L) ∧
      result = Threshold.output lp _ connected demand (Numerics.stepSize epsilon)
        (roundCount r h epsilon) (roundCount_pos r h epsilon hr hh heps) :=
  Threshold.test_some_witness lp demand (Numerics.stepSize epsilon) (roundCount r h epsilon)
    (roundCount_pos r h epsilon hr hh heps) (selectedGuess lp demand epsilon r hr hh heps L) result returned

theorem selected_properties
    (result : FinitePathLP G (Fin h) (fun _ => Fin (roundCount r h epsilon)))
    (returned : selectedTest lp demand epsilon r hr hh heps L = some result) :
    result.source = lp.source ∧ result.target = lp.target ∧
    result.buying = lp.buying ∧ result.length = lp.length ∧
    (∀ v, selectedGuess lp demand epsilon r hr hh heps L < lp.buying v → result.opening v = 0) ∧
    (∀ i t, ∃ p ∈ lp.paths i, HEq (result.path i t) (lp.path i p)) :=
  Threshold.test_some_properties lp demand (Numerics.stepSize epsilon) (roundCount r h epsilon)
    (roundCount_pos r h epsilon hr hh heps) (selectedGuess lp demand epsilon r hr hh heps L) result returned

include same hd hL in
theorem query_count (hupper : Deletion.objective other demand ≤ (h : ℝ) * L) :
    GuessSearch.selectedQueries (flag lp demand epsilon r hr hh heps L) (upperIndex h epsilon) ≤
      2 + Nat.clog 2 (upperIndex h epsilon) := by
  have hs := GuessSearch.selected_spec (flag lp demand epsilon r hr hh heps L)
    (upperIndex h epsilon) (upperIndex_pos h epsilon hh heps)
    (last_flag_true lp demand epsilon r hr hh heps L other same hd hL hupper)
  exact hs.2.2.2

include same hd hL in
/-- End-to-end fractional accuracy for the implemented selected test. All
algorithm definitions are independent of the comparator's flow and opening. -/
theorem solve_spec (heps1 : epsilon ≤ 1)
    (hlower : L ≤ Deletion.objective other demand)
    (hupper : Deletion.objective other demand ≤ (h : ℝ) * L)
    (priceBudget : ∀ q : ℝ, 0 ≤ q → (∑ v, Threshold.retainedPrice lp q v) ≤ (r : ℝ) * q) :
    ∃ result : FinitePathLP G (Fin h) (fun _ => Fin (roundCount r h epsilon)),
      selectedTest lp demand epsilon r hr hh heps L = some result ∧
      Deletion.objective result demand ≤ (1 + epsilon) * Deletion.objective other demand ∧
      ∃ connected : Threshold.Connected lp (selectedGuess lp demand epsilon r hr hh heps L),
        result = Threshold.output lp _ connected demand (Numerics.stepSize epsilon)
          (roundCount r h epsilon) (roundCount_pos r h epsilon hr hh heps) := by
  obtain ⟨result, returned⟩ := selected_succeeds lp demand epsilon r hr hh heps L other same hd hL hupper
  obtain ⟨connected, _, heq⟩ := selected_connected_witness lp demand epsilon r hr hh heps L result returned
  exact ⟨result, returned, selected_cost lp demand epsilon r hr hh heps L other same hd hL
    heps1 hlower hupper priceBudget result returned, connected, heq⟩

include lp in
theorem vertexCount_pos (hh : 0 < h) : 0 < Fintype.card V := by
  letI : Nonempty V := ⟨lp.source ⟨0, hh⟩⟩
  exact Fintype.card_pos

include same hd hL in
/-- Taking the number of vertices as the resource bound automatically supplies
the retained-price hypothesis. Sparse applications may use `solve_spec` instead. -/
theorem solve_spec_card (heps1 : epsilon ≤ 1)
    (hlower : L ≤ Deletion.objective other demand)
    (hupper : Deletion.objective other demand ≤ (h : ℝ) * L) :
    ∃ result : FinitePathLP G (Fin h) (fun _ => Fin (roundCount (Fintype.card V) h epsilon)),
      selectedTest lp demand epsilon (Fintype.card V) (vertexCount_pos lp hh) hh heps L = some result ∧
      Deletion.objective result demand ≤ (1 + epsilon) * Deletion.objective other demand := by
  obtain ⟨result, returned, hcost, _⟩ := solve_spec lp demand epsilon (Fintype.card V)
    (vertexCount_pos lp hh) hh heps L other same hd hL heps1 hlower hupper
    (fun q hq => Threshold.retainedPrice_total lp q hq)
  exact ⟨result, returned, hcost⟩

include same hd in
/-- The same algorithm with its actual uniform-price lower scale. -/
theorem solve_uniform_spec (heps1 : epsilon ≤ 1)
    (hpositive : 0 < PricedPaths.lowerBound lp demand)
    (hupper : Deletion.objective other demand ≤ (h : ℝ) * PricedPaths.lowerBound lp demand)
    (priceBudget : ∀ q : ℝ, 0 ≤ q → (∑ v, Threshold.retainedPrice lp q v) ≤ (r : ℝ) * q) :
    ∃ result : FinitePathLP G (Fin h) (fun _ => Fin (roundCount r h epsilon)),
      selectedTest lp demand epsilon r hr hh heps (PricedPaths.lowerBound lp demand) = some result ∧
      Deletion.objective result demand ≤ (1 + epsilon) * Deletion.objective other demand ∧
      ∃ connected : Threshold.Connected lp
          (selectedGuess lp demand epsilon r hr hh heps (PricedPaths.lowerBound lp demand)),
        result = Threshold.output lp _ connected demand (Numerics.stepSize epsilon)
          (roundCount r h epsilon) (roundCount_pos r h epsilon hr hh heps) :=
  solve_spec lp demand epsilon r hr hh heps (PricedPaths.lowerBound lp demand)
    other same hd hpositive heps1 (lowerBound_le_reference lp demand hh other same) hupper priceBudget

end BuyAtBulkTight.Solver.CombinatorialSolver
