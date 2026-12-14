import BuyAtBulkTight.Solver.ThresholdComparator
import BuyAtBulkTight.Solver.ThresholdOutput

set_option autoImplicit false

/-! The actual threshold test, including empty inventories and failed price rounds. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Threshold
open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}
variable (lp : FinitePathLP G (Fin h) P) (demand : Fin h → ℝ) (eta : ℝ)
  (T : ℕ) (hT : 0 < T) (threshold : ℝ)

def passedRounds (connected : Connected lp threshold) : Bool :=
  (List.range T).all fun t =>
    decide (CombinatorialRun.roundCost (seed lp threshold connected) demand eta t ≤ threshold)

theorem passedRounds_iff (connected : Connected lp threshold) :
    passedRounds lp demand eta T threshold connected = true ↔
      ∀ t < T, CombinatorialRun.roundCost (seed lp threshold connected) demand eta t ≤ threshold := by
  simp [passedRounds]

/-- Every guess is tested. An empty retained inventory fails; otherwise the
test generates the feedback paths and checks each of their actual prices. -/
def test : Option (FinitePathLP G (Fin h) (fun _ => Fin T)) :=
  if connected : Connected lp threshold then
    if passedRounds lp demand eta T threshold connected then
      some (output lp threshold connected demand eta T hT)
    else none
  else none

theorem test_some_witness (result : FinitePathLP G (Fin h) (fun _ => Fin T))
    (returned : test lp demand eta T hT threshold = some result) :
    ∃ connected : Connected lp threshold,
      (∀ t < T, CombinatorialRun.roundCost (seed lp threshold connected) demand eta t ≤ threshold) ∧
      result = output lp threshold connected demand eta T hT := by
  unfold test at returned
  split_ifs at returned with hc hp
  · exact ⟨hc, (passedRounds_iff lp demand eta T threshold hc).mp hp,
      (Option.some.inj returned).symm⟩

/-- Every valid upper guess succeeds using the explicitly deleted comparator. -/
theorem test_succeeds (hh : 0 < h) (heta : 0 ≤ eta) (hd : ∀ i, 0 ≤ demand i)
    (hbound : Deletion.objective lp demand ≤ threshold) :
    ∃ result, test lp demand eta T hT threshold = some result := by
  let connected := connected_of_objective_le lp demand hd threshold hbound
  have hp : passedRounds lp demand eta T threshold connected = true := by
    apply (passedRounds_iff lp demand eta T threshold connected).mpr
    intro t _
    exact (roundCost_le_reference lp demand hd threshold connected hbound eta heta hh t).trans hbound
  refine ⟨output lp threshold connected demand eta T hT, ?_⟩
  simp only [test, dif_pos connected, hp, ↓reduceIte]

/-- Failure is a proved lower-bound certificate, including disconnection. -/
theorem test_failure_sound (hh : 0 < h) (heta : 0 ≤ eta) (hd : ∀ i, 0 ≤ demand i)
    (failed : test lp demand eta T hT threshold = none) :
    threshold < Deletion.objective lp demand := by
  by_contra hn
  obtain ⟨result, returned⟩ := test_succeeds lp demand eta T hT threshold hh heta hd (le_of_not_gt hn)
  rw [failed] at returned
  cases returned

theorem test_some_cost_general (hh : 0 < h) (heta : 0 < eta) (hd : ∀ i, 0 ≤ demand i)
    (hthreshold : 0 ≤ threshold) (r : ℕ)
    (priceBudget : (∑ v, retainedPrice lp threshold v) ≤ (r : ℝ) * threshold)
    (rounds : (r : ℝ) * Real.log (h : ℝ) ≤ eta ^ 2 * (T : ℝ))
    (result : FinitePathLP G (Fin h) (fun _ => Fin T))
    (returned : test lp demand eta T hT threshold = some result) :
    Deletion.objective result demand ≤ (1 + eta) ^ 2 * threshold := by
  obtain ⟨connected, successful, rfl⟩ := test_some_witness lp demand eta T hT threshold result returned
  rw [output_objective]
  exact CombinatorialRun.successful_cost_bound (seed lp threshold connected) demand eta
    hh heta hd T hT threshold hthreshold r priceBudget rounds successful

theorem test_some_cost (hh : 0 < h) (heta : 0 < eta) (hd : ∀ i, 0 ≤ demand i)
    (hthreshold : 0 ≤ threshold)
    (rounds : (Fintype.card V : ℝ) * Real.log (h : ℝ) ≤ eta ^ 2 * (T : ℝ))
    (result : FinitePathLP G (Fin h) (fun _ => Fin T))
    (returned : test lp demand eta T hT threshold = some result) :
    Deletion.objective result demand ≤ (1 + eta) ^ 2 * threshold :=
  test_some_cost_general lp demand eta T hT threshold hh heta hd hthreshold (Fintype.card V)
    (retainedPrice_total lp threshold hthreshold) rounds result returned

/-- The returned LP has the original endpoint and resource data, zero opening
at every discarded resource, and actual paths from the original inventory. -/
theorem test_some_properties (result : FinitePathLP G (Fin h) (fun _ => Fin T))
    (returned : test lp demand eta T hT threshold = some result) :
    result.source = lp.source ∧ result.target = lp.target ∧
    result.buying = lp.buying ∧ result.length = lp.length ∧
    (∀ v, threshold < lp.buying v → result.opening v = 0) ∧
    (∀ i t, ∃ p ∈ lp.paths i, HEq (result.path i t) (lp.path i p)) := by
  obtain ⟨connected, _, rfl⟩ := test_some_witness lp demand eta T hT threshold result returned
  refine ⟨rfl, rfl, rfl, rfl, output_opening_zero lp threshold connected demand eta T hT, ?_⟩
  intro i t
  obtain ⟨p, hp, hpath⟩ := output_path_retained lp threshold connected demand eta T hT i t
  exact ⟨p, ((mem_retainedPaths lp threshold i p).mp hp).1, heq_of_eq hpath⟩

end BuyAtBulkTight.Solver.Threshold
