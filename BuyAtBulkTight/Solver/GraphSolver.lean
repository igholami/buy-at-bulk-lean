import BuyAtBulkTight.Solver.GraphAverage
import BuyAtBulkTight.Solver.GraphInitial
import BuyAtBulkTight.Solver.GraphPriceBudget
import BuyAtBulkTight.Solver.CombinatorialSolver

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-! The price-update solver in the original rational node-and-edge LP.
The run uses the initial data, its own guesses and its own path samples;
optimal solutions are used only in its correctness proof. -/
noncomputable section
namespace BuyAtBulkTight.Solver.GraphSolver
open BuyAtBulk BuyAtBulk.EdgeOnlyGap BuyAtBulkTight.Rounding
open BuyAtBulkTight.Rounding.GraphBridge
open scoped BigOperators
local instance graphSolverNodeDecEq (D : GraphData) :
    DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
attribute [local instance] Classical.propDecidable

variable (D : GraphData) (seed : D.toInstance.FractionalSolution)
  (hseed : D.toInstance.Feasible seed) (hh : 0 < D.requestCount)
  (epsilon : ℝ) (heps : 0 < epsilon)

abbrev rounds : ℕ :=
  CombinatorialSolver.roundCount (GraphPriceBudget.resourceBound D) D.requestCount epsilon

include hh heps in
theorem rounds_pos : 0 < rounds D epsilon :=
  CombinatorialSolver.roundCount_pos _ _ _ (GraphPriceBudget.resourceBound_pos D) hh heps

abbrev chosenGuess : ℝ := CombinatorialSolver.selectedGuess
  (nodeInput D seed hseed) (GraphInitial.demand D) epsilon
  (GraphPriceBudget.resourceBound D) (GraphPriceBudget.resourceBound_pos D) hh heps
  (GraphInitial.lower D seed hseed)

abbrev chosenTest := CombinatorialSolver.selectedTest
  (nodeInput D seed hseed) (GraphInitial.demand D) epsilon
  (GraphPriceBudget.resourceBound D) (GraphPriceBudget.resourceBound_pos D) hh heps
  (GraphInitial.lower D seed hseed)

abbrev Result := FinitePathLP (NodeReduction.graph D) (Fin D.requestCount)
  (fun _ => Fin (rounds D epsilon))

def connected (result : Result D epsilon)
    (returned : chosenTest D seed hseed hh epsilon heps = some result) :
    Threshold.Connected (nodeInput D seed hseed) (chosenGuess D seed hseed hh epsilon heps) :=
  (CombinatorialSolver.selected_connected_witness (nodeInput D seed hseed)
    (GraphInitial.demand D) epsilon (GraphPriceBudget.resourceBound D)
    (GraphPriceBudget.resourceBound_pos D) hh heps (GraphInitial.lower D seed hseed)
    result returned).choose

def samples (result : Result D epsilon)
    (returned : chosenTest D seed hseed hh epsilon heps = some result) :
    AveragePaths.Samples (nodeInput D seed hseed) :=
  CombinatorialRun.sample (Threshold.seed (nodeInput D seed hseed)
    (chosenGuess D seed hseed hh epsilon heps) (connected D seed hseed hh epsilon heps result returned))
    (GraphInitial.demand D) (Numerics.stepSize epsilon)

def successfulFractional (result : Result D epsilon)
    (returned : chosenTest D seed hseed hh epsilon heps = some result) :
    D.toInstance.FractionalSolution :=
  GraphAverage.average D seed hseed (samples D seed hseed hh epsilon heps result returned)
    (rounds D epsilon)

theorem successful_feasible (result : Result D epsilon)
    (returned : chosenTest D seed hseed hh epsilon heps = some result) :
    D.toInstance.Feasible (successfulFractional D seed hseed hh epsilon heps result returned) :=
  GraphAverage.feasible D seed hseed _ _ (rounds_pos D hh epsilon heps)

theorem result_as_average (result : Result D epsilon)
    (returned : chosenTest D seed hseed hh epsilon heps = some result) :
    result = AveragePaths.averaged (nodeInput D seed hseed)
      (samples D seed hseed hh epsilon heps result returned) (rounds D epsilon)
        (rounds_pos D hh epsilon heps) := by
  have he := (CombinatorialSolver.selected_connected_witness (nodeInput D seed hseed)
    (GraphInitial.demand D) epsilon (GraphPriceBudget.resourceBound D)
    (GraphPriceBudget.resourceBound_pos D) hh heps (GraphInitial.lower D seed hseed)
    result returned).choose_spec.2
  exact he

theorem successful_objective (result : Result D epsilon)
    (returned : chosenTest D seed hseed hh epsilon heps = some result) :
    (lpObjective D.toInstance (successfulFractional D seed hseed hh epsilon heps result returned) : ℝ) =
      Deletion.objective result (GraphInitial.demand D) := by
  calc
    _ = Deletion.objective (AveragePaths.averaged (nodeInput D seed hseed)
        (samples D seed hseed hh epsilon heps result returned) (rounds D epsilon)
        (rounds_pos D hh epsilon heps)) (GraphInitial.demand D) := by
      simpa only [lpObjective,Rat.cast_add,successfulFractional,GraphInitial.demand] using GraphAverage.objective_eq D seed hseed
        (samples D seed hseed hh epsilon heps result returned) (rounds D epsilon)
        (rounds_pos D hh epsilon heps)
    _ = _ := congrArg (fun out => Deletion.objective out (GraphInitial.demand D))
      (result_as_average D seed hseed hh epsilon heps result returned).symm

/-- The zero-price path solution or the projection of the actual selected
threshold run. The impossible failure branch has a feasible fallback. -/
def run : D.toInstance.FractionalSolution :=
  if GraphInitial.lower D seed hseed = 0 then GraphInitial.initialFractional D seed hseed
  else match returned : chosenTest D seed hseed hh epsilon heps with
    | none => GraphInitial.initialFractional D seed hseed
    | some result => successfulFractional D seed hseed hh epsilon heps result returned

theorem run_feasible : D.toInstance.Feasible (run D seed hseed hh epsilon heps) := by
  unfold run
  split_ifs
  · exact GraphInitial.initialFractional_feasible D seed hseed
  · split
    · exact GraphInitial.initialFractional_feasible D seed hseed
    · exact successful_feasible D seed hseed hh epsilon heps _ _

theorem run_eq_success (hzero : GraphInitial.lower D seed hseed ≠ 0)
    (result : Result D epsilon)
    (returned : chosenTest D seed hseed hh epsilon heps = some result) :
    run D seed hseed hh epsilon heps =
      successfulFractional D seed hseed hh epsilon heps result returned := by
  simp only [run,ite_eq_right hzero]
  split
  · rename_i hnone
    rw [returned] at hnone
    cases hnone
  · rename_i other hother
    have he : other = result := Option.some.inj (hother.symm.trans returned)
    subst other
    rfl

theorem positive_run_correct (heps1 : epsilon ≤ 1)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (minimum : ∀ g, D.toInstance.Feasible g →
      lpObjective D.toInstance f ≤ lpObjective D.toInstance g)
    (hpositive : 0 < GraphInitial.lower D seed hseed) :
    (∃ result, chosenTest D seed hseed hh epsilon heps = some result) ∧
    (lpObjective D.toInstance (run D seed hseed hh epsilon heps) : ℝ) ≤
      (1+epsilon)*(lpObjective D.toInstance f : ℝ) := by
  have hupper : Deletion.objective (nodeInput D f hf) (GraphInitial.demand D) ≤
      D.requestCount * GraphInitial.lower D seed hseed := by
    rw [GraphInitial.node_objective]
    exact GraphInitial.minimum_upper D seed hseed hh f minimum
  obtain ⟨result,returned,hcost,_⟩ := CombinatorialSolver.solve_uniform_spec
    (nodeInput D seed hseed) (GraphInitial.demand D) epsilon (GraphPriceBudget.resourceBound D)
    (GraphPriceBudget.resourceBound_pos D) hh heps (nodeInput D f hf)
    (GraphInitial.same_data D seed hseed f hf) (GraphInitial.demand_nonneg D)
    heps1 hpositive hupper (GraphPriceBudget.retained_price_budget D seed hseed)
  refine ⟨⟨result,returned⟩,?_⟩
  have hzero : GraphInitial.lower D seed hseed ≠ 0 := ne_of_gt hpositive
  rw [run_eq_success D seed hseed hh epsilon heps hzero result returned]
  rw [successful_objective D seed hseed hh epsilon heps result returned]
  simpa only [GraphInitial.node_objective] using hcost

theorem run_le_minimum (heps1 : epsilon ≤ 1)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (minimum : ∀ g, D.toInstance.Feasible g →
      lpObjective D.toInstance f ≤ lpObjective D.toInstance g) :
    (lpObjective D.toInstance (run D seed hseed hh epsilon heps) : ℝ) ≤
      (1+epsilon)*(lpObjective D.toInstance f : ℝ) := by
  by_cases hz : GraphInitial.lower D seed hseed = 0
  · simp only [run,ite_eq_left hz]
    rw [GraphInitial.zero_initial D seed hseed hh hz,Rat.cast_zero]
    have hnon := Deletion.objective_nonneg (nodeInput D f hf)
      (GraphInitial.demand D) (GraphInitial.demand_nonneg D)
    rw [GraphInitial.node_objective] at hnon
    exact mul_nonneg (by linarith) hnon
  · exact (positive_run_correct D seed hseed hh epsilon heps heps1 f hf minimum
      (lt_of_le_of_ne (GraphInitial.lower_nonneg D seed hseed) (Ne.symm hz))).2

/-- Original rational feasibility and (1+epsilon) accuracy relative to the
attained minimum over ALL real feasible natural-LP flows. -/
theorem run_accuracy (heps1 : epsilon ≤ 1) :
    D.toInstance.Feasible (run D seed hseed hh epsilon heps) ∧
      (lpObjective D.toInstance (run D seed hseed hh epsilon heps) : ℝ) ≤
        (1+epsilon)*realLPValue D.toInstance := by
  obtain ⟨f,hf,hmin⟩ := NodeReduction.exists_optimal_canonical D seed hseed
  have scalar := naturalLPScalarOptimum D.toInstance f hf (fun g hg => hmin g hg)
  rw [scalar.2.2.2.2]
  exact ⟨run_feasible D seed hseed hh epsilon heps,
    run_le_minimum D seed hseed hh epsilon heps heps1 f hf (fun g hg => hmin g hg)⟩

#print axioms run_feasible
#print axioms run_accuracy

end BuyAtBulkTight.Solver.GraphSolver
