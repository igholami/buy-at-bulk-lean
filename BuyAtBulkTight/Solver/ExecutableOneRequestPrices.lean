import BuyAtBulkTight.Solver.ExecutableTwoCallPrices

set_option autoImplicit false

/-!
# The complete two-call program returns the identified one-request result

The first decoded array, the second flow used by the actual label traversal,
and the scanned masked prices belong to the same `Native.runWithState`
result. The first array is addressed through the pointer written at the
initial heap cell; the return value and number of queries locate the price
array, and its preceding cell contains the recovered-label pointer.

This theorem starts from the explicit canonical first input, original
graph records, coefficient cells and query records in the inherited
contract. Their construction remains a separate layout obligation. The
fixed `Solver` parameter must itself carry proved machine executions; no
flow-optimality or potential oracle is an additional hypothesis here.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

open WordRAM MinCostFlow.Scaling.Machine

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance oneRequestPricesDecEq : DecidableEq V := Classical.decEq _
local instance oneRequestPricesDecRel : DecidableRel G.Adj := Classical.decRel _

/-- The actual first call, residual construction, second call, label
traversal and complete price scan refine the same mathematical result. -/
theorem two_call_prices_contract (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (cap : ∀ v, x v ≤ 2)
    (buying rental : V → ℤ) (path : G.Path s t)
    (rentalCell openingCell : V → ℕ) (vertices : List V)
    (nonnegative : ∀ v ∈ vertices, 0 ≤ rental v) (calls w C : ℕ) :
    let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
    let N := splitNetwork G M x buying rental s t
    let feasible : ∃ f, N.Feasible f :=
      ⟨liftedFlow G M x (UnitFlow.dirac path),
        liftedFlow_feasible G hM x hx grid buying rental _⟩
    let qs := ExecutableResultPrices.queries G M x buying rental s t rentalCell openingCell vertices
    let certified := ExecutableTwoCallPrices.contract N (2 * M) solver coins feasible w C M qs
    MeetsContract w (ExecutableTwoCallPrices.program solver) 0
      { pre := certified.pre
        post := fun args mem returned mem' => returned < 2 ^ w ∧
          mem' (args.getD 7 0) = ExecutableMinCostFlowArray.outputBase solver
            (perturbedSplitNetwork G M x buying rental s t) coins (args.getD 7 0) ∧
          ListAt mem' (mem' (args.getD 7 0))
            (ExecutableOutputFlow.flowValues N result.first.flow) ∧
          ∃ priceStart, returned = priceStart + vertices.length ∧ 0 < priceStart ∧
            ListAt mem' priceStart (vertices.map (fun v => (result.price v).toNat)) ∧
            SignedTableAt mem' (mem' (priceStart - 1)) (ExecutableResultPrices.labels result) ∧
            ZeroFrom mem' returned ∧ ∀ address < args.getD 7 0, mem' address = mem address
        cost := certified.cost } := by
  dsimp only
  let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
  let N := splitNetwork G M x buying rental s t
  let feasible : ∃ f, N.Feasible f :=
    ⟨liftedFlow G M x (UnitFlow.dirac path),
      liftedFlow_feasible G hM x hx grid buying rental _⟩
  let raw := fun a => (result.first.flow a : ℝ)
  let qs := ExecutableResultPrices.queries G M x buying rental s t rentalCell openingCell vertices
  have upperBound : ∀ a, (N.upper a).natAbs ≤ 2 * M := by
    intro a
    have capacity := splitCapacity_bounds_for_perturbation G hM x grid cap a
    change (splitCapacity G M x a).natAbs ≤ 2 * M
    have bound : ((splitCapacity G M x a).natAbs : ℤ) ≤ (2 * M : ℕ) := by
      rw [Int.natAbs_of_nonneg capacity.1]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using capacity.2
    exact_mod_cast bound
  have original := ExecutableTwoCallPrices.program_meetsContract N (2 * M) solver coins feasible
    w C M (fun _ => rfl) upperBound qs
  have sameFirst := first_result_eq G solver coins hM x hx grid buying rental path calls feasible
  change result.first = ExecutableFirstResult.result N (2 * M) solver coins feasible at sameFirst
  have sameRouting := runWithState_routing_eq G solver coins hM x hx grid buying rental path calls
  have sameLabels : ExecutableResidualPrices.labels N result.first.flow solver coins =
      ExecutableResultPrices.labels result := by
    change result.second = ExecutableRecoveredArrayLabels.routingResult solver coins N raw at sameRouting
    funext u
    change N.recoveredPotential raw (ExecutableRecoveredArrayLabels.routingResult solver coins N raw).flow (N.vertexEquiv.symm u) =
      N.recoveredPotential raw result.second.flow (N.vertexEquiv.symm u)
    rw [sameRouting]
  have samePrices := ExecutableResultPrices.output_words result rentalCell openingCell vertices nonnegative
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ := original args mem pos hostCoins words pre
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ?_, bound⟩
  change outcome.value < 2 ^ w ∧
    finalState.mem (args.getD 7 0) = ExecutableMinCostFlowArray.outputBase solver (N.perturbed (2 * M)) coins (args.getD 7 0) ∧
    ListAt finalState.mem (finalState.mem (args.getD 7 0))
      (ExecutableOutputFlow.flowValues (N.perturbed (2 * M))
        (ExecutableFirstResult.result N (2 * M) solver coins feasible).flow) ∧
    ∃ priceStart, outcome.value = priceStart + qs.length ∧ 0 < priceStart ∧
      ListAt finalState.mem priceStart (ExecutablePriceArray.outputWords M
        (ExecutableResidualPrices.labels N (ExecutableFirstResult.result N (2 * M) solver coins feasible).flow solver coins) qs) ∧
      SignedTableAt finalState.mem (finalState.mem (priceStart - 1))
        (ExecutableResidualPrices.labels N (ExecutableFirstResult.result N (2 * M) solver coins feasible).flow solver coins) ∧
      ZeroFrom finalState.mem outcome.value ∧ ∀ address < args.getD 7 0, finalState.mem address = mem address at post
  rw [← sameFirst, ← ExecutableFirstResult.flow_values_perturbed, sameLabels, samePrices] at post
  simpa only [qs, ExecutableResultPrices.queries, List.length_map, N, result,
    perturbedSplitNetwork] using post

end BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

#print axioms BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native.two_call_prices_contract
