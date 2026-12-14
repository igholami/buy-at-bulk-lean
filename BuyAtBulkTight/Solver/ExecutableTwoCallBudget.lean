import BuyAtBulkTight.Solver.ExecutableTwoCallPrices
import BuyAtBulkTight.Solver.ExecutableFirstInputLayout

set_option autoImplicit false

/-!
# Pure word and allocation bounds for the two-call continuation

These are precisely the scalar overflow/allocation premises of the checked
two-call program, separated from its concrete memory layouts. In
particular, no existence or correctness of a flow or potential is included
in this budget. Both are supplied by the fixed solver's execution theorem.
The separation permits a preceding program to construct the arrays and
discharge the memory premises for the actual continuation state.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableTwoCallBudget

open WordRAM MinCostFlow MinCostFlow.Scaling MinCostFlow.Scaling.Machine
open ExecutableMinCostFlow ExecutableRecoveredArrayLabels ExecutableRecordRecovery ExecutableFirstResult
open ExecutableNetworkBounds

variable {V A : Type} [Fintype V] [Fintype A] (N : FiniteNetwork V A) (U : ℕ)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
  (feasible : ∃ f : A → ℝ, N.Feasible f)

structure Budget (w C M : ℕ) (queries : List (ExecutablePriceArray.Query N.toInstance.n)) (heap : ℕ) : Prop where
  firstGuest : heap + 2 ^ (wordSize solver.wordConstant (N.perturbed U).toInstance.encode + 1) + 2 ≤ 2 ^ w
  firstOutput : heap + 1 + 2 ^ wordSize solver.wordConstant (N.perturbed U).toInstance.encode +
    (1 + (N.perturbed U).toInstance.m * integerWords U) + (N.perturbed U).toInstance.m < 2 ^ w
  capacityWord : U < 2 ^ w
  baseWord : Num.base (N.perturbed U).toInstance.limbWidth < 2 ^ w
  smallWords : 2 < 2 ^ w
  queryFits : ∀ q ∈ queries, q.Fits w
    (ExecutableResidualPrices.labels N (result N U solver coins feasible).flow solver coins)
  vertexWord : N.toInstance.n + 1 < 2 ^ w
  residual : ExecutableResidualRecovery.Budget N (result N U solver coins feasible).flow solver coins w C
    (ExecutableTwoCallPrices.firstEnd N U solver coins heap +
      (N.recoveryGraph (fun a => ((result N U solver coins feasible).flow a : ℝ))).solverWords.length)
  secondSpace : (execution solver coins N (fun a => ((result N U solver coins feasible).flow a : ℝ))).guestEnd
      (ExecutableResidualOutput.inputEnd N (result N U solver coins feasible).flow
        (ExecutableTwoCallPrices.firstEnd N U solver coins heap)) +
    outputBound N (fun a => ((result N U solver coins feasible).flow a : ℝ)) +
    (N.recoveryGraph (fun a => ((result N U solver coins feasible).flow a : ℝ))).m + 5 +
    5 * (N.recoveryGraph (fun a => ((result N U solver coins feasible).flow a : ℝ))).n +
    6 * (N.recoveryGraph (fun a => ((result N U solver coins feasible).flow a : ℝ))).m + 1 < 2 ^ w
  priceSpace : labelNodes (N.recoveryGraph (fun a => ((result N U solver coins feasible).flow a : ℝ))).n
    ((execution solver coins N (fun a => ((result N U solver coins feasible).flow a : ℝ))).outputBase
      (ExecutableResidualOutput.inputEnd N (result N U solver coins feasible).flow
        (ExecutableTwoCallPrices.firstEnd N U solver coins heap)) +
      (N.recoveryGraph (fun a => ((result N U solver coins feasible).flow a : ℝ))).m) +
    6 * (N.recoveryGraph (fun a => ((result N U solver coins feasible).flow a : ℝ))).m + 1 + queries.length < 2 ^ w

theorem Budget.heap_word {w C M heap : ℕ} {queries : List (ExecutablePriceArray.Query N.toInstance.n)}
    (budget : Budget N U solver coins feasible w C M queries heap) : heap < 2 ^ w := by
  calc
    heap ≤ heap + 2 ^ (wordSize solver.wordConstant (N.perturbed U).toInstance.encode + 1) := Nat.le_add_right _ _
    _ < heap + 2 ^ (wordSize solver.wordConstant (N.perturbed U).toInstance.encode + 1) + 2 :=
      Nat.lt_add_of_pos_right (by decide : 0 < 2)
    _ ≤ 2 ^ w := budget.firstGuest

/-- Construct the existing continuation precondition from its explicit
actual arrays and the pure scalar bounds above. -/
theorem Budget.pre {w C M heap input graph queryArray : ℕ}
    {queries : List (ExecutablePriceArray.Query N.toInstance.n)}
    (budget : Budget N U solver coins feasible w C M queries heap) (mem : ℕ → ℕ)
    (inputAt : ListAt mem input (N.perturbed U).toInstance.encode)
    (inputBefore : input + (N.perturbed U).toInstance.encode.length ≤ heap)
    (fresh : ZeroFrom mem heap)
    (graphAt : ListAt mem graph (ExecutableFirstRecordBuilder.inputWords N.toInstance.n
      (ExecutableFirstInputLayout.originalArcs N)))
    (graphBefore : graph + (ExecutableFirstRecordBuilder.inputWords N.toInstance.n
      (ExecutableFirstInputLayout.originalArcs N)).length ≤ heap)
    (graphWords : ∀ value ∈ ExecutableFirstRecordBuilder.inputWords N.toInstance.n
      (ExecutableFirstInputLayout.originalArcs N), value < 2 ^ w)
    (queryAt : ListAt mem queryArray (ExecutablePriceArray.inputWords queries))
    (queryBefore : queryArray + (ExecutablePriceArray.inputWords queries).length ≤ heap)
    (stored : ∀ q ∈ queries, q.StoredBelow mem heap) :
    (ExecutableTwoCallPrices.contract N U solver coins feasible w C M queries).pre
      [input, (N.perturbed U).toInstance.encode.length, Num.base (N.perturbed U).toInstance.limbWidth,
        graph, queryArray, queries.length, M, heap] mem := by
  have graphEq := ExecutableFirstInputLayout.input_words N (result N U solver coins feasible).flow
  refine ⟨input, graph, queryArray, heap, rfl,
    ⟨input, heap, rfl, inputAt, inputBefore, fresh, budget.firstGuest,
      budget.firstOutput, budget.capacityWord, budget.baseWord, budget.smallWords⟩,
    ?_, ?_, ?_, queryAt, queryBefore, stored, budget.queryFits, budget.vertexWord,
    budget.residual, budget.secondSpace, budget.priceSpace⟩
  · rwa [← graphEq]
  · rwa [← graphEq]
  · rwa [← graphEq]

end BuyAtBulkTight.Solver.ExecutableTwoCallBudget

#print axioms BuyAtBulkTight.Solver.ExecutableTwoCallBudget.Budget.pre
