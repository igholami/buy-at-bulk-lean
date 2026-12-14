import BuyAtBulkTight.Solver.ExecutablePreparedRequest
import BuyAtBulkTight.Solver.ExecutableTwoCallAllocation

set_option autoImplicit false

/-! The existing fixed procedure with its actual return-address bounds
retained in the postcondition. This refinement enables a subsequent pass
to allocate after the returned array while preserving the same execution. -/

noncomputable section

attribute [local instance] Classical.propDecidable

namespace BuyAtBulkTight.Solver.ExecutablePreparedRequest

open WordRAM MinCostFlow MinCostFlow.Scaling.Machine
open ExecutableFirstInputLayout ExecutableFirstCanonicalInput ExecutableTwoCallBudget

variable {V A : Type} [Fintype V] [Fintype A] (N : FiniteNetwork V A)
  (U M : ℕ) (source target : V) (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
  (feasible : ∃ f : A → ℝ, N.Feasible f)

def allocationBound (count heap : ℕ) : ℕ :=
  ExecutableTwoCallPrices.allocationBound N U solver coins feasible count (inputEnd N U M source target heap)

def allocatedContract (w C : ℕ) (queries : List (ExecutablePriceArray.Query N.toInstance.n)) : Contract where
  pre := (contract N U M source target solver coins feasible w C queries).pre
  post args mem returned mem' := (contract N U M source target solver coins feasible w C queries).post args mem returned mem' ∧
    args.getD 7 0 ≤ returned ∧ returned ≤
      allocationBound N U M source target solver coins feasible queries.length (args.getD 7 0)
  cost := (contract N U M source target solver coins feasible w C queries).cost

private theorem allocated_original_layout {w graph heap : ℕ} {mem : ℕ → ℕ}
    (pre : (ExecutableFirstCanonicalInput.contract N U M source target w).pre
      [graph, (N.vertexEquiv source).val, (N.vertexEquiv target).val, M, U, heap] mem) :
    ListAt mem graph (ExecutableFirstRecordBuilder.inputWords N.toInstance.n (originalArcs N)) ∧
    graph + (ExecutableFirstRecordBuilder.inputWords N.toInstance.n (originalArcs N)).length ≤ heap ∧
    ∀ value ∈ ExecutableFirstRecordBuilder.inputWords N.toInstance.n (originalArcs N), value < 2 ^ w := by
  obtain ⟨g, h, arguments, builder, _⟩ := pre
  have graphEq : graph = g := by simpa using congrArg (fun xs : List ℕ => xs.getD 0 0) arguments
  have heapEq : heap = h := by simpa using congrArg (fun xs : List ℕ => xs.getD 5 0) arguments
  subst g
  subst h
  obtain ⟨g, h, arguments, graphAt, before, _, words, _⟩ := builder
  have graphEq : graph = g := by simpa using congrArg (fun xs : List ℕ => xs.getD 0 0) arguments
  have heapEq : heap = h := by simpa using congrArg (fun xs : List ℕ => xs.getD 5 0) arguments
  subst g
  subst h
  exact ⟨graphAt, before, words⟩

/-- The same execution retains the first decoded arc array below its return. -/
def retainedContract (w C : ℕ) (queries : List (ExecutablePriceArray.Query N.toInstance.n)) : Contract where
  pre := (allocatedContract N U M source target solver coins feasible w C queries).pre
  post args mem returned mem' :=
    (allocatedContract N U M source target solver coins feasible w C queries).post args mem returned mem' ∧
    ExecutableTwoCallPrices.firstEnd N U solver coins (inputEnd N U M source target (args.getD 7 0)) ≤ returned
  cost := (allocatedContract N U M source target solver coins feasible w C queries).cost

theorem retained_meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module solver b)) (positive : 0 < M)
    (zeroLower : ∀ a, N.lower a = 0) (nonnegativeUpper : ∀ a, 0 ≤ N.upper a)
    (upperBound : ∀ a, (N.upper a).natAbs ≤ U)
    (requestDemands : ∀ v, N.demand v = if v = source then (M : ℤ) else if v = target then -(M : ℤ) else 0)
    (C : ℕ) (queries : List (ExecutablePriceArray.Query N.toInstance.n)) :
    MeetsContract w host b (retainedContract N U M source target solver coins feasible w C queries) := by
  have prepareCall := ExecutableFirstCanonicalInput.meetsContract N U M source target (w := w)
    (hasAt_append_left (hasAt_tail installed)) positive zeroLower nonnegativeUpper requestDemands
  have continuationCall := ExecutableTwoCallPrices.retained_meetsContract N U solver coins feasible (w := w)
    (hasAt_append_right (hasAt_tail installed)) zeroLower upperBound C M queries
  let I := (N.perturbed U).toInstance
  apply meetsContract_of_runs installed.head
  intro args mem pos hostCoins words pre
  obtain ⟨graph, queryArray, heap, rfl, preparePre, queryAt, queryBefore, stored, budget⟩ := pre
  have graphWord : graph < 2 ^ w := words graph (by simp)
  have queryArrayWord : queryArray < 2 ^ w := words queryArray (by simp)
  have countWord : queries.length < 2 ^ w := words _ (by simp)
  have sourceWord : (N.vertexEquiv source).val < 2 ^ w := words _ (by simp)
  have targetWord : (N.vertexEquiv target).val < 2 ^ w := words _ (by simp)
  have MWord : M < 2 ^ w := words M (by simp)
  have UWord : U < 2 ^ w := words U (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  have smallWords : 2 < 2 ^ w := budget.smallWords
  have oneWord : 1 < 2 ^ w := by omega
  have endWord := budget.heap_word
  have fieldsLength := ExecutableFirstRecordBuilder.recordWords_length N.toInstance.n
    (N.vertexEquiv source).val (N.vertexEquiv target).val M U (originalArcs N)
  have heapBefore : heap + 3 ≤ inputEnd N U M source target heap := by
    dsimp only [inputEnd, inputStart, recordWords]
    omega
  have heap1Word : heap + 1 < 2 ^ w := by omega
  have heap2Word : heap + 2 < 2 ^ w := by omega
  have inputWord : inputStart N U M source target heap < 2 ^ w := by
    dsimp only [inputEnd] at endWord
    omega
  have lengthWord : I.encode.length < 2 ^ w := by
    change inputStart N U M source target heap + I.encode.length < 2 ^ w at endWord
    omega
  have baseWord : Num.base I.limbWidth < 2 ^ w := budget.baseWord
  obtain ⟨graphAt, graphBefore, graphWords⟩ := allocated_original_layout N U M source target preparePre
  apply runs_start_le
  unfold body
  refine runs_seq_call_le prepareCall
    (vs := [graph, (N.vertexEquiv source).val, (N.vertexEquiv target).val, M, U, heap])
    (by eval_expr) (by wram_words) preparePre ?_
  intro prepared preparedMemory preparedPos preparedPost
  change prepared = inputEnd N U M source target heap ∧
    preparedMemory heap = inputStart N U M source target heap ∧
    preparedMemory (heap + 1) = I.encode.length ∧
    preparedMemory (heap + 2) = Num.base I.limbWidth ∧
    ListAt preparedMemory (preparedMemory heap) I.encode ∧
    ZeroFrom preparedMemory prepared ∧ ∀ address < heap, preparedMemory address = mem address at preparedPost
  obtain ⟨rfl, descriptorStart, descriptorLength, descriptorBase, preparedAt, fresh, prepareFrame⟩ := preparedPost
  have inputAt : ListAt preparedMemory (inputStart N U M source target heap) I.encode := by
    rwa [descriptorStart] at preparedAt
  have storedPrepared : ∀ q ∈ queries, q.StoredBelow preparedMemory (inputEnd N U M source target heap) := by
    intro q member
    obtain ⟨rentalAt, openingAt, rentalBefore, openingBefore⟩ := stored q member
    exact ⟨(prepareFrame _ rentalBefore).trans rentalAt, (prepareFrame _ openingBefore).trans openingAt,
      by omega, by omega⟩
  have continuationPre := ExecutableTwoCallBudget.Budget.pre N U solver coins feasible budget
    preparedMemory inputAt (by rfl) fresh
    (graphAt.of_agree_below graphBefore prepareFrame) (by omega) graphWords
    (queryAt.of_agree_below queryBefore prepareFrame) (by omega) storedPrepared
  refine runs_seq_call_le continuationCall
    (vs := [inputStart N U M source target heap, I.encode.length, Num.base I.limbWidth,
      graph, queryArray, queries.length, M, inputEnd N U M source target heap])
    (by eval_expr) (by wram_words) continuationPre ?_
  intro returned finalMemory finalPos continuationPost
  obtain ⟨⟨continuationPost, allocationLower, allocationUpper⟩, firstArrayLower⟩ := continuationPost
  change inputEnd N U M source target heap ≤ returned at allocationLower
  change returned < 2 ^ w ∧
    finalMemory (inputEnd N U M source target heap) = ExecutableMinCostFlowArray.outputBase solver
      (N.perturbed U) coins (inputEnd N U M source target heap) ∧
    ListAt finalMemory (finalMemory (inputEnd N U M source target heap))
      (ExecutableOutputFlow.flowValues (N.perturbed U) (ExecutableFirstResult.result N U solver coins feasible).flow) ∧
    ∃ priceStart, returned = priceStart + queries.length ∧ 0 < priceStart ∧
      ListAt finalMemory priceStart (ExecutablePriceArray.outputWords M
        (ExecutableResidualPrices.labels N (ExecutableFirstResult.result N U solver coins feasible).flow solver coins) queries) ∧
      SignedTableAt finalMemory (finalMemory (priceStart - 1))
        (ExecutableResidualPrices.labels N (ExecutableFirstResult.result N U solver coins feasible).flow solver coins) ∧
      ZeroFrom finalMemory returned ∧ ∀ address < inputEnd N U M source target heap,
        finalMemory address = preparedMemory address at continuationPost
  obtain ⟨returnedWord, firstPointer, firstAt, priceStart, returnEq, pricePositive, pricesAt,
    labelsAt, finalFresh, continuationFrame⟩ := continuationPost
  have finalStart : finalMemory heap = inputStart N U M source target heap :=
    (continuationFrame heap (by omega)).trans descriptorStart
  have finalInput : ListAt finalMemory (finalMemory heap) I.encode := by
    rw [finalStart]
    exact inputAt.of_agree_below (by rfl) continuationFrame
  refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
  · refine ⟨?_, firstArrayLower⟩
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨returnedWord, finalStart, (continuationFrame (heap + 1) (by omega)).trans descriptorLength,
        (continuationFrame (heap + 2) (by omega)).trans descriptorBase, finalInput, firstPointer, firstAt,
        priceStart, returnEq, pricePositive, pricesAt, labelsAt, finalFresh, ?_⟩
      intro address before
      change address < heap at before
      exact (continuationFrame address (by omega)).trans (prepareFrame address before)
    · change heap ≤ returned
      omega
    · exact allocationUpper
  · simp only [retainedContract, allocatedContract, contract, ExecutableFirstCanonicalInput.contract,
      ExecutableTwoCallPrices.retainedContract, ExecutableTwoCallPrices.allocatedContract, ExecutableTwoCallPrices.contract,
      Expr.size_reg, Expr.size_bin, Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil]
    omega


theorem allocated_meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module solver b)) (positive : 0 < M)
    (zeroLower : ∀ a, N.lower a = 0) (nonnegativeUpper : ∀ a, 0 ≤ N.upper a)
    (upperBound : ∀ a, (N.upper a).natAbs ≤ U)
    (requestDemands : ∀ v, N.demand v = if v = source then (M : ℤ) else if v = target then -(M : ℤ) else 0)
    (C : ℕ) (queries : List (ExecutablePriceArray.Query N.toInstance.n)) :
    MeetsContract w host b (allocatedContract N U M source target solver coins feasible w C queries) := by
  have stronger := retained_meetsContract N U M source target solver coins feasible (w := w) installed
    positive zeroLower nonnegativeUpper upperBound requestDemands C queries
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ := stronger args mem pos hostCoins words pre
  exact ⟨body, bodyAt, outcome, finalState, cost, run, post.1, bound⟩

end BuyAtBulkTight.Solver.ExecutablePreparedRequest

#print axioms BuyAtBulkTight.Solver.ExecutablePreparedRequest.allocated_meetsContract

#print axioms BuyAtBulkTight.Solver.ExecutablePreparedRequest.retained_meetsContract
