import BuyAtBulkTight.Solver.ExecutableOrderedRequest
import BuyAtBulkTight.Solver.ExecutablePreparedAllocation

set_option autoImplicit false

/-! The complete existing request program, retaining its actual return allocation bounds. -/

noncomputable section
attribute [local instance] Classical.propDecidable

namespace BuyAtBulkTight.Solver.ExecutableOrderedRequest

open WordRAM MinCostFlow MinCostFlow.Scaling.Machine
open Sequential ExecutableOrderedResponse ExecutableOrderedSplitLayout

variable {n d : ℕ} {G : SimpleGraph (Fin n)} (dartOrder : G.Dart ≃ Fin d) (input : Request G)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance allocationDecidableEq : DecidableEq (Fin n) := Classical.decEq _
local instance allocationDecidableRel : DecidableRel G.Adj := Classical.decRel _

def allocationBound (heap : ℕ) : ℕ :=
  ExecutablePreparedRequest.allocationBound (input.network dartOrder) (2 * input.M) input.M
    (sourceVertex dartOrder input) (targetVertex dartOrder input) solver coins (input.feasible dartOrder)
    n (splitEnd n d heap)

def allocatedContract (w C : ℕ) : Contract where
  pre := (contract dartOrder input solver coins w C).pre
  post args mem returned mem' := (contract dartOrder input solver coins w C).post args mem returned mem' ∧
    splitEnd n d (args.getD 7 0) ≤ returned ∧
    returned ≤ allocationBound dartOrder input solver coins (args.getD 7 0)
  cost := (contract dartOrder input solver coins w C).cost

def firstArrayEnd (heap : ℕ) : ℕ :=
  ExecutableTwoCallPrices.firstEnd (input.network dartOrder) (2 * input.M) solver coins
    (ExecutablePreparedRequest.inputEnd (input.network dartOrder) (2 * input.M) input.M
      (sourceVertex dartOrder input) (targetVertex dartOrder input) (splitEnd n d heap))

/-- The return pointer lies beyond every decoded first-flow cell. -/
def retainedContract (w C : ℕ) : Contract where
  pre := (allocatedContract dartOrder input solver coins w C).pre
  post args mem returned mem' := (allocatedContract dartOrder input solver coins w C).post args mem returned mem' ∧
    firstArrayEnd dartOrder input solver coins (args.getD 7 0) ≤ returned
  cost := (allocatedContract dartOrder input solver coins w C).cost

theorem retained_meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module solver b)) (C : ℕ) :
    MeetsContract w host b (retainedContract dartOrder input solver coins w C) := by
  let vertices := vertexRecords input.M input.opening input.buying input.rental
  let darts := dartRecords G dartOrder
  let N := input.network dartOrder
  let source := sourceVertex dartOrder input
  let target := targetVertex dartOrder input
  have splitCall := ExecutableOrderedSplitInput.meetsContract (w := w)
    (hasAt_append_left (hasAt_tail installed)) input.M input.positive vertices darts
  apply meetsContract_of_runs installed.head
  intro args mem pos hostCoins words pre
  obtain ⟨coefficient, directed, heap, rfl, splitPre, budget⟩ := pre
  let qs := queries dartOrder input coefficient
  have prepareCall := ExecutablePreparedRequest.retained_meetsContract N (2 * input.M) input.M source target
    solver coins (input.feasible dartOrder) (w := w)
    (hasAt_append_right (hasAt_tail installed)) input.positive (input.zero_lower dartOrder)
    (upper_nonnegative dartOrder input) (input.upper_natAbs dartOrder) (demands dartOrder input) C qs
  have coefficientWord : coefficient < 2 ^ w := words coefficient (by simp)
  have directedWord : directed < 2 ^ w := words directed (by simp)
  have nWord : n < 2 ^ w := words n (by simp)
  have dWord : d < 2 ^ w := words d (by simp)
  have sourceWord : input.source.val < 2 ^ w := words _ (by simp)
  have targetWord : input.target.val < 2 ^ w := words _ (by simp)
  have MWord : input.M < 2 ^ w := words _ (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  have qsLength : qs.length = n := by simp only [qs, queries, List.length_ofFn]
  have splitFacts := splitPre
  obtain ⟨coef, dir, oldHeap, arguments, coefficientAt, coefficientBefore, _, _, splitSpace,
    splitVerticesWord, capacityWord, _⟩ := splitFacts
  have coefficientEq : coefficient = coef := by simpa using congrArg (fun xs : List ℕ => xs.getD 0 0) arguments
  have directedEq : directed = dir := by simpa using congrArg (fun xs : List ℕ => xs.getD 2 0) arguments
  have heapEq : heap = oldHeap := by simpa using congrArg (fun xs : List ℕ => xs.getD 5 0) arguments
  subst coef
  subst dir
  subst oldHeap
  have coefficientBefore' : coefficient + 3 * n ≤ heap := by
    simpa only [vertexRecords_length] using coefficientBefore
  have splitWord : splitEnd n d heap < 2 ^ w := by
    simpa only [splitEnd, vertexRecords_length, dartRecords_length] using splitSpace
  have splitVerticesWord' : 2 * n < 2 ^ w := by
    simpa only [vertexRecords_length] using splitVerticesWord
  have sourceBound := input.source.isLt
  have targetBound := input.target.isLt
  have oneWord : 1 < 2 ^ w := by omega
  have twoWord : 2 < 2 ^ w := by have positive := input.positive; omega
  have fiveWord : 5 < 2 ^ w := by dsimp only [splitEnd] at splitWord; omega
  have arcCountWord : 2 * n + d < 2 ^ w := by dsimp only [splitEnd] at splitWord; omega
  have arcCellsWord : 5 * (2 * n + d) < 2 ^ w := by dsimp only [splitEnd] at splitWord; omega
  have headerEndWord : heap + 2 < 2 ^ w := by dsimp only [splitEnd] at splitWord; omega
  have queryWord : queryStart n d heap < 2 ^ w := by
    dsimp only [queryStart, splitEnd] at *
    omega
  have splitSourceWord : 2 * input.source.val < 2 ^ w := by omega
  have splitTargetBaseWord : 2 * input.target.val < 2 ^ w := by omega
  have splitTargetWord : 2 * input.target.val + 1 < 2 ^ w := by omega
  apply runs_start_le
  unfold body
  refine runs_seq_call_le splitCall (vs := [coefficient, n, directed, d, input.M, heap])
    (by eval_expr) (by wram_words) splitPre ?_
  intro built builtMemory builtPos builtPost
  change built = heap + 2 + 14 * vertices.length + 5 * darts.length ∧
    ListAt builtMemory heap (ExecutableOrderedSplitInput.graphWords input.M vertices darts) ∧
    ListAt builtMemory (heap + (ExecutableOrderedSplitInput.graphWords input.M vertices darts).length)
      (ExecutableOrderedQueryRecords.outputWords 0 coefficient vertices.length) ∧
    ZeroFrom builtMemory built ∧ ∀ address < heap, builtMemory address = mem address at builtPost
  obtain ⟨builtEq, graphAt, queryAt, fresh, builtFrame⟩ := builtPost
  have builtEq' : built = splitEnd n d heap := by
    simpa only [vertices, darts, vertexRecords_length, dartRecords_length, splitEnd] using builtEq
  subst built
  have fresh' : ZeroFrom builtMemory (splitEnd n d heap) := by
    simpa only [vertices, darts, vertexRecords_length, dartRecords_length, splitEnd] using fresh
  have graphLength : (ExecutableOrderedSplitInput.graphWords input.M vertices darts).length = 2 + 10 * n + 5 * d := by
    rw [ExecutableOrderedSplitInput.graphWords_length]
    simp only [vertices, darts, vertexRecords_length, dartRecords_length]
  have queryOffset : heap + (ExecutableOrderedSplitInput.graphWords input.M vertices darts).length = queryStart n d heap := by
    rw [graphLength]
    dsimp only [queryStart]
    omega
  have graphEq : ExecutableOrderedSplitInput.graphWords input.M vertices darts =
      ExecutableFirstRecordBuilder.inputWords N.toInstance.n (ExecutableFirstInputLayout.originalArcs N) :=
    graph_words G dartOrder input.M input.opening input.buying input.rental input.source input.target
      input.buying_nonnegative input.rental_nonnegative
  have canonicalGraphLength : (ExecutableFirstRecordBuilder.inputWords N.toInstance.n
      (ExecutableFirstInputLayout.originalArcs N)).length = 2 + 10 * n + 5 * d := by
    rwa [graphEq] at graphLength
  rw [graphEq] at graphAt
  have queryEq : ExecutableOrderedQueryRecords.outputWords 0 coefficient vertices.length =
      ExecutablePriceArray.inputWords qs := by
    simpa only [vertices, vertexRecords_length, qs] using queries_input_words dartOrder input coefficient
  rw [queryOffset, queryEq] at queryAt
  have queryBefore : queryStart n d heap + (ExecutablePriceArray.inputWords qs).length ≤ splitEnd n d heap := by
    rw [ExecutablePriceArray.inputWords_length, qsLength]
    dsimp only [queryStart, splitEnd]
    omega
  have coefficientAtBuilt := coefficientAt.of_agree_below
    (by rw [ExecutableOrderedResourceArcs.inputWords_length]; exact coefficientBefore) builtFrame
  have storedOld := queries_stored dartOrder input coefficient heap builtMemory coefficientAtBuilt coefficientBefore'
  have stored : ∀ q ∈ qs, q.StoredBelow builtMemory (splitEnd n d heap) := by
    intro q member
    obtain ⟨rentalAt, openingAt, rentalBefore, openingBefore⟩ := storedOld q member
    refine ⟨rentalAt, openingAt, ?_, ?_⟩ <;> dsimp only [splitEnd] <;> omega
  have originalBefore : heap + (ExecutableFirstRecordBuilder.inputWords N.toInstance.n
      (ExecutableFirstInputLayout.originalArcs N)).length ≤ splitEnd n d heap := by
    rw [canonicalGraphLength]
    dsimp only [splitEnd]
    omega
  have recordSpace : splitEnd n d heap + (ExecutableFirstRecordBuilder.recordWords N.toInstance.n
      (N.vertexEquiv source).val (N.vertexEquiv target).val input.M (2 * input.M)
      (ExecutableFirstInputLayout.originalArcs N)).length < 2 ^ w := by
    have space := budget.inputSpace
    change splitEnd n d heap + (ExecutableFirstRecordBuilder.recordWords N.toInstance.n
      (N.vertexEquiv source).val (N.vertexEquiv target).val input.M (2 * input.M)
      (ExecutableFirstInputLayout.originalArcs N)).length +
        (N.perturbed (2 * input.M)).toInstance.encode.length < 2 ^ w at space
    omega
  have canonicalPre : (ExecutableFirstCanonicalInput.contract N (2 * input.M) input.M source target w).pre
      [heap, (N.vertexEquiv source).val, (N.vertexEquiv target).val, input.M, 2 * input.M, splitEnd n d heap] builtMemory := by
    refine ⟨heap, splitEnd n d heap, rfl,
      ⟨heap, splitEnd n d heap, rfl, graphAt, originalBefore, recordSpace, budget.originalWords,
        original_costs_nonnegative dartOrder input, budget.multiplierWord, budget.perturbationWords⟩,
      budget.inputSpace, budget.bitWord, budget.baseWord, budget.tokenWords, fresh'⟩
  have preparedPre : (ExecutablePreparedRequest.contract N (2 * input.M) input.M source target
      solver coins (input.feasible dartOrder) w C qs).pre
      [heap, queryStart n d heap, n, 2 * input.source.val, 2 * input.target.val + 1,
        input.M, 2 * input.M, splitEnd n d heap] builtMemory := by
    refine ⟨heap, queryStart n d heap, splitEnd n d heap, ?_, canonicalPre,
      queryAt, queryBefore, stored, budget.continuation⟩
    simp only [qsLength, N, source, target, source_index, target_index]
  wram_step
  wram_step
  refine runs_seq_call_le prepareCall
    (vs := [heap, queryStart n d heap, n, 2 * input.source.val, 2 * input.target.val + 1,
      input.M, 2 * input.M, splitEnd n d heap])
    (by eval_expr) (by wram_words) preparedPre ?_
  intro returned finalMemory finalPos preparedPost
  obtain ⟨⟨preparedPost, allocationLower, allocationUpper⟩, firstArrayLower⟩ := preparedPost
  have returnedWord : returned < 2 ^ w := preparedPost.1
  refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
  · refine ⟨?_, firstArrayLower⟩
    refine ⟨?_, allocationLower, ?_⟩
    · refine ⟨builtMemory, builtFrame, ?_⟩
      change (ExecutablePreparedRequest.contract N (2 * input.M) input.M source target
        solver coins (input.feasible dartOrder) w C qs).post
        [heap, queryStart n d heap, n, 2 * input.source.val, 2 * input.target.val + 1,
          input.M, 2 * input.M, splitEnd n d heap] builtMemory returned finalMemory
      exact preparedPost
    · change returned ≤ allocationBound dartOrder input solver coins heap
      change returned ≤ ExecutablePreparedRequest.allocationBound N (2 * input.M) input.M
        source target solver coins (input.feasible dartOrder) qs.length (splitEnd n d heap) at allocationUpper
      rw [qsLength] at allocationUpper
      exact allocationUpper
  · dsimp only [N, source, target, qs]
    simp only [retainedContract, allocatedContract, contract, ExecutableOrderedSplitInput.contract,
      ExecutablePreparedRequest.retainedContract, ExecutablePreparedRequest.allocatedContract, ExecutablePreparedRequest.contract,
      ExecutableTwoCallPrices.contract, ExecutableResidualPrices.contract, queries, List.length_ofFn,
      Expr.size_reg, Expr.size_bin, Expr.size_const, argsSize_cons, argsSize_nil,
      vertices, darts, vertexRecords_length, dartRecords_length]
    omega


theorem allocated_meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module solver b)) (C : ℕ) :
    MeetsContract w host b (allocatedContract dartOrder input solver coins w C) := by
  have stronger := retained_meetsContract dartOrder input solver coins (w := w) installed C
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ := stronger args mem pos hostCoins words pre
  exact ⟨body, bodyAt, outcome, finalState, cost, run, post.1, bound⟩

end BuyAtBulkTight.Solver.ExecutableOrderedRequest

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedRequest.allocated_meetsContract

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedRequest.retained_meetsContract
