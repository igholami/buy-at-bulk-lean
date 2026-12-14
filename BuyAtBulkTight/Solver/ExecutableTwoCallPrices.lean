import BuyAtBulkTight.Solver.ExecutableResidualPrices
import BuyAtBulkTight.Solver.ExecutableFirstResult

set_option autoImplicit false

/-!
# The actual first call followed by recovery and the complete price array

The first canonical input encodes `N.perturbed U`, with costs
`(U*|A|+1)c+1`. Its decoded arc array is passed directly to the residual
builder. The same fixed solver executes on the constructed native auxiliary
input, and the actual label traversal and complete masked-price scan follow
in the same memory. Neither path enumeration nor a canonical relift occurs.
The initial heap cell stores the first decoded array pointer after its
temporary output-length header has served the decoder. The final return
value and query count locate the price array, whose preceding cell stores
the pointer to the recovered labels.

The initial canonical input, retained original graph records and query
records are explicit input layouts here. Their earlier construction is not
charged by this contract. Neither flow optimality nor a potential oracle is
a premise; both returned results come from the solver execution contract.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableTwoCallPrices

open WordRAM MinCostFlow MinCostFlow.Scaling MinCostFlow.Scaling.Machine
open ExecutableMinCostFlow ExecutableRecoveredArrayLabels ExecutableRecordRecovery
open ExecutableFirstResult

/-- Arguments `[firstInput, firstLength, firstBase, originalGraph,
queries, queryCount, M, heap]`. -/
def body (firstCall continuation : ℕ) : Stmt :=
  .assign 8 (.load (.bin .add (.reg 3) (.const 1))) ;;
  .call 9 firstCall [.reg 0, .reg 1, .reg 7, .reg 8, .reg 2] ;;
  .store (.reg 7) (.bin .sub (.reg 9) (.reg 8)) ;;
  .call 10 continuation [.reg 3, .bin .sub (.reg 9) (.reg 8), .reg 4, .reg 5, .reg 6, .reg 9] ;;
  .ret (.reg 10)

def continuationBase (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : ℕ :=
  b + 1 + (ExecutableMinCostFlowArray.module solver (b + 1)).length

def module (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : List Stmt :=
  body (b + 1) (continuationBase solver b) ::
    (ExecutableMinCostFlowArray.module solver (b + 1) ++
      ExecutableResidualPrices.module solver (continuationBase solver b))

def program (solver : ExecutableMinCostFlow.Solver) : Program := ⟨module solver 0⟩

variable {V A : Type} [Fintype V] [Fintype A] (N : FiniteNetwork V A) (U : ℕ)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
  (feasible : ∃ f : A → ℝ, N.Feasible f)

def firstEnd (heap : ℕ) : ℕ :=
  ExecutableMinCostFlowArray.outputBase solver (N.perturbed U) coins heap + (N.perturbed U).toInstance.m

def contract (w C M : ℕ) (queries : List (ExecutablePriceArray.Query N.toInstance.n)) : Contract where
  pre args mem := ∃ input graph queryArray heap,
    args = [input, (N.perturbed U).toInstance.encode.length,
      MinCostFlow.Num.base (N.perturbed U).toInstance.limbWidth, graph, queryArray, queries.length, M, heap] ∧
    (ExecutableMinCostFlowArray.contract solver (N.perturbed U) coins feasible w U).pre
      [input, (N.perturbed U).toInstance.encode.length, heap, (N.perturbed U).toInstance.m,
        MinCostFlow.Num.base (N.perturbed U).toInstance.limbWidth] mem ∧
    ListAt mem graph (ExecutableActiveGraph.inputWords N.toInstance.n
      (ExecutableActiveGraphLayout.items N (result N U solver coins feasible).flow)) ∧
    graph + (ExecutableActiveGraph.inputWords N.toInstance.n
      (ExecutableActiveGraphLayout.items N (result N U solver coins feasible).flow)).length ≤ heap ∧
    (∀ value ∈ ExecutableActiveGraph.inputWords N.toInstance.n
      (ExecutableActiveGraphLayout.items N (result N U solver coins feasible).flow), value < 2 ^ w) ∧
    ListAt mem queryArray (ExecutablePriceArray.inputWords queries) ∧
    queryArray + (ExecutablePriceArray.inputWords queries).length ≤ heap ∧
    (∀ q ∈ queries, q.StoredBelow mem heap) ∧
    (∀ q ∈ queries, q.Fits w
      (ExecutableResidualPrices.labels N (result N U solver coins feasible).flow solver coins)) ∧
    N.toInstance.n + 1 < 2 ^ w ∧
    ExecutableResidualRecovery.Budget N (result N U solver coins feasible).flow solver coins w C
      (firstEnd N U solver coins heap +
        (N.recoveryGraph (fun a => ((result N U solver coins feasible).flow a : ℝ))).solverWords.length) ∧
    (execution solver coins N (fun a => ((result N U solver coins feasible).flow a : ℝ))).guestEnd
      (ExecutableResidualOutput.inputEnd N (result N U solver coins feasible).flow (firstEnd N U solver coins heap)) +
      outputBound N (fun a => ((result N U solver coins feasible).flow a : ℝ)) +
      (N.recoveryGraph (fun a => ((result N U solver coins feasible).flow a : ℝ))).m + 5 +
      5 * (N.recoveryGraph (fun a => ((result N U solver coins feasible).flow a : ℝ))).n +
      6 * (N.recoveryGraph (fun a => ((result N U solver coins feasible).flow a : ℝ))).m + 1 < 2 ^ w ∧
    labelNodes (N.recoveryGraph (fun a => ((result N U solver coins feasible).flow a : ℝ))).n
      ((execution solver coins N (fun a => ((result N U solver coins feasible).flow a : ℝ))).outputBase
        (ExecutableResidualOutput.inputEnd N (result N U solver coins feasible).flow (firstEnd N U solver coins heap)) +
        (N.recoveryGraph (fun a => ((result N U solver coins feasible).flow a : ℝ))).m) +
      6 * (N.recoveryGraph (fun a => ((result N U solver coins feasible).flow a : ℝ))).m + 1 + queries.length < 2 ^ w
  post args mem returned mem' := returned < 2 ^ w ∧
    mem' (args.getD 7 0) = ExecutableMinCostFlowArray.outputBase solver (N.perturbed U) coins (args.getD 7 0) ∧
    ListAt mem' (mem' (args.getD 7 0))
      (ExecutableOutputFlow.flowValues (N.perturbed U) (result N U solver coins feasible).flow) ∧
    ∃ priceStart, returned = priceStart + queries.length ∧ 0 < priceStart ∧
      ListAt mem' priceStart (ExecutablePriceArray.outputWords M
        (ExecutableResidualPrices.labels N (result N U solver coins feasible).flow solver coins) queries) ∧
      SignedTableAt mem' (mem' (priceStart - 1))
        (ExecutableResidualPrices.labels N (result N U solver coins feasible).flow solver coins) ∧
      ZeroFrom mem' returned ∧ ∀ address < args.getD 7 0, mem' address = mem address
  cost _ _ := (ExecutableMinCostFlowArray.contract solver (N.perturbed U) coins feasible w U).cost [] (fun _ => 0) +
    (ExecutableResidualPrices.contract N (result N U solver coins feasible).flow solver coins w C M queries).cost [] (fun _ => 0) + 80

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module solver b)) (zeroLower : ∀ a, N.lower a = 0)
    (upperBound : ∀ a, (N.upper a).natAbs ≤ U) (C M : ℕ)
    (queries : List (ExecutablePriceArray.Query N.toInstance.n)) :
    MeetsContract w host b (contract N U solver coins feasible w C M queries) := by
  let P := N.perturbed U
  let first := result N U solver coins feasible
  let flow := first.flow
  let raw := fun a => (flow a : ℝ)
  let items := ExecutableActiveGraphLayout.items N flow
  let J := N.recoveryGraph raw
  have firstCall := ExecutableMinCostFlowArray.meetsContract solver P coins feasible (w := w)
    (hasAt_append_left (hasAt_tail installed)) zeroLower U upperBound
  have continuationCall := ExecutableResidualPrices.meetsContract N flow solver coins (w := w)
    (hasAt_append_right (hasAt_tail installed)) zeroLower first.optimal.1 C M queries
  have arcCount : N.toInstance.m = P.toInstance.m := by simp only [FiniteNetwork.toInstance_m]
  have itemsLength : items.length = P.toInstance.m := (ExecutableActiveGraphLayout.items_length N flow).trans arcCount
  have flowsSame : ExecutableActiveArcArray.flowWords items = ExecutableOutputFlow.flowValues P flow := by
    rw [ExecutableActiveGraphLayout.flow_words]
    exact flow_values_perturbed N U flow
  have graphSame := ExecutableActiveGraphLayout.output_words N flow zeroLower first.optimal.1
  have valuesLength : (ExecutableOutputFlow.flowValues P flow).length = P.toInstance.m := ExecutableOutputFlow.flowValues_length P flow
  apply meetsContract_of_runs installed.head
  intro args mem pos hostCoins words pre
  obtain ⟨input, graph, queryArray, heap, rfl, firstPre, graphAt, graphBefore, graphWords,
    queryAt, queryBefore, stored, fits, nWord, budget, trailerSpace, priceSpace⟩ := pre
  let firstStart := ExecutableMinCostFlowArray.outputBase solver P coins heap
  let endFirst := firstStart + P.toInstance.m
  change ListAt mem graph (ExecutableActiveGraph.inputWords N.toInstance.n items) at graphAt
  change graph + (ExecutableActiveGraph.inputWords N.toInstance.n items).length ≤ heap at graphBefore
  change ∀ value ∈ ExecutableActiveGraph.inputWords N.toInstance.n items, value < 2 ^ w at graphWords
  change ExecutableResidualRecovery.Budget N flow solver coins w C (endFirst + J.solverWords.length) at budget
  change ∀ value ∈ [input, P.toInstance.encode.length,
    MinCostFlow.Num.base P.toInstance.limbWidth, graph, queryArray, queries.length, M, heap], value < 2 ^ w at words
  have inputWord : input < 2 ^ w := words input (by simp)
  have inputLengthWord : P.toInstance.encode.length < 2 ^ w := words _ (by simp)
  have inputBaseWord : MinCostFlow.Num.base P.toInstance.limbWidth < 2 ^ w := words _ (by simp)
  have graphWord : graph < 2 ^ w := words graph (by simp)
  have queryArrayWord : queryArray < 2 ^ w := words queryArray (by simp)
  have countWord : queries.length < 2 ^ w := words _ (by simp)
  have MWord : M < 2 ^ w := words M (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  have capacityWord : U < 2 ^ w := by
    obtain ⟨_, _, _, _, _, _, _, _, capacityWord, _, _⟩ := firstPre
    exact capacityWord
  have arcWord : P.toInstance.m < 2 ^ w := by
    rw [← itemsLength]
    exact graphWords _ (by simp [ExecutableActiveGraph.inputWords])
  have graphHeadWord : graph + 1 < 2 ^ w := by
    have length := ExecutableActiveGraph.inputWords_length N.toInstance.n items
    omega
  have heapBeforeFirstStrict : heap < firstStart := by
    change heap < heap + 1 + 2 ^ wordSize solver.wordConstant P.toInstance.encode + (solver.execution P coins).output.length
    exact (Nat.lt_succ_self heap).trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have heapBeforeFirst : heap ≤ firstStart := heapBeforeFirstStrict.le
  have heapBeforeEnd : heap ≤ endFirst := heapBeforeFirst.trans (Nat.le_add_right _ _)
  have endFirstWord : endFirst < 2 ^ w := by
    have bound := budget.inputSpace
    change endFirst + J.solverWords.length + (ExecutableRecoveryRecordBuilder.recordWords N raw).length +
      (inputInstance N raw).encode.length < 2 ^ w at bound
    omega
  have firstStartWord : firstStart < 2 ^ w := by change firstStart + P.toInstance.m < 2 ^ w at endFirstWord; omega
  have valuesFit : ∀ value ∈ ExecutableOutputFlow.flowValues P flow, value < 2 ^ w := by
    intro value member
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp member
    exact (ExecutableOutputFlow.result_toNat_le P first U upperBound (P.arcEquiv.symm e)).trans_lt capacityWord
  have headers := graphAt
  obtain ⟨_, rest⟩ := listAt_cons.mp headers
  obtain ⟨arcsAt, _⟩ := listAt_cons.mp rest
  change mem (graph + 1) = items.length at arcsAt
  rw [itemsLength] at arcsAt
  apply runs_start_le
  unfold body
  refine runs_seq_assign_le (v := P.toInstance.m) (by eval_expr) ?_
  refine runs_seq_call_le firstCall
    (vs := [input, P.toInstance.encode.length, heap, P.toInstance.m, MinCostFlow.Num.base P.toInstance.limbWidth])
    (by eval_expr) (by wram_words) firstPre ?_
  intro firstReturned firstMemory firstPos firstPost
  change firstReturned = endFirst ∧ ListAt firstMemory firstStart (ExecutableOutputFlow.flowValues P flow) ∧
    (∀ address < heap, firstMemory address = mem address) ∧ ZeroFrom firstMemory firstReturned at firstPost
  obtain ⟨firstReturned_eq, firstAt, firstFrame, firstZero⟩ := firstPost
  subst firstReturned
  refine runs_seq_store_le (x := heap) (v := firstStart) (by eval_expr)
    (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, endFirst, firstStartWord]) ?_
  let nextMemory := Function.update firstMemory heap firstStart
  have nextFrame : ∀ address < heap, nextMemory address = mem address := by
    intro address below
    change Function.update firstMemory heap firstStart address = mem address
    rw [Function.update_of_ne (by omega)]
    exact firstFrame address below
  have pointer : nextMemory heap = firstStart := Function.update_self _ _ _
  have nextAt : ListAt nextMemory firstStart (ExecutableOutputFlow.flowValues P flow) :=
    firstAt.update_lt heapBeforeFirstStrict
  have nextZero : ZeroFrom nextMemory endFirst := by
    intro address after
    change endFirst ≤ address at after
    change Function.update firstMemory heap firstStart address = 0
    rw [Function.update_of_ne (by omega)]
    exact firstZero address after
  have graphAt' := graphAt.of_agree_below graphBefore nextFrame
  have queryAt' := queryAt.of_agree_below queryBefore nextFrame
  have flowAt : ListAt nextMemory firstStart (ExecutableActiveArcArray.flowWords items) := by rw [flowsSame]; exact nextAt
  have flowFits : ∀ value ∈ ExecutableActiveArcArray.flowWords items, value < 2 ^ w := by rw [flowsSame]; exact valuesFit
  have stored' : ∀ q ∈ queries, q.StoredBelow nextMemory endFirst := by
    intro q member
    have old := stored q member
    exact ⟨(nextFrame q.rentalCell old.2.2.1).trans old.1,
      (nextFrame q.openingCell old.2.2.2).trans old.2.1,
      old.2.2.1.trans_le heapBeforeEnd, old.2.2.2.trans_le heapBeforeEnd⟩
  have builderPre : (ExecutableActiveGraph.contract w N.toInstance.n items).pre [graph, firstStart, endFirst] nextMemory := by
    refine ⟨graph, firstStart, endFirst, rfl, graphAt', flowAt, by omega, ?_, ?_, nWord, graphWords, flowFits, budget.smallWords⟩
    · rw [itemsLength]
    · rw [graphSame]
      change endFirst + J.solverWords.length < 2 ^ w
      have bound := budget.inputSpace
      change endFirst + J.solverWords.length + (ExecutableRecoveryRecordBuilder.recordWords N raw).length +
        (inputInstance N raw).encode.length < 2 ^ w at bound
      omega
  have continuationPre : (ExecutableResidualPrices.contract N flow solver coins w C M queries).pre
      [graph, firstStart, queryArray, queries.length, M, endFirst] nextMemory := by
    exact ⟨graph, firstStart, queryArray, endFirst, rfl, ⟨⟨builderPre, nextZero, budget⟩, trailerSpace⟩,
      queryAt', by omega, stored', fits, priceSpace⟩
  refine runs_seq_call_le continuationCall
    (vs := [graph, firstStart, queryArray, queries.length, M, endFirst])
    (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, endFirst, firstStartWord])
    (by wram_words) continuationPre ?_
  intro returned finalMemory finalPos continuationPost
  obtain ⟨returnedWord, priceStart, returned_eq, positive, pricesAt, table, fresh, frame⟩ := continuationPost
  change ∀ address < endFirst, finalMemory address = nextMemory address at frame
  have finalPointer : finalMemory heap = firstStart := (frame heap (by omega)).trans pointer
  have finalAt : ListAt finalMemory (finalMemory heap) (ExecutableOutputFlow.flowValues P flow) := by
    rw [finalPointer]
    exact nextAt.of_agree_below (by rw [valuesLength]) frame
  refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
  · refine ⟨returnedWord, finalPointer, finalAt,
      priceStart, returned_eq, positive, pricesAt, table, fresh, ?_⟩
    intro address below
    change address < heap at below
    exact (frame address (by omega)).trans (nextFrame address below)
  · simp only [contract, ExecutableMinCostFlowArray.contract, ExecutableResidualPrices.contract,
      Expr.size_reg, Expr.size_bin, Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil, P, flow, first]
    omega

theorem program_meetsContract (w C M : ℕ) (zeroLower : ∀ a, N.lower a = 0)
    (upperBound : ∀ a, (N.upper a).natAbs ≤ U)
    (queries : List (ExecutablePriceArray.Query N.toInstance.n)) :
    MeetsContract w (program solver) 0 (contract N U solver coins feasible w C M queries) :=
  meetsContract N U solver coins feasible (hasAt_self (module solver 0)) zeroLower upperBound C M queries

end BuyAtBulkTight.Solver.ExecutableTwoCallPrices

#print axioms BuyAtBulkTight.Solver.ExecutableTwoCallPrices.meetsContract
