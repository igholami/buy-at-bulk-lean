import BuyAtBulkTight.Solver.ExecutableOrderedRetained
import BuyAtBulkTight.Solver.ExecutableOrderedOpening

set_option autoImplicit false

/-!
# One actual request followed by its stored-price opening update

The program builds and executes both MCF inputs once, retains their exact
response, and then scans the price array returned by that execution. The
next coefficient triples are appended to the same memory. The postcondition
records the actual intermediate request state and preserves its complete
price array; that state is obtained from the executed call, not selected
independently. The additional allocation and every update instruction are
included in uniform bounds.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableOrderedStep

open WordRAM MinCostFlow.Scaling.Machine Sequential
open ExecutableOrderedResponse ExecutableOrderedSplitLayout ExecutableOrderedStorage

/-- The original arrays plus one natural update's arithmetic and output. -/
def storageBound (constant n d M K B heap : ℕ) : ℕ :=
  ExecutableOrderedStorage.storageBound constant n d M B heap + 3 * n + updateScalar M K B + 1

def hostWidth (constant n d M K B heap : ℕ) : ℕ :=
  Nat.log 2 (storageBound constant n d M K B heap) + 1

theorem storage_fits (constant n d M K B heap : ℕ) :
    storageBound constant n d M K B heap < 2 ^ hostWidth constant n d M K B heap :=
  Nat.lt_pow_succ_log_self (by decide) _

/-- Arguments `[coefficients,n,directedArcs,d,source,target,M,K,heap]`. -/
def body (requestCall updateCall : ℕ) : Stmt :=
  .call 9 requestCall [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6, .reg 8] ;;
  .call 10 updateCall [.reg 0, .bin .sub (.reg 9) (.reg 1), .reg 1, .reg 7, .reg 9] ;;
  .ret (.reg 10)

def updateBase (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : ℕ :=
  b + 1 + (ExecutableOrderedRequest.module solver (b + 1)).length

def module (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : List Stmt :=
  body (b + 1) (updateBase solver b) ::
    (ExecutableOrderedRequest.module solver (b + 1) ++ ExecutableOpeningArray.module (updateBase solver b))

def program (solver : ExecutableMinCostFlow.Solver) : Program := ⟨module solver 0⟩

variable {n d : ℕ} {G : SimpleGraph (Fin n)} (dartOrder : G.Dart ≃ Fin d) (input : Request G)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance : DecidableEq (Fin n) := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _

def Output (B K w heap returned : ℕ) (before after : ℕ → ℕ) : Prop :=
  ∃ requestEnd requestMemory,
    ExecutableOrderedRequest.Output dartOrder input solver coins w heap requestEnd before requestMemory ∧
    ExecutableOrderedRequest.splitEnd n d heap ≤ requestEnd ∧
    requestEnd ≤ finalEnd solver.wordConstant n d input.M B heap ∧
    returned = requestEnd + 3 * n ∧ returned < 2 ^ w ∧
    ListAt after requestEnd (ExecutableOrderedResourceArcs.inputWords (nextRecords dartOrder input solver coins K)) ∧
    ListAt after (requestEnd - n) (List.ofFn (fun v => (price dartOrder input solver coins v).toNat)) ∧
    ZeroFrom after returned ∧
    (∀ address < requestEnd, after address = requestMemory address) ∧
    ∀ address < heap, after address = before address

def contract (B K w : ℕ) : Contract where
  pre args mem := ∃ coefficient directed heap,
    args = [coefficient, n, directed, d, input.source.val, input.target.val, input.M, K, heap] ∧
    ListAt mem coefficient (ExecutableOrderedResourceArcs.inputWords
      (vertexRecords input.M input.opening input.buying input.rental)) ∧ coefficient + 3 * n ≤ heap ∧
    ListAt mem directed (ExecutableOrderedTransitArcs.inputWords (dartRecords G dartOrder)) ∧
    directed + 2 * d ≤ heap ∧ ZeroFrom mem heap ∧
    storageBound solver.wordConstant n d input.M K B heap < 2 ^ w
  post args before returned after := Output dartOrder input solver coins B K w (args.getD 8 0) returned before after
  cost _ _ := instructionBound solver n d input.M B + 700 * n + 200

/-- The same step retains the descriptor and every raw first-flow cell
through its opening update. Its flow equation is read in final memory. -/
def retainedContract (B K w : ℕ) : Contract where
  pre := (contract dartOrder input solver coins B K w).pre
  post args before returned after :=
    (contract dartOrder input solver coins B K w).post args before returned after ∧
    ExecutableOrderedRequest.FirstArrayBelow n d (args.getD 8 0) (returned - 3 * n) after ∧
    ∀ a : SplitArc G,
      (after (ExecutableOrderedRequest.firstArray n d (args.getD 8 0) after +
        (ExecutableSplitNumbering.arcNumber G dartOrder a).val) : ℤ) =
      (decodedFirst dartOrder input solver coins).flow a
  cost := (contract dartOrder input solver coins B K w).cost

/-- The update scan reads the price cells produced by the preceding
request call in the same memory, and uses no newly chosen response. -/
theorem retained_meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (module solver b))
    (B K : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) :
    MeetsContract w host b (retainedContract dartOrder input solver coins B K w) := by
  let entries := updateEntries dartOrder input solver coins
  have entryCount : entries.length = n := List.length_ofFn
  have requestCall := uniform_retained_meetsContract dartOrder input solver coins (w := w)
    (hasAt_append_left (hasAt_tail installed)) B hb ha
  have updateCall := ExecutableOpeningArray.meetsContract (w := w)
    (hasAt_append_right (hasAt_tail installed)) K entries
  apply meetsContract_of_runs installed.head
  intro args mem pos hostCoins words pre
  obtain ⟨coefficient, directed, heap, rfl, coefficientAt, coefficientBefore, directedAt,
    directedBefore, fresh, space⟩ := pre
  have originalSpace : ExecutableOrderedStorage.storageBound solver.wordConstant n d input.M B heap < 2 ^ w := by
    dsimp only [storageBound] at space
    omega
  have updateSpace : updateScalar input.M K B < 2 ^ w := by dsimp only [storageBound] at space; omega
  have requestPre : arraysPre dartOrder input solver B w
      [coefficient, n, directed, d, input.source.val, input.target.val, input.M, heap] mem :=
    ⟨coefficient, directed, heap, rfl, coefficientAt, coefficientBefore, directedAt, directedBefore, fresh, originalSpace⟩
  have coefficientWord : coefficient < 2 ^ w := words coefficient (by simp)
  have directedWord : directed < 2 ^ w := words directed (by simp)
  have nWord : n < 2 ^ w := words n (by simp)
  have dWord : d < 2 ^ w := words d (by simp)
  have sourceWord : input.source.val < 2 ^ w := words _ (by simp)
  have targetWord : input.target.val < 2 ^ w := words _ (by simp)
  have MWord : input.M < 2 ^ w := words _ (by simp)
  have KWord : K < 2 ^ w := words K (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  have smallWords : 3 < 2 ^ w := by dsimp only [updateScalar] at updateSpace; omega
  have entryFits : ∀ entry ∈ entries, entry.Fits w K :=
    update_entries_fit dartOrder input solver coins B K w hb ha updateSpace
  apply runs_start_le
  unfold body
  refine runs_seq_call_le requestCall
    (vs := [coefficient, n, directed, d, input.source.val, input.target.val, input.M, heap])
    (by eval_expr) (by wram_words) requestPre ?_
  intro requestEnd requestMemory requestPos requestPost
  change ExecutableOrderedRequest.Output dartOrder input solver coins w heap requestEnd mem requestMemory ∧
    ExecutableOrderedRequest.splitEnd n d heap ≤ requestEnd ∧
    requestEnd ≤ finalEnd solver.wordConstant n d input.M B heap ∧
    ExecutableOrderedRequest.FirstArrayBelow n d heap requestEnd requestMemory at requestPost
  obtain ⟨requestResult, lower, upper, firstBelow⟩ := requestPost
  have requestResult' := requestResult
  obtain ⟨requestWord, pricePositive, priceAt, labelAt, flowAt, requestFresh, requestFrame⟩ := requestResult'
  have heapBefore : heap ≤ requestEnd := by dsimp only [ExecutableOrderedRequest.splitEnd] at lower; omega
  have countBefore : n ≤ requestEnd := by omega
  have pricePointerWord : requestEnd - n < 2 ^ w := (Nat.sub_le _ _).trans_lt requestWord
  have allocatedSpace : requestEnd + 3 * n < 2 ^ w := by
    have finalBound : finalEnd solver.wordConstant n d input.M B heap ≤
        ExecutableOrderedStorage.storageBound solver.wordConstant n d input.M B heap := by
      dsimp only [ExecutableOrderedStorage.storageBound]
      omega
    dsimp only [storageBound] at space
    omega
  have inputAt : ListAt requestMemory coefficient (ExecutableOpeningArray.inputWords entries) := by
    rw [update_input_words]
    exact coefficientAt.of_agree_below (by
      rw [ExecutableOrderedResourceArcs.inputWords_length, vertexRecords_length]
      exact coefficientBefore) requestFrame
  have pricesAt : ListAt requestMemory (requestEnd - n) (ExecutableOpeningArray.priceWords entries) := by
    rw [update_price_words]
    exact priceAt
  have updatePre : (ExecutableOpeningArray.contract w K entries).pre
      [coefficient, requestEnd - n, n, K, requestEnd] requestMemory := by
    refine ⟨coefficient, requestEnd - n, requestEnd, ?_, inputAt, pricesAt, ?_, ?_, ?_, smallWords, entryFits⟩
    · rw [entryCount]
    · rw [entryCount]; omega
    · rw [entryCount]; omega
    · rw [entryCount]; exact allocatedSpace
  refine runs_seq_call_le updateCall (vs := [coefficient, requestEnd - n, n, K, requestEnd])
    (by eval_expr) (by wram_words) updatePre ?_
  intro returned finalMemory finalPos updatePost
  change returned = requestEnd + 3 * entries.length ∧
    ListAt finalMemory requestEnd (ExecutableOpeningArray.outputWords K entries) ∧
    (∀ address, address < requestEnd ∨ requestEnd + 3 * entries.length ≤ address →
      finalMemory address = requestMemory address) at updatePost
  rw [entryCount] at updatePost
  obtain ⟨returned_eq, updatedAt, updateFrame⟩ := updatePost
  have returnedWord : returned < 2 ^ w := by omega
  have frame : ∀ address < requestEnd, finalMemory address = requestMemory address :=
    fun address below => updateFrame address (Or.inl below)
  have pricesRetained : ListAt finalMemory (requestEnd - n)
      (List.ofFn (fun v => (price dartOrder input solver coins v).toNat)) :=
    priceAt.of_agree_below (by rw [List.length_ofFn]; omega) frame
  have updatedRecords : ListAt finalMemory requestEnd
      (ExecutableOrderedResourceArcs.inputWords (nextRecords dartOrder input solver coins K)) := by
    rwa [update_output_words] at updatedAt
  refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
  · change Output dartOrder input solver coins B K w heap returned mem finalMemory ∧
      ExecutableOrderedRequest.FirstArrayBelow n d heap (returned - 3 * n) finalMemory ∧
      ∀ a : SplitArc G,
        (finalMemory (ExecutableOrderedRequest.firstArray n d heap finalMemory +
          (ExecutableSplitNumbering.arcNumber G dartOrder a).val) : ℤ) =
        (decodedFirst dartOrder input solver coins).flow a
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨requestEnd, requestMemory, requestResult, lower, upper, returned_eq, returnedWord,
        updatedRecords, pricesRetained, ?_, frame, ?_⟩
      · intro address after
        change returned ≤ address at after
        change finalMemory address = 0
        rw [updateFrame address (Or.inr (by omega))]
        exact requestFresh address (by omega)
      · intro address below
        change address < heap at below
        exact (frame address (by omega)).trans (requestFrame address below)
    · have retained := (firstBelow.preserve frame).2
      simpa only [returned_eq, Nat.add_sub_cancel] using retained
    · intro a
      have pointer := (firstBelow.preserve frame).1
      have indexBound := (ExecutableSplitNumbering.arcNumber G dartOrder a).isLt
      have arrayBound := firstBelow.2.2.1
      rw [pointer, frame _ (by omega)]
      exact flowAt a
  · simp only [retainedContract, contract, ExecutableOpeningArray.contract, entryCount, Expr.size_reg,
      Expr.size_bin, argsSize_cons, argsSize_nil]
    omega

theorem meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (module solver b))
    (B K : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) :
    MeetsContract w host b (contract dartOrder input solver coins B K w) := by
  have stronger := retained_meetsContract dartOrder input solver coins (w := w) installed B K hb ha
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ := stronger args mem pos hostCoins words pre
  exact ⟨body, bodyAt, outcome, finalState, cost, run, post.1, bound⟩

theorem program_meetsContract (B K w : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) :
    MeetsContract w (program solver) 0 (contract dartOrder input solver coins B K w) :=
  meetsContract dartOrder input solver coins (hasAt_self (module solver 0)) B K hb ha

end BuyAtBulkTight.Solver.ExecutableOrderedStep

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedStep.meetsContract

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedStep.retained_meetsContract
