import BuyAtBulkTight.Solver.ExecutableSequentialArrays
import BuyAtBulkTight.Solver.ExecutableOrderedStepEntry

set_option autoImplicit false

/-!
# The physical body of one outer-loop request

The program refreshes the rental row, executes the two-call request and
opening update, and stores the observable first-flow pointer in the
request's designated table cell. All three stages use the same memory.
The semantic path witness remains proof-side; the output table contains
the compact raw arc array actually returned by the first call.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequentialRequest

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableOrderedResponse
open ExecutableSequential ExecutableOrderedSplitLayout ExecutableOrderedResourceArcs

/-- Arguments `[coefficients,n,darts,d,source,target,M,K,rentals,heap,flowCell]`. -/
def body (refreshCall stepCall : ℕ) : Stmt :=
  .call 11 refreshCall [.reg 0, .reg 8, .reg 1, .reg 9] ;;
  .call 12 stepCall [.reg 9, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6, .reg 7, .reg 11] ;;
  .assign 13 (.bin .add (.bin .add (.bin .add (.reg 11) (.const 2))
    (.bin .mul (.const 14) (.reg 1))) (.bin .mul (.const 5) (.reg 3))) ;;
  .assign 14 (.load (.reg 13)) ;;
  .assign 15 (.load (.bin .add (.reg 13) (.const 1))) ;;
  .assign 16 (.load (.bin .add (.reg 14) (.reg 15))) ;;
  .store (.reg 10) (.reg 16) ;;
  .ret (.reg 12)

def stepBase (b : ℕ) : ℕ := b + 1 + (ExecutableRentalRefresh.module (b + 1)).length

def module (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : List Stmt :=
  body (b + 1) (stepBase b) ::
    (ExecutableRentalRefresh.module (b + 1) ++ ExecutableOrderedStep.module solver (stepBase b))

def program (solver : ExecutableMinCostFlow.Solver) : Program := ⟨module solver 0⟩

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance requestDecidableEq : DecidableEq (Fin n) := Classical.decEq _
local instance requestDecidableRel (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _
local instance requestPaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

def Output (B K w : ℕ) (i : Fin h) (x : GridOpening (Fin n) c)
    (heap flowCell returned : ℕ) (before after : ℕ → ℕ) : Prop :=
  returned < 2 ^ w ∧ heap + 3 * n ≤ returned ∧
  returned ≤ ExecutableOrderedStorage.finalEnd solver.wordConstant n (family.dartCount i)
    c.denominator B (heap + 3 * n) + 3 * n ∧
  ListAt after (returned - 3 * n)
    (inputWords (family.records c
      (family.system.nextOpening c (family.oracle c.denominator c.positive solver coins) i x)
      (family.rental i))) ∧
  heap + 3 * n ≤ after flowCell ∧ after flowCell + (2 * n + family.dartCount i) ≤ returned - 3 * n ∧
  (∀ a : SplitArc (family.graphs i),
    (after (after flowCell + (ExecutableSplitNumbering.arcNumber (family.graphs i) (family.dartOrder i) a).val) : ℤ) =
      (decodedFirst (family.dartOrder i) (family.gridRequest c i x) solver coins).flow a) ∧
  ZeroFrom after returned ∧
  ∀ address < heap, address ≠ flowCell → after address = before address

def contract (B K w : ℕ) (i : Fin h) (x : GridOpening (Fin n) c) (row : Fin n → ℤ) : Contract where
  pre args mem := ∃ coefficient directed rentals heap flowCell,
    args = [coefficient, n, directed, family.dartCount i, (family.source i).val, (family.target i).val,
      c.denominator, K, rentals, heap, flowCell] ∧
    ListAt mem coefficient (inputWords (family.records c x row)) ∧ coefficient + 3 * n ≤ heap ∧
    ListAt mem directed (ExecutableOrderedTransitArcs.inputWords (dartRecords (family.graphs i) (family.dartOrder i))) ∧
    directed + 2 * family.dartCount i ≤ heap ∧
    ListAt mem rentals (List.ofFn (fun v => (family.rental i v).toNat)) ∧ rentals + n ≤ heap ∧
    flowCell < heap ∧ ZeroFrom mem heap ∧
    ExecutableOrderedStep.storageBound solver.wordConstant n (family.dartCount i) c.denominator K B
      (heap + 3 * n) < 2 ^ w
  post args before returned after := Output family c solver coins B K w i x
    (args.getD 9 0) (args.getD 10 0) returned before after
  cost _ _ := ExecutableOrderedStorage.instructionBound solver n (family.dartCount i) c.denominator B +
    950 * n + 600

theorem meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (module solver b))
    (B K : ℕ) (positive : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (i : Fin h) (x : GridOpening (Fin n) c) (row : Fin n → ℤ)
    (buying : ∀ v, (family.buying v).natAbs ≤ B)
    (rental : ∀ v, (family.rental i v).natAbs ≤ B) :
    MeetsContract w host b (contract family c solver coins B K w i x row) := by
  let input := family.gridRequest c i x
  let order := family.dartOrder i
  let entries := family.refreshEntries c x row i
  have count : entries.length = n := List.length_ofFn
  have refreshCall := ExecutableRentalRefresh.meetsContract (w := w)
    (hasAt_append_left (hasAt_tail installed)) entries
  have stepCall := ExecutableOrderedStep.retained_meetsContract order input solver coins (w := w)
    (hasAt_append_right (hasAt_tail installed)) B K buying rental
  apply meetsContract_of_runs installed.head
  intro args mem pos hostCoins words pre
  obtain ⟨coefficient, directed, rentals, heap, flowCell, rfl, coefficientAt, coefficientBefore,
    directedAt, directedBefore, rentalsAt, rentalsBefore, flowBefore, fresh, space⟩ := pre
  have coefficientWord : coefficient < 2 ^ w := words coefficient (by simp)
  have nWord : n < 2 ^ w := words n (by simp)
  have directedWord : directed < 2 ^ w := words directed (by simp)
  have dWord : family.dartCount i < 2 ^ w := words _ (by simp)
  have sourceWord : (family.source i).val < 2 ^ w := words _ (by simp)
  have targetWord : (family.target i).val < 2 ^ w := words _ (by simp)
  have MWord : c.denominator < 2 ^ w := words _ (by simp)
  have KWord : K < 2 ^ w := words K (by simp)
  have rentalsWord : rentals < 2 ^ w := words rentals (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  have flowCellWord : flowCell < 2 ^ w := words flowCell (by simp)
  have updateSpace : updateScalar c.denominator K B < 2 ^ w := by
    dsimp only [ExecutableOrderedStep.storageBound] at space
    omega
  have refreshSpace : heap + 3 * n < 2 ^ w := by
    have lower := ExecutableOrderedStorage.heap_le_storage solver.wordConstant n (family.dartCount i)
      c.denominator B (heap + 3 * n)
    dsimp only [ExecutableOrderedStep.storageBound] at space
    omega
  have smallWords : 3 < 2 ^ w := by dsimp only [updateScalar] at updateSpace; omega
  have refreshFits := refresh_fits family c x row i B w buying rental
    (by dsimp only [updateScalar] at updateSpace; omega)
  have refreshPre : (ExecutableRentalRefresh.contract w entries).pre [coefficient, rentals, n, heap] mem := by
    refine ⟨coefficient, rentals, heap, by rw [count], ?_, ?_, ?_, ?_, ?_, smallWords, refreshFits⟩
    · rw [refresh_input]; exact coefficientAt
    · rw [refresh_row]; exact rentalsAt
    · rw [count]; exact coefficientBefore
    · rw [count]; exact rentalsBefore
    · rw [count]; exact refreshSpace
  apply runs_start_le
  unfold body
  refine runs_seq_call_le refreshCall (vs := [coefficient, rentals, n, heap])
    (by eval_expr) (by wram_words) refreshPre ?_
  intro refreshed refreshMemory refreshPos refreshPost
  change refreshed = heap + 3 * entries.length ∧
    ListAt refreshMemory heap (ExecutableRentalRefresh.outputWords entries) ∧
    (∀ address, address < heap ∨ heap + 3 * entries.length ≤ address → refreshMemory address = mem address) at refreshPost
  rw [count] at refreshPost
  obtain ⟨rfl, refreshedAt, refreshFrame⟩ := refreshPost
  have refreshFresh : ZeroFrom refreshMemory (heap + 3 * n) := by
    intro address after
    rw [refreshFrame address (Or.inr after)]
    exact fresh address (by omega)
  have stepPre : (ExecutableOrderedStep.contract order input solver coins B K w).pre
      [heap, n, directed, family.dartCount i, (family.source i).val, (family.target i).val,
        c.denominator, K, heap + 3 * n] refreshMemory := by
    refine ⟨heap, directed, heap + 3 * n, rfl, ?_, by omega, ?_, by omega, refreshFresh, space⟩
    · rw [refresh_output] at refreshedAt
      exact refreshedAt
    · exact directedAt.of_agree_below (by
        rw [ExecutableOrderedTransitArcs.inputWords_length, dartRecords_length]; exact directedBefore)
        (fun address below => refreshFrame address (Or.inl below))
  refine runs_seq_call_le stepCall
    (vs := [heap, n, directed, family.dartCount i, (family.source i).val, (family.target i).val,
      c.denominator, K, heap + 3 * n]) (by eval_expr) (by wram_words) stepPre ?_
  intro returned stepMemory stepPos stepPost
  obtain ⟨stepPost, firstBelow, flowRead⟩ := stepPost
  change ExecutableOrderedRequest.FirstArrayBelow n (family.dartCount i) (heap + 3 * n)
    (returned - 3 * n) stepMemory at firstBelow
  change ∀ a : SplitArc (family.graphs i),
    (stepMemory (ExecutableOrderedRequest.firstArray n (family.dartCount i) (heap + 3 * n) stepMemory +
      (ExecutableSplitNumbering.arcNumber (family.graphs i) order a).val) : ℤ) =
      (decodedFirst order input solver coins).flow a at flowRead
  change ExecutableOrderedStep.Output order input solver coins B K w (heap + 3 * n)
    returned refreshMemory stepMemory at stepPost
  obtain ⟨requestEnd, requestMemory, requestOutput, requestLower, requestUpper, returnedEq, returnedWord,
    coefficientsAt, pricesAt, stepFresh, updateFrame, stepFrame⟩ := stepPost
  change requestEnd ≤ ExecutableOrderedStorage.finalEnd solver.wordConstant n (family.dartCount i)
    c.denominator B (heap + 3 * n) at requestUpper
  have heapBefore : heap + 3 * n ≤ requestEnd := by
    dsimp only [ExecutableOrderedRequest.splitEnd] at requestLower
    omega
  have nextAt : ListAt stepMemory (returned - 3 * n)
      (inputWords (family.records c
        (family.system.nextOpening c (family.oracle c.denominator c.positive solver coins) i x)
        (family.rental i))) := by
    rw [next_records family c solver coins positive eta i x] at coefficientsAt
    simpa only [returnedEq, Nat.add_sub_cancel] using coefficientsAt
  let D := ExecutableOrderedRequest.splitEnd n (family.dartCount i) (heap + 3 * n)
  let F := ExecutableOrderedRequest.firstArray n (family.dartCount i) (heap + 3 * n) stepMemory
  have descriptorWord : D < 2 ^ w := by have bound := firstBelow.1; omega
  have descriptorOneWord : D + 1 < 2 ^ w := by have bound := firstBelow.1; omega
  have inputWord : stepMemory D < 2 ^ w := by have bound := firstBelow.2.1; change stepMemory D + stepMemory (D + 1) < returned - 3 * n at bound; omega
  have lengthWord : stepMemory (D + 1) < 2 ^ w := by have bound := firstBelow.2.1; change stepMemory D + stepMemory (D + 1) < returned - 3 * n at bound; omega
  have inputEndWord : stepMemory D + stepMemory (D + 1) < 2 ^ w := by
    have bound := firstBelow.2.1
    change stepMemory D + stepMemory (D + 1) < returned - 3 * n at bound
    omega
  have arrayWord : F < 2 ^ w := by have bound := firstBelow.2.2.1; omega
  have arrayLower : heap + 3 * n ≤ F := firstBelow.2.2.2
  have twoWord : 2 < 2 ^ w := by omega
  have fourteenWord : 14 < 2 ^ w := by
    have nonempty := (family.source i).isLt
    dsimp only [D, ExecutableOrderedRequest.splitEnd] at descriptorWord
    omega
  have fiveWord : 5 < 2 ^ w := by omega
  have fourteenNWord : 14 * n < 2 ^ w := by
    dsimp only [D, ExecutableOrderedRequest.splitEnd] at descriptorWord
    omega
  have fiveDWord : 5 * family.dartCount i < 2 ^ w := by
    dsimp only [D, ExecutableOrderedRequest.splitEnd] at descriptorWord
    omega
  have baseWord : heap + 3 * n + 2 < 2 ^ w := by
    dsimp only [D, ExecutableOrderedRequest.splitEnd] at descriptorWord
    omega
  have prefixWord : heap + 3 * n + 2 + 14 * n < 2 ^ w := by
    dsimp only [D, ExecutableOrderedRequest.splitEnd] at descriptorWord
    omega
  refine runs_seq_assign_le (v := D) (by change _ = some (heap + 3 * n + 2 + 14 * n + 5 * family.dartCount i); eval_expr) ?_
  refine runs_seq_assign_le (v := stepMemory D) (by eval_expr) ?_
  refine runs_seq_assign_le (v := stepMemory (D + 1)) (by eval_expr) ?_
  refine runs_seq_assign_le (v := F) (by change _ = some (stepMemory (stepMemory D + stepMemory (D + 1))); eval_expr) ?_
  refine runs_seq_store_le (x := flowCell) (v := F) (by eval_expr) (by eval_expr) ?_
  let finalMemory := Function.update stepMemory flowCell F
  have tableCell : finalMemory flowCell = F := Function.update_self _ _ _
  have arrayFrame : ∀ address, heap ≤ address → finalMemory address = stepMemory address := by
    intro address after
    exact Function.update_of_ne (by omega) _ _
  refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
  · change Output family c solver coins B K w i x heap flowCell returned mem finalMemory
    refine ⟨returnedWord, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact nextAt.update_lt (by omega)
    · rw [tableCell]; exact arrayLower
    · rw [tableCell]; exact firstBelow.2.2.1
    · intro a
      rw [tableCell, arrayFrame _ (by omega)]
      exact flowRead a
    · intro address after
      rw [arrayFrame address (by omega)]
      exact stepFresh address after
    · intro address before different
      change address < heap at before
      change Function.update stepMemory flowCell F address = mem address
      rw [Function.update_of_ne different]
      exact (stepFrame address (by omega)).trans (refreshFrame address (Or.inl before))
  · simp only [contract, ExecutableRentalRefresh.contract, ExecutableOrderedStep.retainedContract,
      ExecutableOrderedStep.contract, count, Expr.size_reg, Expr.size_bin, Expr.size_load, Expr.size_const,
      argsSize_cons, argsSize_nil, input, Family.gridRequest, Family.request]
    omega

end BuyAtBulkTight.Solver.ExecutableSequentialRequest

#print axioms BuyAtBulkTight.Solver.ExecutableSequentialRequest.meetsContract
