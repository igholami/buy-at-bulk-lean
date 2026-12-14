import BuyAtBulkTight.Solver.ExecutableSequentialSnapshot
import BuyAtBulkTight.External.WordRAM.CopyWords

set_option autoImplicit false

/-! A complete actual request sweep followed by a linear copy of its
working flow-pointer table. The saved table and the pointed-to raw flows
are retained together, and its pointer is written to a designated cell. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSavedSweep

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableOrderedResponse
open ExecutableSequential ExecutableSequentialLoop ExecutableOrderedResourceArcs

/-- Arguments `[coefficients,n,records,h,M,K,flowTable,savedCell,heap]`. -/
def body (loopCall copyCall : ℕ) : Stmt :=
  .call 9 loopCall [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 8] ;;
  .call 10 copyCall [.reg 6, .reg 9, .reg 3] ;;
  .store (.reg 7) (.reg 9) ;;
  .ret (.bin .add (.reg 9) (.reg 3))

def copyBase (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : ℕ :=
  b + 1 + (ExecutableSequentialLoop.module solver (b + 1)).length

def module (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : List Stmt :=
  body (b + 1) (copyBase solver b) ::
    (ExecutableSequentialLoop.module solver (b + 1) ++ [copyWords])

def program (solver : ExecutableMinCostFlow.Solver) : Program := ⟨module solver 0⟩

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
  (darts rentals : Fin h → ℕ)
local instance savedDecidableEq : DecidableEq (Fin n) := Classical.decEq _
local instance savedDecidableRel (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _
local instance savedPaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

def entries (flowTable : ℕ) : List (Entry h) := schedule darts rentals (fun i => flowTable + i.val)

def contract (B K w guard limit : ℕ) (flowTable : ℕ)
    (x : GridOpening (Fin n) c) (row : Fin n → ℤ) : Contract where
  pre args mem := ∃ coefficient table savedCell heap,
    args = [coefficient, n, table, h, c.denominator, K, flowTable, savedCell, heap] ∧
    (ExecutableSequentialLoop.contract family c solver coins B K w guard limit
      (entries darts rentals flowTable) x row).pre
      [coefficient, n, table, h, c.denominator, K, heap] mem ∧
    flowTable + h ≤ guard ∧ savedCell < guard ∧
    heap + allocations family c solver B (entries darts rentals flowTable) + h ≤ limit
  post args before returned after := ∃ sweepEnd,
    returned = sweepEnd + h ∧ returned < 2 ^ w ∧ args.getD 8 0 ≤ sweepEnd ∧
    sweepEnd ≤ args.getD 8 0 + allocations family c solver B (entries darts rentals flowTable) ∧
    guard ≤ sweepEnd - 3 * n ∧
    ListAt after (sweepEnd - 3 * n)
      (inputWords (family.records c
        (finalState family c solver coins x (entries darts rentals flowTable))
        (finalRow family row (entries darts rentals flowTable)))) ∧
    after (args.getD 7 0) = sweepEnd ∧
    Snapshot family c solver coins x (args.getD 8 0) sweepEnd sweepEnd after ∧ ZeroFrom after returned ∧
    ∀ address < args.getD 8 0, address ≠ args.getD 7 0 →
      (∀ i : Fin h, address ≠ flowTable + i.val) → after address = before address
  cost _ _ := instructionBound family c solver B (entries darts rentals flowTable) + 17 * h + 100

theorem meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (module solver b))
    (B K guard limit flowTable : ℕ) (requests : 0 < h)
    (positive : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (buying : ∀ v, (family.buying v).natAbs ≤ B)
    (rental : ∀ i v, (family.rental i v).natAbs ≤ B)
    (x : GridOpening (Fin n) c) (row : Fin n → ℤ) :
    MeetsContract w host b (contract family c solver coins darts rentals B K w guard limit flowTable x row) := by
  let records := entries darts rentals flowTable
  have count : records.length = h := List.length_ofFn
  have nonempty : records ≠ [] := by intro empty; rw [empty] at count; simp at count; omega
  have loopCall := ExecutableSequentialLoop.meetsContract family c solver coins (w := w)
    (hasAt_append_left (hasAt_tail installed)) B K guard limit positive eta buying rental records x row
  have copyCall := copyWords_meetsContract (w := w) (hasAt_append_right (hasAt_tail installed))
  apply meetsContract_of_runs installed.head
  intro args mem pos hostCoins words pre
  obtain ⟨coefficient, table, savedCell, heap, rfl, loopPre, flowBefore, savedBefore, totalSpace⟩ := pre
  have coefficientWord : coefficient < 2 ^ w := words coefficient (by simp)
  have nWord : n < 2 ^ w := words n (by simp)
  have tableWord : table < 2 ^ w := words table (by simp)
  have hWord : h < 2 ^ w := words h (by simp)
  have MWord : c.denominator < 2 ^ w := words _ (by simp)
  have KWord : K < 2 ^ w := words K (by simp)
  have flowWord : flowTable < 2 ^ w := words flowTable (by simp)
  have savedWord : savedCell < 2 ^ w := words savedCell (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  have facts := loopPre
  obtain ⟨coef, tab, oldHeap, argumentEq, coefficientLower, coefficientBefore, coefficientAt,
    tableLower, tableBefore, tableAt, fresh, space, limitWord, smallWords, data, budgets, different⟩ := facts
  have coefficientEq : coefficient = coef := by simpa using congrArg (fun xs : List ℕ => xs.getD 0 0) argumentEq
  have tableEq : table = tab := by simpa using congrArg (fun xs : List ℕ => xs.getD 2 0) argumentEq
  have heapEq : heap = oldHeap := by simpa using congrArg (fun xs : List ℕ => xs.getD 6 0) argumentEq
  subst coef
  subst tab
  subst oldHeap
  have guardBefore : guard ≤ heap := by omega
  have oneWord : 1 < 2 ^ w := by omega
  apply runs_start_le
  unfold body
  refine runs_seq_call_le loopCall (vs := [coefficient, n, table, h, c.denominator, K, heap])
    (by eval_expr) (by wram_words) loopPre ?_
  intro sweepEnd sweepMemory sweepPos sweepPost
  change heap ≤ sweepEnd ∧ sweepEnd ≤ heap + allocations family c solver B records ∧ sweepEnd < 2 ^ w ∧
    guard ≤ coefficientBase coefficient sweepEnd records n ∧
    coefficientBase coefficient sweepEnd records n + 3 * n ≤ sweepEnd ∧
    ListAt sweepMemory (coefficientBase coefficient sweepEnd records n)
      (inputWords (family.records c (finalState family c solver coins x records) (finalRow family row records))) ∧
    FlowsAt family c solver coins x heap sweepEnd sweepMemory records ∧ ZeroFrom sweepMemory sweepEnd ∧
    (∀ address < heap, (∀ entry ∈ records, address ≠ entry.flowCell) → sweepMemory address = mem address) at sweepPost
  simp only [coefficientBase, if_neg nonempty] at sweepPost
  obtain ⟨sweepLower, sweepUpper, sweepWord, baseLower, baseUpper, coefficientAt, flows, sweepFresh, sweepFrame⟩ := sweepPost
  change heap + allocations family c solver B records + h ≤ limit at totalSpace
  have endWord : sweepEnd + h < 2 ^ w := by omega
  have copyPre : (copyWordsContract w).pre [flowTable, sweepEnd, h] sweepMemory :=
    ⟨flowTable, sweepEnd, h, rfl, oneWord, by omega, endWord.le, Or.inr (by omega)⟩
  refine runs_seq_call_le copyCall (vs := [flowTable, sweepEnd, h])
    (by eval_expr) (by wram_words) copyPre ?_
  intro copied copiedMemory copiedPos copyPost
  obtain ⟨src, dst, len, copyArgs, copiedZero, copiedAt, copyFrame⟩ := copyPost
  have srcEq : flowTable = src := by simpa using congrArg (fun xs : List ℕ => xs.getD 0 0) copyArgs
  have dstEq : sweepEnd = dst := by simpa using congrArg (fun xs : List ℕ => xs.getD 1 0) copyArgs
  have lenEq : h = len := by simpa using congrArg (fun xs : List ℕ => xs.getD 2 0) copyArgs
  subst src
  subst dst
  subst len
  have savedSnapshot : Snapshot family c solver coins x heap sweepEnd sweepEnd copiedMemory :=
    snapshot_of_copy family c solver coins darts rentals x flows copiedAt
      (fun address _ below => copyFrame address (Or.inl below))
  have copiedCoefficients := coefficientAt.of_agree_below (by
    rw [inputWords_length, records_length]
    exact baseUpper) (fun address below => copyFrame address (Or.inl below))
  refine runs_seq_store_le (x := savedCell) (v := sweepEnd) (by eval_expr) (by eval_expr) ?_
  let finalMemory := Function.update copiedMemory savedCell sweepEnd
  have pointer : finalMemory savedCell = sweepEnd := Function.update_self _ _ _
  have afterFrame : ∀ address, heap ≤ address → finalMemory address = copiedMemory address := by
    intro address above
    exact Function.update_of_ne (by omega) _ _
  have retainedSnapshot : Snapshot family c solver coins x heap sweepEnd sweepEnd finalMemory :=
    savedSnapshot.preserve family c solver coins sweepLower (by omega : sweepEnd + h ≤ sweepEnd + h)
      (by omega : sweepEnd ≤ sweepEnd + h) (fun address above _ => afterFrame address above)
  refine runs_ret_le (v := sweepEnd + h) (by eval_expr) ?_ ?_
  · refine ⟨sweepEnd, rfl, endWord, sweepLower, sweepUpper, baseLower, ?_, pointer, retainedSnapshot, ?_, ?_⟩
    · exact copiedCoefficients.update_lt (savedBefore.trans_le baseLower)
    · intro address after
      change sweepEnd + h ≤ address at after
      change finalMemory address = 0
      rw [afterFrame address (by omega), copyFrame address (Or.inr after)]
      exact sweepFresh address (by omega)
    · intro address before exceptSaved exceptFlow
      change address < heap at before
      change address ≠ savedCell at exceptSaved
      change Function.update copiedMemory savedCell sweepEnd address = mem address
      rw [Function.update_of_ne exceptSaved, copyFrame address (Or.inl (by omega))]
      apply sweepFrame address before
      intro entry member
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
      exact exceptFlow i
  · simp only [contract, ExecutableSequentialLoop.contract, copyWordsContract,
      Expr.size_reg, Expr.size_bin, Expr.size_const, argsSize_cons, argsSize_nil, records]
    omega

end BuyAtBulkTight.Solver.ExecutableSavedSweep

#print axioms BuyAtBulkTight.Solver.ExecutableSavedSweep.meetsContract
