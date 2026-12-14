import BuyAtBulkTight.Solver.ExecutableSequentialLoopModel

set_option autoImplicit false

/-! The fixed request-loop program, including rental-row refresh, both
MCF calls, label traversal, masked prices, the integer opening update,
and storage of each actual first-flow pointer. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequentialLoop

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableOrderedResponse
open ExecutableSequential ExecutableOrderedSplitLayout ExecutableOrderedResourceArcs

/-- Arguments `[coefficients,n,requestTable,count,M,K,heap]`. -/
def body (self requestCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 3) (.const 0)) (.ret (.reg 6))
    (.assign 7 (.load (.reg 2)) ;;
     .assign 8 (.load (.bin .add (.reg 2) (.const 1))) ;;
     .assign 9 (.load (.bin .add (.reg 2) (.const 2))) ;;
     .assign 10 (.load (.bin .add (.reg 2) (.const 3))) ;;
     .assign 11 (.load (.bin .add (.reg 2) (.const 4))) ;;
     .assign 12 (.load (.bin .add (.reg 2) (.const 5))) ;;
     .call 13 requestCall [.reg 0, .reg 1, .reg 7, .reg 8, .reg 9, .reg 10,
       .reg 4, .reg 5, .reg 11, .reg 6, .reg 12] ;;
     .call 14 self [.bin .sub (.reg 13) (.bin .mul (.const 3) (.reg 1)), .reg 1,
       .bin .add (.reg 2) (.const 6), .bin .sub (.reg 3) (.const 1), .reg 4, .reg 5, .reg 13] ;;
     .ret (.reg 14))

def module (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : List Stmt :=
  body b (b + 1) :: ExecutableSequentialRequest.module solver (b + 1)

def program (solver : ExecutableMinCostFlow.Solver) : Program := ⟨module solver 0⟩

def coefficientBase (coefficient returned : ℕ) {h : ℕ} (entries : List (Entry h)) (n : ℕ) : ℕ :=
  if entries = [] then coefficient else returned - 3 * n

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance loopDecidableEq : DecidableEq (Fin n) := Classical.decEq _
local instance loopDecidableRel (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _
local instance loopPaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

def contract (B K w guard limit : ℕ) (entries : List (Entry h))
    (x : GridOpening (Fin n) c) (row : Fin n → ℤ) : Contract where
  pre args mem := ∃ coefficient table heap,
    args = [coefficient, n, table, entries.length, c.denominator, K, heap] ∧
    guard ≤ coefficient ∧ coefficient + 3 * n ≤ heap ∧
    ListAt mem coefficient (inputWords (family.records c x row)) ∧
    guard ≤ table ∧ table + 6 * entries.length ≤ heap ∧ ListAt mem table (tableWords family entries) ∧
    ZeroFrom mem heap ∧ heap + allocations family c solver B entries ≤ limit ∧ limit < 2 ^ w ∧ 6 < 2 ^ w ∧
    (∀ entry ∈ entries, entry.DataAt family guard heap mem) ∧
    (∀ entry ∈ entries, ExecutableOrderedStep.storageBound solver.wordConstant n
      (family.dartCount entry.index) c.denominator K B (limit + 3 * n) < 2 ^ w) ∧
    entries.Pairwise (fun entry other => entry.flowCell ≠ other.flowCell)
  post args before returned after :=
    args.getD 6 0 ≤ returned ∧ returned ≤ args.getD 6 0 + allocations family c solver B entries ∧
    returned < 2 ^ w ∧
    guard ≤ coefficientBase (args.getD 0 0) returned entries n ∧
    coefficientBase (args.getD 0 0) returned entries n + 3 * n ≤ returned ∧
    ListAt after (coefficientBase (args.getD 0 0) returned entries n)
      (inputWords (family.records c (finalState family c solver coins x entries) (finalRow family row entries))) ∧
    FlowsAt family c solver coins x (args.getD 6 0) returned after entries ∧ ZeroFrom after returned ∧
    ∀ address < args.getD 6 0, (∀ entry ∈ entries, address ≠ entry.flowCell) → after address = before address
  cost _ _ := instructionBound family c solver B entries

theorem meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (module solver b))
    (B K guard limit : ℕ) (positive : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (buying : ∀ v, (family.buying v).natAbs ≤ B)
    (rental : ∀ i v, (family.rental i v).natAbs ≤ B)
    (entries : List (Entry h)) (x : GridOpening (Fin n) c) (row : Fin n → ℤ) :
    MeetsContract w host b (contract family c solver coins B K w guard limit entries x row) := by
  induction entries generalizing x row with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos hostCoins words pre
      obtain ⟨coefficient, table, heap, rfl, coefficientLower, coefficientBefore, coefficientAt,
        _, _, _, fresh, _, _, _, _, _, _⟩ := pre
      have heapWord : heap < 2 ^ w := words heap (by simp)
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_ret_le (v := heap) (by eval_expr) ?_ ?_
        · exact ⟨le_rfl, by change heap ≤ heap; exact le_rfl, heapWord, coefficientLower, coefficientBefore,
            coefficientAt, trivial, fresh, fun _ _ _ => rfl⟩
        · simp [contract, instructionBound, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp at hcond
  | cons entry entries induction =>
      have requestCall := ExecutableSequentialRequest.meetsContract family c solver coins (w := w)
        (hasAt_tail installed) B K positive eta entry.index x row buying (rental entry.index)
      apply meetsContract_of_runs installed.head
      intro args mem pos hostCoins words pre
      obtain ⟨coefficient, table, heap, rfl, coefficientLower, coefficientBefore, coefficientAt,
        tableLower, tableBefore, tableAt, fresh, totalSpace, limitWord, smallWords, data, budgets, different⟩ := pre
      have coefficientWord : coefficient < 2 ^ w := words coefficient (by simp)
      have nWord : n < 2 ^ w := words n (by simp)
      have tableWord : table < 2 ^ w := words table (by simp)
      have countWord : entries.length + 1 < 2 ^ w := words _ (by simp)
      have MWord : c.denominator < 2 ^ w := words _ (by simp)
      have KWord : K < 2 ^ w := words K (by simp)
      have heapWord : heap < 2 ^ w := words heap (by simp)
      have guardBefore : guard ≤ heap := by omega
      have heapLimit : heap ≤ limit := (Nat.le_add_right _ _).trans totalSpace
      have tripleWord : 3 * n < 2 ^ w := by omega
      have tailCountWord : entries.length < 2 ^ w := by omega
      have tableOneWord : table + 1 < 2 ^ w := by simp only [List.length_cons] at tableBefore; omega
      have tableTwoWord : table + 2 < 2 ^ w := by simp only [List.length_cons] at tableBefore; omega
      have tableThreeWord : table + 3 < 2 ^ w := by simp only [List.length_cons] at tableBefore; omega
      have tableFourWord : table + 4 < 2 ^ w := by simp only [List.length_cons] at tableBefore; omega
      have tableFiveWord : table + 5 < 2 ^ w := by simp only [List.length_cons] at tableBefore; omega
      have tableNextWord : table + 6 < 2 ^ w := by simp only [List.length_cons] at tableBefore; omega
      have headData := data entry List.mem_cons_self
      obtain ⟨dartsLower, dartsBefore, dartsAt, rentalsLower, rentalsBefore, rentalsAt, flowBefore⟩ := headData
      have dartsWord : entry.darts < 2 ^ w := by omega
      have dWord : family.dartCount entry.index < 2 ^ w := by omega
      have rentalsWord : entry.rentals < 2 ^ w := by omega
      have flowCellWord : entry.flowCell < 2 ^ w := by omega
      have sourceWord : (family.source entry.index).val < 2 ^ w := (family.source entry.index).isLt.trans nWord
      have targetWord : (family.target entry.index).val < 2 ^ w := (family.target entry.index).isLt.trans nWord
      have tableParts : ListAt mem table (entry.words family) ∧ ListAt mem (table + 6) (tableWords family entries) :=
        listAt_append.mp tableAt
      have dartsCell := tableParts.1 0 (by simp [Entry.words])
      have countCell := tableParts.1 1 (by simp [Entry.words])
      have sourceCell := tableParts.1 2 (by simp [Entry.words])
      have targetCell := tableParts.1 3 (by simp [Entry.words])
      have rentalCell := tableParts.1 4 (by simp [Entry.words])
      have flowCell := tableParts.1 5 (by simp [Entry.words])
      simp only [Entry.words, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at dartsCell countCell sourceCell targetCell rentalCell flowCell
      have requestPre : (ExecutableSequentialRequest.contract family c solver coins B K w entry.index x row).pre
          [coefficient, n, entry.darts, family.dartCount entry.index, (family.source entry.index).val,
            (family.target entry.index).val, c.denominator, K, entry.rentals, heap, entry.flowCell] mem := by
        refine ⟨coefficient, entry.darts, entry.rentals, heap, entry.flowCell, rfl,
          coefficientAt, coefficientBefore, dartsAt, dartsBefore, rentalsAt, rentalsBefore,
          by omega, fresh, ?_⟩
        exact (stepStorage_mono solver.wordConstant n (family.dartCount entry.index) c.denominator K B
          (Nat.add_le_add_right heapLimit _)).trans_lt (budgets entry List.mem_cons_self)
      obtain ⟨headDifferent, tailDifferent⟩ := List.pairwise_cons.mp different
      apply runs_start_le
      unfold body
      wram_step
      · simp at hcond
      · refine runs_seq_assign_le (v := entry.darts) (by eval_expr) ?_
        refine runs_seq_assign_le (v := family.dartCount entry.index) (by eval_expr) ?_
        refine runs_seq_assign_le (v := (family.source entry.index).val) (by eval_expr) ?_
        refine runs_seq_assign_le (v := (family.target entry.index).val) (by eval_expr) ?_
        refine runs_seq_assign_le (v := entry.rentals) (by eval_expr) ?_
        refine runs_seq_assign_le (v := entry.flowCell) (by eval_expr) ?_
        refine runs_seq_call_le requestCall
          (vs := [coefficient, n, entry.darts, family.dartCount entry.index, (family.source entry.index).val,
            (family.target entry.index).val, c.denominator, K, entry.rentals, heap, entry.flowCell])
          (by eval_expr) (by wram_words) requestPre ?_
        intro updated updateMemory updatePos updatePost
        change ExecutableSequentialRequest.Output family c solver coins B K w entry.index x
          heap entry.flowCell updated mem updateMemory at updatePost
        obtain ⟨updatedWord, updatedLower, updatedUpper, updatedAt, flowLower, flowUpper, flowRead,
          updatedFresh, updateFrame⟩ := updatePost
        rw [request_allocation family c solver B entry heap] at updatedUpper
        have growth : heap ≤ updated := by omega
        have coefficientNextWord : updated - 3 * n < 2 ^ w := (Nat.sub_le _ _).trans_lt updatedWord
        have immutableFrame : ∀ address, guard ≤ address → address < heap → updateMemory address = mem address := by
          intro address above below
          exact updateFrame address below (by omega)
        have tableTail : ListAt updateMemory (table + 6) (tableWords family entries) := by
          intro k within
          rw [immutableFrame _ (by omega) (by
            rw [tableWords_length] at within
            simp only [List.length_cons] at tableBefore
            omega)]
          exact tableParts.2 k within
        have tailData : ∀ other ∈ entries, other.DataAt family guard updated updateMemory := by
          intro other member
          exact (data other (List.mem_cons_of_mem entry member)).preserve family growth immutableFrame
        have tailSpace : updated + allocations family c solver B entries ≤ limit := by
          simp only [allocations, List.map_cons, List.sum_cons] at totalSpace
          change heap + (allocation family c solver B entry + allocations family c solver B entries) ≤ limit at totalSpace
          omega
        have tailPre : (contract family c solver coins B K w guard limit entries
            (nextState family c solver coins entry x) (family.rental entry.index)).pre
            [updated - 3 * n, n, table + 6, entries.length, c.denominator, K, updated] updateMemory := by
          refine ⟨updated - 3 * n, table + 6, updated, rfl, by omega, by omega, updatedAt,
            by omega, ?_, tableTail, updatedFresh, tailSpace, limitWord, smallWords, tailData,
            fun other member => budgets other (List.mem_cons_of_mem entry member), tailDifferent⟩
          simp only [List.length_cons] at tableBefore
          omega
        refine runs_seq_call_le (induction (nextState family c solver coins entry x) (family.rental entry.index))
          (vs := [updated - 3 * n, n, table + 6, entries.length, c.denominator, K, updated])
          (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, show 1 < 2 ^ w by omega, tailCountWord])
          (by wram_words) tailPre ?_
        intro returned finalMemory finalPos tailPost
        change updated ≤ returned ∧ returned ≤ updated + allocations family c solver B entries ∧ returned < 2 ^ w ∧
          guard ≤ coefficientBase (updated - 3 * n) returned entries n ∧
          coefficientBase (updated - 3 * n) returned entries n + 3 * n ≤ returned ∧
          ListAt finalMemory (coefficientBase (updated - 3 * n) returned entries n)
            (inputWords (family.records c
              (finalState family c solver coins (nextState family c solver coins entry x) entries)
              (finalRow family (family.rental entry.index) entries))) ∧
          FlowsAt family c solver coins (nextState family c solver coins entry x) updated returned finalMemory entries ∧
          ZeroFrom finalMemory returned ∧
          (∀ address < updated, (∀ other ∈ entries, address ≠ other.flowCell) → finalMemory address = updateMemory address) at tailPost
        obtain ⟨returnedLower, returnedUpper, returnedWord, baseLower, baseUpper, finalAt, finalFlows, finalFresh, tailFrame⟩ := tailPost
        have finalBase : coefficientBase (updated - 3 * n) returned entries n = returned - 3 * n := by
          cases entries with
          | nil =>
              have zero : allocations family c solver B [] = 0 := rfl
              rw [zero] at returnedUpper
              have same : returned = updated := by omega
              simp only [coefficientBase, ↓reduceIte, same]
          | cons other others => simp only [coefficientBase, List.cons_ne_nil, ↓reduceIte]
        rw [finalBase] at baseLower baseUpper finalAt
        have headFlow : FlowAt family c solver coins entry x heap updated updateMemory :=
          ⟨by omega, by omega, flowRead⟩
        have preservedHead : FlowAt family c solver coins entry x heap updated finalMemory := by
          apply headFlow.preserve family c solver coins
          · exact tailFrame entry.flowCell (by omega) headDifferent
          · intro address above below
            apply tailFrame address below
            intro other member
            have otherFlow := (data other (List.mem_cons_of_mem entry member)).2.2.2.2.2.2
            omega
        refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
        · change heap ≤ returned ∧ returned ≤ heap + allocations family c solver B (entry :: entries) ∧
            returned < 2 ^ w ∧ guard ≤ returned - 3 * n ∧ returned - 3 * n + 3 * n ≤ returned ∧
            ListAt finalMemory (returned - 3 * n)
              (inputWords (family.records c (finalState family c solver coins x (entry :: entries))
                (finalRow family row (entry :: entries)))) ∧
            FlowsAt family c solver coins x heap returned finalMemory (entry :: entries) ∧
            ZeroFrom finalMemory returned ∧
            ∀ address < heap, (∀ other ∈ entry :: entries, address ≠ other.flowCell) → finalMemory address = mem address
          refine ⟨growth.trans returnedLower, ?_, returnedWord, baseLower, baseUpper, finalAt,
            ?_, finalFresh, ?_⟩
          · change returned ≤ heap + (allocation family c solver B entry + allocations family c solver B entries)
            omega
          · exact ⟨⟨preservedHead.1, preservedHead.2.1.trans returnedLower, preservedHead.2.2⟩,
              finalFlows.weaken family c solver coins growth le_rfl⟩
          · intro address before except
            exact (tailFrame address (by omega)
              (fun other member => except other (List.mem_cons_of_mem entry member))).trans
                (updateFrame address before (except entry List.mem_cons_self))
        · simp only [contract, instructionBound, ExecutableSequentialRequest.contract, Expr.size_reg,
            Expr.size_bin, Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil]
          omega

end BuyAtBulkTight.Solver.ExecutableSequentialLoop

#print axioms BuyAtBulkTight.Solver.ExecutableSequentialLoop.meetsContract
