import BuyAtBulkTight.Solver.ExecutableMinimumModel

set_option autoImplicit false

/-! A fixed WordRAM minimum scan. Every candidate score is obtained by
calling the actual checked resource/request cost scan in the same memory. -/

namespace BuyAtBulkTight.Solver.ExecutableMinimum

open WordRAM MinCostFlow.Scaling.Machine

def tail (self : ℕ) (best score : Expr) : Stmt :=
  .call 11 self [.bin .add (.reg 0) (.const 1), .bin .sub (.reg 1) (.const 1),
    .bin .add (.reg 2) (.const 1), best, score, .reg 5, .reg 6, .reg 7, .reg 8] ;;
  .ret (.reg 11)

/-- Arguments `[savedTable,count,index,best,score,records,h,n,coefficients]`. -/
def body (self costCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 1) (.const 0)) (.ret (.reg 3))
    (.assign 9 (.load (.reg 0)) ;;
     .call 10 costCall [.reg 9, .reg 5, .reg 6, .const 0, .reg 7, .reg 8, .const 0] ;;
     .cond (.bin .lt (.reg 10) (.reg 4)) (tail self (.reg 2) (.reg 10)) (tail self (.reg 3) (.reg 4)))

def module (b : ℕ) : List Stmt := body b (b + 1) :: ExecutableCostColumns.module (b + 1)
def program : Program := ⟨module 0⟩

def work (requests resources : ℕ) : ℕ := (450 * requests + 250) * resources + 400

def contract (w requests resources index best score : ℕ) (candidates : List Candidate) : Contract where
  pre args mem := ∃ saved records coefficient,
    args = [saved, candidates.length, index, best, score, records, requests, resources, coefficient] ∧
    ListAt mem saved (candidates.map Candidate.table) ∧
    (∀ candidate ∈ candidates, candidate.Stored w requests resources records coefficient mem) ∧
    saved + candidates.length < 2 ^ w ∧ index + candidates.length < 2 ^ w ∧
    records + 6 * requests < 2 ^ w ∧ coefficient + 3 * resources < 2 ^ w ∧ 6 < 2 ^ w
  post _ before returned after := returned = (scan index best score candidates).1 ∧ returned < 2 ^ w ∧ after = before
  cost _ _ := work requests resources * candidates.length + 40

theorem meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (module b))
    (requests resources index best score : ℕ) (candidates : List Candidate) :
    MeetsContract w host b (contract w requests resources index best score candidates) := by
  induction candidates generalizing index best score with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨saved, records, coefficient, rfl, _, _, _, _, _, _, _⟩ := pre
      have bestWord : best < 2 ^ w := words best (by simp)
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_ret_le (v := best) (by eval_expr) ⟨rfl, bestWord, rfl⟩ ?_
        simp [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp at hcond
  | cons candidate candidates induction =>
      have costCall := ExecutableCostColumns.meetsContract (w := w) (hasAt_tail installed)
        requests 0 0 candidate.columns
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨saved, records, coefficient, rfl, tableAt, stored, tableSpace, indexSpace,
        recordSpace, coefficientSpace, smallWords⟩ := pre
      have savedWord : saved < 2 ^ w := words saved (by simp)
      have countWord : candidates.length + 1 < 2 ^ w := words _ (by simp)
      have indexWord : index < 2 ^ w := words index (by simp)
      have bestWord : best < 2 ^ w := words best (by simp)
      have scoreWord : score < 2 ^ w := words score (by simp)
      have recordsWord : records < 2 ^ w := words records (by simp)
      have requestsWord : requests < 2 ^ w := words requests (by simp)
      have resourcesWord : resources < 2 ^ w := words resources (by simp)
      have coefficientWord : coefficient < 2 ^ w := words coefficient (by simp)
      have savedNextWord : saved + 1 < 2 ^ w := by simp only [List.length_cons] at tableSpace; omega
      have indexNextWord : index + 1 < 2 ^ w := by simp only [List.length_cons] at indexSpace; omega
      have tailCountWord : candidates.length < 2 ^ w := by omega
      obtain ⟨columnCount, columnStored, candidateSpace, candidateWord⟩ := stored candidate List.mem_cons_self
      have pointerWord : candidate.table < 2 ^ w := by omega
      obtain ⟨pointerAt, tailAt⟩ := listAt_cons.mp tableAt
      have costPre : (ExecutableCostColumns.contract w requests 0 0 candidate.columns).pre
          [candidate.table, records, requests, 0, resources, coefficient, 0] mem := by
        refine ⟨candidate.table, records, coefficient, by rw [columnCount], columnStored,
          candidateSpace, recordSpace, by simpa only [columnCount, Nat.zero_add] using resourcesWord,
          by simpa only [columnCount] using coefficientSpace, smallWords, ?_⟩
        simpa only [Nat.zero_add, Candidate.value] using candidateWord
      have tailPre (nextBest nextScore : ℕ) :
          (contract w requests resources (index + 1) nextBest nextScore candidates).pre
            [saved + 1, candidates.length, index + 1, nextBest, nextScore, records, requests, resources, coefficient] mem := by
        refine ⟨saved + 1, records, coefficient, rfl, tailAt,
          fun item member => stored item (List.mem_cons_of_mem candidate member), ?_, ?_,
          recordSpace, coefficientSpace, smallWords⟩
        · simp only [List.length_cons] at tableSpace
          omega
        · simp only [List.length_cons] at indexSpace
          omega
      apply runs_start_le
      unfold body
      wram_step
      · simp at hcond
      · refine runs_seq_assign_le (v := candidate.table) (by eval_expr) ?_
        refine runs_seq_call_le costCall
          (vs := [candidate.table, records, requests, 0, resources, coefficient, 0])
          (by eval_expr) (by wram_words) costPre ?_
        intro current costMemory costPos costPost
        obtain ⟨currentEq, memoryEq⟩ := costPost
        subst costMemory
        simp only [Nat.zero_add] at currentEq
        change current = candidate.value at currentEq
        subst current
        wram_step
        · unfold tail
          refine runs_seq_call_le (induction (index + 1) index candidate.value)
            (vs := [saved + 1, candidates.length, index + 1, index, candidate.value,
              records, requests, resources, coefficient])
            (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, show 1 < 2 ^ w by omega, tailCountWord])
            (by wram_words) (tailPre index candidate.value) ?_
          intro returned finalMemory finalPos post
          obtain ⟨returnedEq, returnedWord, memoryEq⟩ := post
          subst finalMemory
          refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
          · refine ⟨?_, returnedWord, rfl⟩
            rw [scan, if_pos hcond]
            exact returnedEq
          · simp only [contract, work, ExecutableCostColumns.contract, columnCount,
              List.length_cons, Nat.mul_add, Nat.mul_one, Expr.size_reg, Expr.size_bin,
              Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil]
            omega
        · unfold tail
          refine runs_seq_call_le (induction (index + 1) best score)
            (vs := [saved + 1, candidates.length, index + 1, best, score,
              records, requests, resources, coefficient])
            (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, show 1 < 2 ^ w by omega, tailCountWord])
            (by wram_words) (tailPre best score) ?_
          intro returned finalMemory finalPos post
          obtain ⟨returnedEq, returnedWord, memoryEq⟩ := post
          subst finalMemory
          refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
          · refine ⟨?_, returnedWord, rfl⟩
            rw [scan, if_neg hcond]
            exact returnedEq
          · simp only [contract, work, ExecutableCostColumns.contract, columnCount,
              List.length_cons, Nat.mul_add, Nat.mul_one, Expr.size_reg, Expr.size_bin,
              Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil]
            omega

end BuyAtBulkTight.Solver.ExecutableMinimum

#print axioms BuyAtBulkTight.Solver.ExecutableMinimum.meetsContract
