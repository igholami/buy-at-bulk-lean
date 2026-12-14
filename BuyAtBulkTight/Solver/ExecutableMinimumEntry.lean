import BuyAtBulkTight.Solver.ExecutableMinimumScan

set_option autoImplicit false

/-! The entry point initializes its incumbent by reading the first saved
candidate and running the cost program. It then performs the checked
strict-improvement scan. No score or winning index is supplied as input. -/

namespace BuyAtBulkTight.Solver.ExecutableMinimumEntry

open WordRAM MinCostFlow.Scaling.Machine ExecutableMinimum

/-- Arguments `[savedTable,count,records,h,n,coefficients]`. -/
def body (scanCall costCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 1) (.const 0)) (.ret (.const 0))
    (.assign 6 (.load (.reg 0)) ;;
     .call 7 costCall [.reg 6, .reg 2, .reg 3, .const 0, .reg 4, .reg 5, .const 0] ;;
     .call 8 scanCall [.bin .add (.reg 0) (.const 1), .bin .sub (.reg 1) (.const 1),
       .const 1, .const 0, .reg 7, .reg 2, .reg 3, .reg 4, .reg 5] ;;
     .ret (.reg 8))

def module (b : ℕ) : List Stmt := body (b + 1) (b + 2) :: ExecutableMinimum.module (b + 1)
def program : Program := ⟨module 0⟩

def contract (w requests resources : ℕ) (candidates : List Candidate) : Contract where
  pre args mem := ∃ saved records coefficient,
    args = [saved, candidates.length, records, requests, resources, coefficient] ∧
    ListAt mem saved (candidates.map Candidate.table) ∧
    (∀ candidate ∈ candidates, candidate.Stored w requests resources records coefficient mem) ∧
    saved + candidates.length < 2 ^ w ∧
    records + 6 * requests < 2 ^ w ∧ coefficient + 3 * resources < 2 ^ w ∧ 6 < 2 ^ w
  post _ before returned after := returned = (selected candidates).1 ∧ returned < 2 ^ w ∧ after = before
  cost _ _ := work requests resources * candidates.length + 100

theorem meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (module b))
    (requests resources : ℕ) (candidates : List Candidate) :
    MeetsContract w host b (contract w requests resources candidates) := by
  cases candidates with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨saved, records, coefficient, rfl, _, _, _, _, _, smallWords⟩ := pre
      have zeroWord : 0 < 2 ^ w := by omega
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_ret_le (v := 0) (by eval_expr) ⟨rfl, zeroWord, rfl⟩ ?_
        simp [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp at hcond
  | cons candidate candidates =>
      have scanInstalled : host.HasAt (b + 1) (ExecutableMinimum.module (b + 1)) := hasAt_tail installed
      have scanCall := ExecutableMinimum.meetsContract (w := w) scanInstalled requests resources 1 0 candidate.value candidates
      have costCall := ExecutableCostColumns.meetsContract (w := w) (hasAt_tail scanInstalled)
        requests 0 0 candidate.columns
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨saved, records, coefficient, rfl, tableAt, stored, tableSpace,
        recordSpace, coefficientSpace, smallWords⟩ := pre
      have savedWord : saved < 2 ^ w := words saved (by simp)
      have countWord : candidates.length + 1 < 2 ^ w := words _ (by simp)
      have recordsWord : records < 2 ^ w := words records (by simp)
      have requestsWord : requests < 2 ^ w := words requests (by simp)
      have resourcesWord : resources < 2 ^ w := words resources (by simp)
      have coefficientWord : coefficient < 2 ^ w := words coefficient (by simp)
      have savedNextWord : saved + 1 < 2 ^ w := by simp only [List.length_cons] at tableSpace; omega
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
      have scanPre : (ExecutableMinimum.contract w requests resources 1 0 candidate.value candidates).pre
          [saved + 1, candidates.length, 1, 0, candidate.value, records, requests, resources, coefficient] mem := by
        refine ⟨saved + 1, records, coefficient, rfl, tailAt,
          fun item member => stored item (List.mem_cons_of_mem candidate member), ?_, ?_,
          recordSpace, coefficientSpace, smallWords⟩
        · simp only [List.length_cons] at tableSpace
          omega
        · omega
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
        refine runs_seq_call_le scanCall
          (vs := [saved + 1, candidates.length, 1, 0, candidate.value, records, requests, resources, coefficient])
          (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, show 1 < 2 ^ w by omega, tailCountWord])
          (by wram_words) scanPre ?_
        intro returned finalMemory finalPos post
        obtain ⟨returnedEq, returnedWord, memoryEq⟩ := post
        subst finalMemory
        refine runs_ret_le (v := returned) (by eval_expr) ⟨returnedEq, returnedWord, rfl⟩ ?_
        simp only [contract, ExecutableMinimum.contract, work, ExecutableCostColumns.contract,
          columnCount, List.length_cons, Nat.mul_add, Nat.mul_one, Expr.size_reg,
          Expr.size_bin, Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil]
        omega

theorem program_meetsContract (w requests resources : ℕ) (candidates : List Candidate) :
    MeetsContract w program 0 (contract w requests resources candidates) :=
  meetsContract (hasAt_self (module 0)) requests resources candidates

end BuyAtBulkTight.Solver.ExecutableMinimumEntry

#print axioms BuyAtBulkTight.Solver.ExecutableMinimumEntry.program_meetsContract
