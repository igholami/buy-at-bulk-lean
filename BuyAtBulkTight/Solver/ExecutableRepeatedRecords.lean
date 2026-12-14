import BuyAtBulkTight.Solver.ExecutableRecordStore

set_option autoImplicit false

/-!
# Counted construction of a repeated fixed record block

The auxiliary graph's old-vertex demands are the concrete integer minus
one. This loop writes one three-word record per vertex; it does not assume
that a replicated list has already been placed in memory.
-/

namespace BuyAtBulkTight.Solver.ExecutableRepeatedRecords

open WordRAM MinCostFlow.Scaling.Machine

def outputWords (count first second third : ℕ) : List ℕ :=
  (List.replicate count [first, second, third]).flatten

theorem outputWords_length (count first second third : ℕ) :
    (outputWords count first second third).length = 3 * count := by
  induction count with
  | zero => rfl
  | succ count induction =>
      simp only [outputWords, List.replicate_succ, List.flatten_cons, List.length_append,
        List.length_cons, List.length_nil] at *
      omega

/-- Arguments `[count, first, second, third, output]`. -/
def body (self storeRecord : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 0) (.const 0)) (.ret (.reg 4))
    (.call 5 storeRecord [.reg 1, .reg 2, .reg 3, .reg 4] ;;
     .call 6 self [.bin .sub (.reg 0) (.const 1), .reg 1, .reg 2, .reg 3, .reg 5] ;;
     .ret (.reg 6))

def module (b : ℕ) : List Stmt := body b (b + 1) :: ExecutableRecordStore.module

def contract (w count first second third : ℕ) : Contract where
  pre args _ := ∃ output, args = [count, first, second, third, output] ∧ output + 3 * count < 2 ^ w
  post args mem returned mem' :=
    returned = args.getD 4 0 + 3 * count ∧ ListAt mem' (args.getD 4 0) (outputWords count first second third) ∧
    ∀ address, address < args.getD 4 0 ∨ args.getD 4 0 + 3 * count ≤ address →
      mem' address = mem address
  cost _ _ := 80 * count + 10

theorem meetsContract {w b : ℕ} {host : Program}
    (smallWords : 1 < 2 ^ w) (installed : host.HasAt b (module b))
    (count first second third : ℕ) :
    MeetsContract w host b (contract w count first second third) := by
  have recordCall := ExecutableRecordStore.meetsContract (w := w) (hasAt_tail installed) first second third
  induction count with
  | zero =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨output, rfl, space⟩ := pre
      have outputWord : output < 2 ^ w := words output (by simp)
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_ret_le (v := output) (by eval_expr) ?_ ?_
        · exact ⟨rfl, listAt_nil _ _, fun _ _ => rfl⟩
        · simp [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
  | succ count induction =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨output, rfl, space⟩ := pre
      have firstWord : first < 2 ^ w := words first (by simp)
      have secondWord : second < 2 ^ w := words second (by simp)
      have thirdWord : third < 2 ^ w := words third (by simp)
      have outputWord : output < 2 ^ w := words output (by simp)
      have countWord : count < 2 ^ w := by have := words (count + 1) (by simp); omega
      have nextWord : output + 3 < 2 ^ w := by omega
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_seq_call_le recordCall (vs := [first, second, third, output])
          (by eval_expr) (by wram_words) ⟨output, rfl, nextWord⟩ ?_
        intro next recordMemory recordPos recordPost
        change next = output + 3 ∧ ListAt recordMemory output [first, second, third] ∧
          (∀ address, address < output ∨ output + 3 ≤ address → recordMemory address = mem address) at recordPost
        obtain ⟨next_eq, recordAt, recordFrame⟩ := recordPost
        subst next
        refine runs_seq_call_le induction (vs := [count, first, second, third, output + 3])
          (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, smallWords, countWord])
          (by wram_words) ⟨output + 3, rfl, by omega⟩ ?_
        intro returned finalMemory finalPos post
        change returned = output + 3 + 3 * count ∧
          ListAt finalMemory (output + 3) (outputWords count first second third) ∧
          (∀ address, address < output + 3 ∨ output + 3 + 3 * count ≤ address →
            finalMemory address = recordMemory address) at post
        obtain ⟨returned_eq, tailAt, frame⟩ := post
        have returnedWord : returned < 2 ^ w := by omega
        refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
        · change returned = output + 3 * (count + 1) ∧
            ListAt finalMemory output (outputWords (count + 1) first second third) ∧
            ∀ address, address < output ∨ output + 3 * (count + 1) ≤ address → finalMemory address = mem address
          refine ⟨by omega, ?_, ?_⟩
          · change ListAt finalMemory output ([first, second, third] ++ outputWords count first second third)
            rw [listAt_append]
            exact ⟨recordAt.of_agree_below le_rfl
              (fun address below => frame address (Or.inl below)), tailAt⟩
          · intro address outside
            exact (frame address (by omega)).trans (recordFrame address (by omega))
        · simp only [contract, ExecutableRecordStore.contract, Expr.size_bin, Expr.size_reg,
            Expr.size_const, argsSize_cons, argsSize_nil]
          omega

end BuyAtBulkTight.Solver.ExecutableRepeatedRecords

#print axioms BuyAtBulkTight.Solver.ExecutableRepeatedRecords.meetsContract
