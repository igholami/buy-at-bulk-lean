import BuyAtBulkTight.Solver.ExecutableRecordStore

set_option autoImplicit false

/-!
# Constructing price queries for the explicitly numbered split graph

For original vertex `v`, the query contains `2*v`, `2*v+1`, the address of
its retained rental cell, and the address of its retained opening cell.
The retained records have layout `[opening,buying,rental]`. The program
computes all four words and writes the full query array in one linear scan.
-/

namespace BuyAtBulkTight.Solver.ExecutableOrderedQueryRecords

open WordRAM MinCostFlow.Scaling.Machine

def outputWords (start coefficient : ℕ) : ℕ → List ℕ
  | 0 => []
  | count + 1 => [2 * start, 2 * start + 1, coefficient + 2, coefficient] ++
      outputWords (start + 1) (coefficient + 3) count

theorem outputWords_length (start coefficient count : ℕ) :
    (outputWords start coefficient count).length = 4 * count := by
  induction count generalizing start coefficient with
  | zero => rfl
  | succ count induction =>
      simp only [outputWords, List.length_append, List.length_cons, List.length_nil, induction]
      omega

/-- Arguments `[firstVertex, count, coefficientRecords, output]`. -/
def body (self recordCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 1) (.const 0)) (.ret (.reg 3))
    (.assign 4 (.bin .mul (.const 2) (.reg 0)) ;;
     .assign 5 (.bin .add (.reg 4) (.const 1)) ;;
     .call 6 recordCall [.reg 4, .reg 5, .bin .add (.reg 2) (.const 2), .reg 3] ;;
     .store (.reg 6) (.reg 2) ;;
     .call 7 self [.bin .add (.reg 0) (.const 1), .bin .sub (.reg 1) (.const 1),
       .bin .add (.reg 2) (.const 3), .bin .add (.reg 6) (.const 1)] ;;
     .ret (.reg 7))

def module (b : ℕ) : List Stmt := body b (b + 1) :: ExecutableRecordStore.module

def contract (w start count coefficient : ℕ) : Contract where
  pre args _ := ∃ output, args = [start, count, coefficient, output] ∧
    coefficient + 3 * count ≤ output ∧ 2 * (start + count) < 2 ^ w ∧ output + 4 * count < 2 ^ w
  post args mem returned mem' := returned = args.getD 3 0 + 4 * count ∧
    ListAt mem' (args.getD 3 0) (outputWords start coefficient count) ∧
    ∀ address, address < args.getD 3 0 ∨ args.getD 3 0 + 4 * count ≤ address →
      mem' address = mem address
  cost _ _ := 150 * count + 20

theorem meetsContract {w b : ℕ} {host : Program}
    (smallWords : 1 < 2 ^ w) (installed : host.HasAt b (module b)) (start count coefficient : ℕ) :
    MeetsContract w host b (contract w start count coefficient) := by
  induction count generalizing start coefficient with
  | zero =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨output, rfl, _, _, _⟩ := pre
      have outputWord : output < 2 ^ w := words output (by simp)
      apply runs_start_le
      unfold body
      wram_step
      refine runs_ret_le (v := output) (by eval_expr) ?_ ?_
      · exact ⟨rfl, listAt_nil _ _, fun _ _ => rfl⟩
      · simp [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
  | succ count induction =>
      have recordCall := ExecutableRecordStore.meetsContract (w := w) (hasAt_tail installed)
        (2 * start) (2 * start + 1) (coefficient + 2)
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨output, rfl, before, indices, space⟩ := pre
      have coefficientWord : coefficient < 2 ^ w := words coefficient (by simp)
      have outputWord : output < 2 ^ w := words output (by simp)
      have startWord : start < 2 ^ w := words start (by simp)
      have countWord : count + 1 < 2 ^ w := words _ (by simp)
      have tailCountWord : count < 2 ^ w := by omega
      have nextStartWord : start + 1 < 2 ^ w := by omega
      have nextCoefficientWord : coefficient + 3 < 2 ^ w := by omega
      have rentalAddressWord : coefficient + 2 < 2 ^ w := by omega
      have inVertexWord : 2 * start < 2 ^ w := by omega
      have outVertexWord : 2 * start + 1 < 2 ^ w := by omega
      have twoWord : 2 < 2 ^ w := by omega
      have threeWord : 3 < 2 ^ w := by omega
      have recordEndWord : output + 3 < 2 ^ w := by omega
      have nextOutputWord : output + 4 < 2 ^ w := by omega
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_seq_assign_le (v := 2 * start) (by eval_expr) ?_
        refine runs_seq_assign_le (v := 2 * start + 1) (by eval_expr) ?_
        refine runs_seq_call_le recordCall (vs := [2 * start, 2 * start + 1, coefficient + 2, output])
          (by eval_expr) (by wram_words) ⟨output, rfl, recordEndWord⟩ ?_
        intro recordEnd recordMemory recordPos recordPost
        change recordEnd = output + 3 ∧ ListAt recordMemory output [2 * start, 2 * start + 1, coefficient + 2] ∧
          (∀ address, address < output ∨ output + 3 ≤ address → recordMemory address = mem address) at recordPost
        obtain ⟨recordEnd_eq, recordAt, recordFrame⟩ := recordPost
        subst recordEnd
        refine runs_seq_store_le (x := output + 3) (v := coefficient) (by eval_expr) (by eval_expr) ?_
        let nextMemory := Function.update recordMemory (output + 3) coefficient
        have blockAt : ListAt nextMemory output [2 * start, 2 * start + 1, coefficient + 2, coefficient] := by
          change ListAt nextMemory output ([2 * start, 2 * start + 1, coefficient + 2] ++ [coefficient])
          rw [listAt_append]
          exact ⟨recordAt.update_ge le_rfl, listAt_singleton.mpr (Function.update_self _ _ _)⟩
        have blockFrame : ∀ address, address < output ∨ output + 4 ≤ address → nextMemory address = mem address := by
          intro address outside
          change Function.update recordMemory (output + 3) coefficient address = mem address
          rw [Function.update_of_ne (by omega)]
          exact recordFrame address (by omega)
        refine runs_seq_call_le (induction (start + 1) (coefficient + 3))
          (vs := [start + 1, count, coefficient + 3, output + 4])
          (by
            refine evalArgs_cons (by eval_expr) ?_
            refine evalArgs_cons (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, smallWords, tailCountWord]) ?_
            refine evalArgs_cons (by eval_expr) ?_
            refine evalArgs_cons ?_ (evalArgs_nil _ _)
            exact Expr.eval_add (x := output + 3) (y := 1) (by eval_expr) (by eval_expr) (by omega))
          (by wram_words) ⟨output + 4, rfl, by omega, by omega, by omega⟩ ?_
        intro returned finalMemory finalPos post
        change returned = output + 4 + 4 * count ∧
          ListAt finalMemory (output + 4) (outputWords (start + 1) (coefficient + 3) count) ∧
          (∀ address, address < output + 4 ∨ output + 4 + 4 * count ≤ address →
            finalMemory address = nextMemory address) at post
        obtain ⟨returned_eq, tailAt, frame⟩ := post
        have returnedWord : returned < 2 ^ w := by omega
        refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
        · refine ⟨by change returned = output + 4 * (count + 1); omega, ?_, ?_⟩
          · change ListAt finalMemory output
              ([2 * start, 2 * start + 1, coefficient + 2, coefficient] ++
                outputWords (start + 1) (coefficient + 3) count)
            rw [listAt_append]
            exact ⟨blockAt.of_agree_below le_rfl (fun address below => frame address (Or.inl below)), tailAt⟩
          · intro address outside
            change address < output ∨ output + 4 * (count + 1) ≤ address at outside
            exact (frame address (by omega)).trans (blockFrame address (by omega))
        · simp only [contract, ExecutableRecordStore.contract, Expr.size_bin, Expr.size_reg,
            Expr.size_const, argsSize_cons, argsSize_nil]
          omega

end BuyAtBulkTight.Solver.ExecutableOrderedQueryRecords

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedQueryRecords.meetsContract
