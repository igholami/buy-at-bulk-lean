import BuyAtBulkTight.Solver.ExecutableRecordStore

set_option autoImplicit false

/-!
# Constructing the first request's source and sink demand records

The fixed loop visits consecutive numbered vertices and writes the
canonical three-word integer record: `M` at the source, `-M` at the sink,
and zero elsewhere. The source test has priority, matching the demand
definition even when the two supplied indices coincide. In the actual
split network their indices are distinct.
-/

namespace BuyAtBulkTight.Solver.ExecutableSTDemandRecords

open WordRAM MinCostFlow.Scaling.Machine ExecutableInputLayout

def demand (source target M vertex : ℕ) : ℤ :=
  if vertex = source then M else if vertex = target then -(M : ℤ) else 0

def sourceBit (source vertex : ℕ) : ℕ := if vertex = source then 1 else 0
def targetBit (target vertex : ℕ) : ℕ := if vertex = target then 1 else 0
def sign (source target vertex : ℕ) : ℕ := (1 - sourceBit source vertex) * targetBit target vertex
def magnitude (source target M vertex : ℕ) : ℕ :=
  (sourceBit source vertex + sign source target vertex) * M

theorem entry_words (source target M vertex : ℕ) (positive : 0 < M) :
    (Token.integer (demand source target M vertex)).words =
      [1, sign source target vertex, magnitude source target M vertex] := by
  have positiveInt : (0 : ℤ) < M := by exact_mod_cast positive
  have negative : -(M : ℤ) < 0 := by omega
  by_cases hs : vertex = source <;> by_cases ht : vertex = target <;>
    simp_all [Token.words, demand, sign, magnitude, sourceBit, targetBit]

def outputWords (source target M start count : ℕ) : List ℕ :=
  (List.range' start count).flatMap (fun vertex => (Token.integer (demand source target M vertex)).words)

theorem outputWords_succ (source target M start count : ℕ) :
    outputWords source target M start (count + 1) =
      (Token.integer (demand source target M start)).words ++
        outputWords source target M (start + 1) count := by
  rw [outputWords, List.range'_succ, List.flatMap_cons]
  rfl

theorem outputWords_length (source target M start count : ℕ) :
    (outputWords source target M start count).length = 3 * count := by
  induction count generalizing start with
  | zero => rfl
  | succ count induction =>
      rw [outputWords_succ, List.length_append, Token.words_length, induction]
      omega

/-- Arguments `[firstVertex, count, source, target, M, output]`. -/
def body (self recordCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 1) (.const 0)) (.ret (.reg 5))
    (.assign 6 (.bin .eq (.reg 0) (.reg 2)) ;;
     .assign 7 (.bin .eq (.reg 0) (.reg 3)) ;;
     .assign 8 (.bin .mul (.bin .sub (.const 1) (.reg 6)) (.reg 7)) ;;
     .assign 9 (.bin .mul (.bin .add (.reg 6) (.reg 8)) (.reg 4)) ;;
     .call 10 recordCall [.const 1, .reg 8, .reg 9, .reg 5] ;;
     .call 11 self [.bin .add (.reg 0) (.const 1), .bin .sub (.reg 1) (.const 1),
       .reg 2, .reg 3, .reg 4, .reg 10] ;;
     .ret (.reg 11))

def module (b : ℕ) : List Stmt := body b (b + 1) :: ExecutableRecordStore.module

def contract (w source target M start count : ℕ) : Contract where
  pre args _ := ∃ output, args = [start, count, source, target, M, output] ∧
    start + count < 2 ^ w ∧ output + 3 * count < 2 ^ w
  post args mem returned mem' := returned = args.getD 5 0 + 3 * count ∧
    ListAt mem' (args.getD 5 0) (outputWords source target M start count) ∧
    ∀ address, address < args.getD 5 0 ∨ args.getD 5 0 + 3 * count ≤ address →
      mem' address = mem address
  cost _ _ := 180 * count + 20

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module b)) (source target M start count : ℕ) (positive : 0 < M) :
    MeetsContract w host b (contract w source target M start count) := by
  induction count generalizing start with
  | zero =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨output, rfl, _, _⟩ := pre
      have outputWord : output < 2 ^ w := words output (by simp)
      have MWord : M < 2 ^ w := words M (by simp)
      have oneWord : 1 < 2 ^ w := by omega
      apply runs_start_le
      unfold body
      wram_step
      refine runs_ret_le (v := output) (by eval_expr) ?_ ?_
      · exact ⟨rfl, listAt_nil _ _, fun _ _ => rfl⟩
      · simp [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
  | succ count induction =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨output, rfl, within, space⟩ := pre
      have sourceWord : source < 2 ^ w := words source (by simp)
      have targetWord : target < 2 ^ w := words target (by simp)
      have MWord : M < 2 ^ w := words M (by simp)
      have outputWord : output < 2 ^ w := words output (by simp)
      have startWord : start < 2 ^ w := by omega
      have nextStartWord : start + 1 < 2 ^ w := by omega
      have countWord : count + 1 < 2 ^ w := by omega
      have tailCountWord : count < 2 ^ w := by omega
      have oneWord : 1 < 2 ^ w := by omega
      have sourceBitWord : sourceBit source start < 2 ^ w := by
        unfold sourceBit
        split_ifs <;> omega
      have targetBitWord : targetBit target start < 2 ^ w := by
        unfold targetBit
        split_ifs <;> omega
      have complementWord : 1 - sourceBit source start < 2 ^ w := by omega
      have signWord : sign source target start < 2 ^ w := by
        by_cases hs : start = source <;> by_cases ht : start = target <;>
          simp_all [sign, sourceBit, targetBit]
      have totalBitWord : sourceBit source start + sign source target start < 2 ^ w := by
        by_cases hs : start = source <;> by_cases ht : start = target <;>
          simp_all [sign, sourceBit, targetBit]
      have magnitudeWord : magnitude source target M start < 2 ^ w := by
        by_cases hs : start = source <;> by_cases ht : start = target <;>
          simp_all [magnitude, sign, sourceBit, targetBit]
      have nextOutputWord : output + 3 < 2 ^ w := by omega
      have recordCall := ExecutableRecordStore.meetsContract (w := w) (hasAt_tail installed)
        1 (sign source target start) (magnitude source target M start)
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_seq_assign_le (v := sourceBit source start) (by unfold sourceBit; eval_expr) ?_
        refine runs_seq_assign_le (v := targetBit target start) (by unfold targetBit; eval_expr) ?_
        refine runs_seq_assign_le (v := sign source target start) (by unfold sign; eval_expr) ?_
        refine runs_seq_assign_le (v := magnitude source target M start) (by unfold magnitude; eval_expr) ?_
        refine runs_seq_call_le recordCall
          (vs := [1, sign source target start, magnitude source target M start, output])
          (by eval_expr) (by wram_words) ⟨output, rfl, nextOutputWord⟩ ?_
        intro nextOutput recordMemory recordPos recordPost
        change nextOutput = output + 3 ∧
          ListAt recordMemory output [1, sign source target start, magnitude source target M start] ∧
          (∀ address, address < output ∨ output + 3 ≤ address → recordMemory address = mem address) at recordPost
        obtain ⟨nextOutput_eq, recordAt, recordFrame⟩ := recordPost
        subst nextOutput
        refine runs_seq_call_le (induction (start + 1))
          (vs := [start + 1, count, source, target, M, output + 3])
          (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, oneWord, tailCountWord])
          (by wram_words) ⟨output + 3, rfl, by omega, by omega⟩ ?_
        intro returned finalMemory finalPos post
        change returned = output + 3 + 3 * count ∧
          ListAt finalMemory (output + 3) (outputWords source target M (start + 1) count) ∧
          (∀ address, address < output + 3 ∨ output + 3 + 3 * count ≤ address →
            finalMemory address = recordMemory address) at post
        obtain ⟨returned_eq, tailAt, frame⟩ := post
        have returnedWord : returned < 2 ^ w := by omega
        refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
        · change returned = output + 3 * (count + 1) ∧
            ListAt finalMemory output (outputWords source target M start (count + 1)) ∧
            ∀ address, address < output ∨ output + 3 * (count + 1) ≤ address → finalMemory address = mem address
          refine ⟨by omega, ?_, ?_⟩
          · rw [outputWords_succ, entry_words source target M start positive, listAt_append]
            exact ⟨recordAt.of_agree_below le_rfl (fun address below => frame address (Or.inl below)), tailAt⟩
          · intro address outside
            exact (frame address (by omega)).trans (recordFrame address (by omega))
        · simp only [contract, ExecutableRecordStore.contract, Expr.size_bin, Expr.size_reg,
            Expr.size_const, argsSize_cons, argsSize_nil]
          omega

end BuyAtBulkTight.Solver.ExecutableSTDemandRecords

#print axioms BuyAtBulkTight.Solver.ExecutableSTDemandRecords.meetsContract
