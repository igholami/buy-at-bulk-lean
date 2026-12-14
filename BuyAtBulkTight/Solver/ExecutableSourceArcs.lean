import BuyAtBulkTight.Solver.ExecutableArcStore

set_option autoImplicit false

/-!
# Constructing the super-source arc block

The routine writes the actual five-word records n → v, capacity n+1 and
zero cost, for consecutive old vertex numbers. Its recursive calls and
every store are included in the linear instruction bound.
-/

namespace BuyAtBulkTight.Solver.ExecutableSourceArcs

open WordRAM MinCostFlow.Scaling.Machine

def outputWords (n start count : ℕ) : List ℕ :=
  (List.range' start count).flatMap (fun vertex => [n, vertex, n + 1, 0, 0])

theorem outputWords_zero (n start : ℕ) : outputWords n start 0 = [] := rfl

theorem outputWords_succ (n start count : ℕ) :
    outputWords n start (count + 1) = [n, start, n + 1, 0, 0] ++ outputWords n (start + 1) count := by
  rw [outputWords, List.range'_succ, List.flatMap_cons]
  rfl

theorem outputWords_length (n start count : ℕ) : (outputWords n start count).length = 5 * count := by
  induction count generalizing start with
  | zero => rfl
  | succ count induction =>
      rw [outputWords_succ, List.length_append, induction]
      simp only [List.length_cons, List.length_nil]
      omega

/-- Arguments `[vertexCount, firstVertex, count, output]`. -/
def body (self storeArc : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 2) (.const 0)) (.ret (.reg 3))
    (.call 4 storeArc [.reg 0, .reg 1, .bin .add (.reg 0) (.const 1), .const 0, .const 0, .reg 3] ;;
     .call 5 self [.reg 0, .bin .add (.reg 1) (.const 1), .bin .sub (.reg 2) (.const 1), .reg 4] ;;
     .ret (.reg 5))

def module (b : ℕ) : List Stmt := body b (b + 1) :: ExecutableArcStore.module

def contract (w n start count : ℕ) : Contract where
  pre args _ := ∃ output, args = [n, start, count, output] ∧
    start + count ≤ n ∧ n + 1 < 2 ^ w ∧ output + (outputWords n start count).length < 2 ^ w
  post args mem returned mem' :=
    returned = args.getD 3 0 + (outputWords n start count).length ∧
    ListAt mem' (args.getD 3 0) (outputWords n start count) ∧
    ∀ address, address < args.getD 3 0 ∨ args.getD 3 0 + (outputWords n start count).length ≤ address →
      mem' address = mem address
  cost _ _ := 160 * count + 20

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module b)) (n start count : ℕ) :
    MeetsContract w host b (contract w n start count) := by
  induction count generalizing start with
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
      have storeCall := ExecutableArcStore.meetsContract (w := w) (hasAt_tail installed)
        n start (n + 1) 0 0
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨output, rfl, within, nWord, space⟩ := pre
      have outputWord : output < 2 ^ w := words output (by simp)
      have vertexWord : n < 2 ^ w := by omega
      have startWord : start < 2 ^ w := by omega
      have nextStartWord : start + 1 < 2 ^ w := by omega
      have countWord : count + 1 < 2 ^ w := by omega
      have tailCountWord : count < 2 ^ w := by omega
      have oneWord : 1 < 2 ^ w := by omega
      have zeroWord : 0 < 2 ^ w := by omega
      have outputLength : (outputWords n start (count + 1)).length =
          5 + (outputWords n (start + 1) count).length := by
        rw [outputWords_succ, List.length_append]
        rfl
      have nextOutputWord : output + 5 < 2 ^ w := by omega
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_seq_call_le storeCall (vs := [n, start, n + 1, 0, 0, output])
          (by eval_expr) (by wram_words) ⟨output, rfl, nextOutputWord⟩ ?_
        intro nextOutput arcMemory arcPos arcPost
        change nextOutput = output + 5 ∧ ListAt arcMemory output [n, start, n + 1, 0, 0] ∧
          (∀ address, address < output ∨ output + 5 ≤ address → arcMemory address = mem address) at arcPost
        obtain ⟨nextOutput_eq, arcAt, arcFrame⟩ := arcPost
        subst nextOutput
        refine runs_seq_call_le (induction (start + 1))
          (vs := [n, start + 1, count, output + 5])
          (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, oneWord, tailCountWord])
          (by wram_words) ⟨output + 5, rfl, by omega, nWord, by omega⟩ ?_
        intro returned finalMemory finalPos post
        change returned = output + 5 + (outputWords n (start + 1) count).length ∧
          ListAt finalMemory (output + 5) (outputWords n (start + 1) count) ∧
          (∀ address, address < output + 5 ∨ output + 5 + (outputWords n (start + 1) count).length ≤ address →
            finalMemory address = arcMemory address) at post
        obtain ⟨returned_eq, outputAt, frame⟩ := post
        have returnedWord : returned < 2 ^ w := by omega
        refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
        · change returned = output + (outputWords n start (count + 1)).length ∧
            ListAt finalMemory output (outputWords n start (count + 1)) ∧
            ∀ address, address < output ∨ output + (outputWords n start (count + 1)).length ≤ address →
              finalMemory address = mem address
          refine ⟨by omega, ?_, ?_⟩
          · rw [outputWords_succ, listAt_append]
            exact ⟨arcAt.of_agree_below le_rfl (fun address below => frame address (Or.inl below)), outputAt⟩
          · intro address outside
            exact (frame address (by omega)).trans (arcFrame address (by omega))
        · simp only [contract, ExecutableArcStore.contract, Expr.size_bin, Expr.size_reg,
            Expr.size_const, argsSize_cons, argsSize_nil]
          omega

end BuyAtBulkTight.Solver.ExecutableSourceArcs

#print axioms BuyAtBulkTight.Solver.ExecutableSourceArcs.meetsContract
