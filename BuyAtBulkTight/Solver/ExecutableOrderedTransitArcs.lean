import BuyAtBulkTight.Solver.ExecutableArcStore
import BuyAtBulkTight.Solver.ExecutableGraphRecords

set_option autoImplicit false

/-!
# The explicitly ordered transit-arc producer

Each retained directed original arc is a two-word `(u,v)` record. This
loop loads those endpoints and writes the split transit arc from `2*u+1`
to `2*v`, with capacity `2*M` and zero cost. The original stored order is
preserved and every read, arithmetic operation and write is counted.
-/

namespace BuyAtBulkTight.Solver.ExecutableOrderedTransitArcs

open WordRAM MinCostFlow.Scaling.Machine ExecutableGraphRecords

def inputWords (darts : List (ℕ × ℕ)) : List ℕ := darts.flatMap (fun dart => [dart.1, dart.2])

def arc (M : ℕ) (dart : ℕ × ℕ) : ArcRecord :=
  ⟨2 * dart.1 + 1, 2 * dart.2, 2 * M, 0⟩

def outputWords (M : ℕ) (darts : List (ℕ × ℕ)) : List ℕ :=
  ExecutableGraphRecords.inputWords (darts.map (arc M))

theorem arc_words (M : ℕ) (dart : ℕ × ℕ) :
    (arc M dart).words = [2 * dart.1 + 1, 2 * dart.2, 2 * M, 0, 0] := by
  simp [arc, ArcRecord.words, ExecutableEdgeRecords.edgeWords]

theorem inputWords_length (darts : List (ℕ × ℕ)) : (inputWords darts).length = 2 * darts.length := by
  induction darts with
  | nil => rfl
  | cons dart darts induction =>
      simp only [inputWords, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at *
      omega

theorem outputWords_cons (M : ℕ) (dart : ℕ × ℕ) (darts : List (ℕ × ℕ)) :
    outputWords M (dart :: darts) = [2 * dart.1 + 1, 2 * dart.2, 2 * M, 0, 0] ++ outputWords M darts := by
  simp only [outputWords, List.map_cons, ExecutableGraphRecords.inputWords, List.flatMap_cons, arc_words]

theorem outputWords_length (M : ℕ) (darts : List (ℕ × ℕ)) :
    (outputWords M darts).length = 5 * darts.length := by
  simp only [outputWords, ExecutableGraphRecords.inputWords_length, List.length_map]

/-- Arguments `[directedArcs, count, M, output]`. -/
def body (self arcCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 1) (.const 0)) (.ret (.reg 3))
    (.assign 4 (.load (.reg 0)) ;;
     .assign 5 (.load (.bin .add (.reg 0) (.const 1))) ;;
     .assign 6 (.bin .add (.bin .mul (.const 2) (.reg 4)) (.const 1)) ;;
     .assign 7 (.bin .mul (.const 2) (.reg 5)) ;;
     .call 8 arcCall [.reg 6, .reg 7, .bin .mul (.const 2) (.reg 2), .const 0, .const 0, .reg 3] ;;
     .call 9 self [.bin .add (.reg 0) (.const 2), .bin .sub (.reg 1) (.const 1), .reg 2, .reg 8] ;;
     .ret (.reg 9))

def module (b : ℕ) : List Stmt := body b (b + 1) :: ExecutableArcStore.module

def contract (w M : ℕ) (darts : List (ℕ × ℕ)) : Contract where
  pre args mem := ∃ input output, args = [input, darts.length, M, output] ∧
    ListAt mem input (inputWords darts) ∧ input + (inputWords darts).length ≤ output ∧
    output + 5 * darts.length < 2 ^ w ∧ 2 * M < 2 ^ w ∧
    ∀ dart ∈ darts, 2 * dart.1 + 1 < 2 ^ w ∧ 2 * dart.2 < 2 ^ w
  post args mem returned mem' := returned = args.getD 3 0 + 5 * darts.length ∧
    ListAt mem' (args.getD 3 0) (outputWords M darts) ∧
    ∀ address, address < args.getD 3 0 ∨ args.getD 3 0 + 5 * darts.length ≤ address →
      mem' address = mem address
  cost _ _ := 180 * darts.length + 20

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module b)) (M : ℕ) (positive : 0 < M) (darts : List (ℕ × ℕ)) :
    MeetsContract w host b (contract w M darts) := by
  induction darts with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, output, rfl, _, _, _, capacityWord, _⟩ := pre
      have outputWord : output < 2 ^ w := words output (by simp)
      have oneWord : 1 < 2 ^ w := by omega
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_ret_le (v := output) (by eval_expr) ?_ ?_
        · exact ⟨rfl, listAt_nil _ _, fun _ _ => rfl⟩
        · simp [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp at hcond
  | cons dart darts induction =>
      have arcCall := ExecutableArcStore.meetsContract (w := w) (hasAt_tail installed)
        (2 * dart.1 + 1) (2 * dart.2) (2 * M) 0 0
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, output, rfl, inputAt, before, space, capacityWord, endpointsWord⟩ := pre
      have inputWord : input < 2 ^ w := words input (by simp)
      have outputWord : output < 2 ^ w := words output (by simp)
      have MWord : M < 2 ^ w := words M (by simp)
      have countWord : darts.length + 1 < 2 ^ w := words _ (by simp)
      have tailCountWord : darts.length < 2 ^ w := by omega
      have oneWord : 1 < 2 ^ w := by omega
      have twoWord : 2 < 2 ^ w := by omega
      have bounds := endpointsWord dart List.mem_cons_self
      have tailVertexWord : 2 * dart.1 + 1 < 2 ^ w := bounds.1
      have headVertexWord : 2 * dart.2 < 2 ^ w := bounds.2
      have sourceWord : dart.1 < 2 ^ w := by omega
      have targetWord : dart.2 < 2 ^ w := by omega
      have doubledSourceWord : 2 * dart.1 < 2 ^ w := by omega
      have tailLength := inputWords_length darts
      have wholeLength := inputWords_length (dart :: darts)
      have input1Word : input + 1 < 2 ^ w := by simp only [List.length_cons] at wholeLength; omega
      have nextInputWord : input + 2 < 2 ^ w := by simp only [List.length_cons] at wholeLength; omega
      have nextOutputWord : output + 5 < 2 ^ w := by simp only [List.length_cons] at space; omega
      have parts : ListAt mem input [dart.1, dart.2] ∧ ListAt mem (input + 2) (inputWords darts) := listAt_append.mp inputAt
      obtain ⟨sourceAt, rest⟩ := listAt_cons.mp parts.1
      obtain ⟨targetAt, _⟩ := listAt_cons.mp rest
      have tailEndpoints : ∀ dart ∈ darts, 2 * dart.1 + 1 < 2 ^ w ∧ 2 * dart.2 < 2 ^ w :=
        fun d member => endpointsWord d (List.mem_cons_of_mem _ member)
      apply runs_start_le
      unfold body
      wram_step
      · simp at hcond
      · refine runs_seq_assign_le (v := dart.1) (by eval_expr) ?_
        refine runs_seq_assign_le (v := dart.2) (by eval_expr) ?_
        refine runs_seq_assign_le (v := 2 * dart.1 + 1) (by eval_expr) ?_
        refine runs_seq_assign_le (v := 2 * dart.2) (by eval_expr) ?_
        refine runs_seq_call_le arcCall (vs := [2 * dart.1 + 1, 2 * dart.2, 2 * M, 0, 0, output])
          (by eval_expr) (by wram_words) ⟨output, rfl, nextOutputWord⟩ ?_
        intro nextOutput arcMemory arcPos arcPost
        change nextOutput = output + 5 ∧ ListAt arcMemory output [2 * dart.1 + 1, 2 * dart.2, 2 * M, 0, 0] ∧
          (∀ address, address < output ∨ output + 5 ≤ address → arcMemory address = mem address) at arcPost
        obtain ⟨nextOutput_eq, arcAt, arcFrame⟩ := arcPost
        subst nextOutput
        have tailAt := parts.2.of_agree_below (h₀ := output)
          (by simp only [List.length_cons] at wholeLength; omega)
          (fun address below => arcFrame address (Or.inl below))
        refine runs_seq_call_le induction (vs := [input + 2, darts.length, M, output + 5])
          (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, oneWord, tailCountWord])
          (by wram_words)
          ⟨input + 2, output + 5, rfl, tailAt, by simp only [List.length_cons] at wholeLength; omega,
            by simp only [List.length_cons] at space; omega, capacityWord, tailEndpoints⟩ ?_
        intro returned finalMemory finalPos post
        change returned = output + 5 + 5 * darts.length ∧ ListAt finalMemory (output + 5) (outputWords M darts) ∧
          (∀ address, address < output + 5 ∨ output + 5 + 5 * darts.length ≤ address →
            finalMemory address = arcMemory address) at post
        obtain ⟨returned_eq, tailOutput, frame⟩ := post
        have returnedWord : returned < 2 ^ w := by simp only [List.length_cons] at space; omega
        refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
        · refine ⟨by change returned = output + 5 * (dart :: darts).length; simp only [List.length_cons]; omega, ?_, ?_⟩
          · rw [outputWords_cons, listAt_append]
            exact ⟨arcAt.of_agree_below le_rfl (fun address below => frame address (Or.inl below)), tailOutput⟩
          · intro address outside
            change address < output ∨ output + 5 * (dart :: darts).length ≤ address at outside
            simp only [List.length_cons] at outside
            exact (frame address (by omega)).trans (arcFrame address (by omega))
        · simp only [contract, ExecutableArcStore.contract, List.length_cons, Expr.size_bin,
            Expr.size_reg, Expr.size_const, Expr.size_load, argsSize_cons, argsSize_nil]
          omega

end BuyAtBulkTight.Solver.ExecutableOrderedTransitArcs

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedTransitArcs.meetsContract
