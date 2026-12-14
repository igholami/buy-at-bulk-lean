import BuyAtBulkTight.Solver.ExecutableMinCostFlowHost
import BuyAtBulkTight.Solver.ExecutableOutputFlow
import BuyAtBulkTight.External.WordRAM.Tactic

set_option autoImplicit false

/-!
# A fixed MCF host call followed by its actual output decoder

The procedure runs the proved width simulator, reads its output length,
allocates the decoded arc array after the guest region and output block,
and executes the fixed dynamic-base decoder. It returns the new heap pointer.
Its array is the exact vector returned by the machine-derived integral method,
in that method's explicit `arcEquiv` order. Costs count both machine bodies
and their call/setup instructions. No graph-construction cost is included.
-/

namespace BuyAtBulkTight.Solver.ExecutableMinCostFlowArray

open WordRAM MinCostFlow.Scaling.Machine ExecutableMinCostFlow
open ExecutableFlowDecoder ExecutableOutputFlow ExecutableNetworkBounds

/-- Arguments `[input, inputLength, heap, arcCount, limbBase]`. -/
def body (runner decoder : ℕ) : Stmt :=
  .call 5 runner [.reg 0, .reg 1, .reg 2] ;;
  .assign 6 (.load (.reg 2)) ;;
  .assign 7 (.bin .add (.reg 5) (.reg 6)) ;;
  .call 8 decoder [.bin .add (.reg 2) (.const 2), .reg 3, .reg 4, .reg 7] ;;
  .ret (.bin .add (.reg 7) (.reg 3))

def decoderBase (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : ℕ :=
  b + 1 + (runner solver.program solver.wordConstant (b + 1)).length

def module (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : List Stmt :=
  body (b + 1) (decoderBase solver b) ::
    (runner solver.program solver.wordConstant (b + 1) ++ decodeModule (decoderBase solver b))

def program (solver : ExecutableMinCostFlow.Solver) : Program := ⟨module solver 0⟩

noncomputable section

variable (solver : ExecutableMinCostFlow.Solver) {V A : Type} [Fintype V] [Fintype A]
  (N : FiniteNetwork V A) (coins : ℕ → Bool)
  (feasible : ∃ f : A → ℝ, N.Feasible f)

def outputBase (heap : ℕ) : ℕ :=
  heap + 1 + 2 ^ wordSize solver.wordConstant N.toInstance.encode +
    (solver.execution N coins).output.length

def contract (w capacity : ℕ) : Contract where
  pre args mem := ∃ input heap,
    args = [input, N.toInstance.encode.length, heap, N.toInstance.m,
      MinCostFlow.Num.base N.toInstance.limbWidth] ∧
    ListAt mem input N.toInstance.encode ∧ input + N.toInstance.encode.length ≤ heap ∧
    ZeroFrom mem heap ∧
    heap + 2 ^ (wordSize solver.wordConstant N.toInstance.encode + 1) + 2 ≤ 2 ^ w ∧
    heap + 1 + 2 ^ wordSize solver.wordConstant N.toInstance.encode +
      (1 + N.toInstance.m * integerWords capacity) + N.toInstance.m < 2 ^ w ∧
    capacity < 2 ^ w ∧ MinCostFlow.Num.base N.toInstance.limbWidth < 2 ^ w ∧ 2 < 2 ^ w
  post args mem returned mem' :=
    returned = outputBase solver N coins (args.getD 2 0) + N.toInstance.m ∧
    ListAt mem' (outputBase solver N coins (args.getD 2 0))
      (flowValues N (solver.integralMethod coins N feasible).flow) ∧
    (∀ address < args.getD 2 0, mem' address = mem address) ∧ ZeroFrom mem' returned
  cost _ _ :=
    runnerScale solver.program * ((solver.execution N coins).cost + N.toInstance.encode.length +
      wordSize solver.wordConstant N.toInstance.encode + 1) +
    80 * (1 + N.toInstance.m * integerWords capacity) + 20 * N.toInstance.m + 100

/-- The simulated solver and decoder compose in one fixed procedure. -/
theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module solver b))
    (zeroLower : ∀ a, N.lower a = 0) (capacity : ℕ)
    (upperBound : ∀ a, (N.upper a).natAbs ≤ capacity) :
    MeetsContract w host b (contract solver N coins feasible w capacity) := by
  have solverCall := solver.host_meetsContract N coins (w := w)
    (hasAt_append_left (hasAt_tail installed)) feasible
  have decoderInstalled : host.HasAt (decoderBase solver b) (decodeModule (decoderBase solver b)) :=
    hasAt_append_right (hasAt_tail installed)
  apply meetsContract_of_runs installed.head
  intro args mem pos hostCoins words pre
  obtain ⟨input, heap, rfl, inputAt, before, zero, guestBudget, arrayBudget,
    capacityWord, baseWord, smallWords⟩ := pre
  have inputWord : input < 2 ^ w := words input (by simp)
  have lengthWord : N.toInstance.encode.length < 2 ^ w := words _ (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  have countWord : N.toInstance.m < 2 ^ w := words _ (by simp)
  have outputBound := method_output_length_le N solver coins feasible zeroLower capacity upperBound
  have oldWidthPositive : 0 < 2 ^ wordSize solver.wordConstant N.toInstance.encode := pow_pos (by decide) _
  have guestEndWord : heap + 1 + 2 ^ wordSize solver.wordConstant N.toInstance.encode < 2 ^ w := by omega
  have outputLengthWord : (solver.execution N coins).output.length < 2 ^ w := by omega
  have outputBaseWord : outputBase solver N coins heap < 2 ^ w := by dsimp [outputBase]; omega
  have finalHeapWord : outputBase solver N coins heap + N.toInstance.m < 2 ^ w := by
    dsimp [outputBase]
    omega
  have output_eq := method_output_eq_valuesWords N solver coins feasible zeroLower
  let values := flowValues N (solver.integralMethod coins N feasible).flow
  have values_length : values.length = N.toInstance.m := flowValues_length N _
  have output_length : (solver.execution N coins).output.length =
      (valuesWords N.toInstance.limbWidth values).length + 1 := by rw [output_eq]; rfl
  have values_fit : ∀ value ∈ values, value < 2 ^ w := by
    intro value member
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp member
    exact (result_toNat_le N _ capacity upperBound _).trans_lt capacityWord
  have decoded := decode_meetsContract (w := w) (h := N.toInstance.limbWidth)
    smallWords (Nat.one_lt_two_pow (Nat.succ_ne_zero _))
    decoderInstalled values
  apply runs_start_le
  unfold body
  refine runs_seq_call_le solverCall (vs := [input, N.toInstance.encode.length, heap])
    (by eval_expr) (by wram_words) ?_ ?_
  · exact ⟨input, heap, rfl, inputAt, before, zero, guestBudget⟩
  · intro guestEnd guestMemory guestPos solverPost
    change guestEnd = heap + 1 + 2 ^ wordSize solver.wordConstant N.toInstance.encode ∧
      guestMemory heap = (solver.outputFlowWords N coins feasible).length ∧
      ListAt guestMemory (heap + 1) (solver.outputFlowWords N coins feasible) ∧
      (∀ address < heap, guestMemory address = mem address) ∧ ZeroFrom guestMemory guestEnd at solverPost
    rw [solver.outputFlowWords_eq N coins feasible] at solverPost
    obtain ⟨guestEnd_eq, outputLengthAt, outputAt, guestFrame, guestZero⟩ := solverPost
    subst guestEnd
    have valuesAt : ListAt guestMemory (heap + 2) (valuesWords N.toInstance.limbWidth values) := by
      rw [output_eq] at outputAt
      simpa only [Nat.add_assoc] using (listAt_cons.mp outputAt).2
    refine runs_seq_assign_le (v := (solver.execution N coins).output.length) (by eval_expr) ?_
    refine runs_seq_assign_le (v := outputBase solver N coins heap) (by unfold outputBase; eval_expr) ?_
    refine runs_seq_call_le decoded
      (vs := [heap + 2, N.toInstance.m, MinCostFlow.Num.base N.toInstance.limbWidth,
        outputBase solver N coins heap]) (by eval_expr) (by wram_words) ?_ ?_
    · refine ⟨heap + 2, outputBase solver N coins heap, by rw [values_length], valuesAt, ?_, ?_, values_fit⟩
      · dsimp only [outputBase]
        omega
      · rw [values_length]
        exact finalHeapWord
    · intro finalInput finalMemory finalPos decodedPost
      obtain ⟨_, valuesAt', decoderFrame⟩ := decodedPost
      change ListAt finalMemory (outputBase solver N coins heap) values at valuesAt'
      change ∀ address, address < outputBase solver N coins heap ∨
        outputBase solver N coins heap + values.length ≤ address →
          finalMemory address = guestMemory address at decoderFrame
      refine runs_ret_le (v := outputBase solver N coins heap + N.toInstance.m) (by eval_expr) ?_ ?_
      · change outputBase solver N coins heap + N.toInstance.m = _ ∧
          ListAt finalMemory (outputBase solver N coins heap) values ∧
          (∀ address < heap, finalMemory address = mem address) ∧
          ZeroFrom finalMemory (outputBase solver N coins heap + N.toInstance.m)
        refine ⟨rfl, valuesAt', ?_, ?_⟩
        · intro address beforeHeap
          rw [decoderFrame address (Or.inl (by dsimp [outputBase]; omega)), guestFrame address beforeHeap]
        · intro address fresh
          rw [decoderFrame address (Or.inr (by rw [values_length]; exact fresh))]
          exact guestZero address (by dsimp [outputBase] at fresh; omega)
      · simp only [contract, Solver.hostContract, decodeContract,
          List.getD_cons_zero, List.getD_cons_succ, Expr.size_reg, Expr.size_bin,
          Expr.size_const, Expr.size_load, argsSize_cons, argsSize_nil]
        rw [values_length]
        omega

end

end BuyAtBulkTight.Solver.ExecutableMinCostFlowArray

#print axioms BuyAtBulkTight.Solver.ExecutableMinCostFlowArray.meetsContract
