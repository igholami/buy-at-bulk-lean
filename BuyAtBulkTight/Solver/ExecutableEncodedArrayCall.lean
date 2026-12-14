import BuyAtBulkTight.Solver.ExecutableMinCostFlowArray

set_option autoImplicit false

/-!
# Reusable host execution for an identified encoded flow

This package records an actual narrow-word execution with a specified
nonnegative output vector. The fixed host procedure is the same runner and
decoder module used for finite networks. Its correctness is independent of
the graph's numbering, so direct native-index encodings can use it too.
The execution premise is discharged by the fixed MCF program's theorem in
the network adapters; this module does not postulate a solver or optimum.
-/

namespace BuyAtBulkTight.Solver.ExecutableEncodedArrayCall

open WordRAM MinCostFlow.Scaling.Machine ExecutableMinCostFlow
open ExecutableFlowDecoder

structure Execution (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool) where
  input : List ℕ
  limbWidth : ℕ
  values : List ℕ
  cost : ℕ
  run : RunsTo (wordSize solver.wordConstant input) solver.program input coins
    (1 :: valuesWords limbWidth values) cost

variable {solver : ExecutableMinCostFlow.Solver} {coins : ℕ → Bool} (execution : Execution solver coins)

def Execution.output : List ℕ := 1 :: valuesWords execution.limbWidth execution.values

def Execution.guestEnd (heap : ℕ) : ℕ :=
  heap + 1 + 2 ^ wordSize solver.wordConstant execution.input

def Execution.outputBase (heap : ℕ) : ℕ := execution.guestEnd heap + execution.output.length

def rawContract (w : ℕ) : Contract where
  pre args mem := ∃ input heap,
    args = [input, execution.input.length, heap] ∧ ListAt mem input execution.input ∧
    input + execution.input.length ≤ heap ∧ ZeroFrom mem heap ∧
    heap + 2 ^ (wordSize solver.wordConstant execution.input + 1) + 2 ≤ 2 ^ w
  post args mem returned mem' := returned = execution.guestEnd (heapArg args) ∧
    mem' (heapArg args) = execution.output.length ∧
    ListAt mem' (heapArg args + 1) execution.output ∧
    (∀ address < heapArg args, mem' address = mem address) ∧ ZeroFrom mem' returned
  cost _ _ := runnerScale solver.program *
    (execution.cost + execution.input.length + wordSize solver.wordConstant execution.input + 1)

theorem raw_meetsContract {w b : ℕ} {program : Program}
    (installed : program.HasAt b (runner solver.program solver.wordConstant b)) :
    MeetsContract w program b (rawContract execution w) := by
  intro args mem pos hostCoins _ pre
  obtain ⟨input, heap, rfl, inputAt, before, zero, budget⟩ := pre
  have inner := replay_runsTo solver.deterministic
    (otherCoins := subBits w (wordSize solver.wordConstant execution.input) pos hostCoins) execution.run
  obtain ⟨body, outcome, finalState, hostCost, bodyAt, run, returned,
    length, outputAt, frame, fresh, bound⟩ := runner_spec installed before rfl inputAt zero budget inner
  refine ⟨body, bodyAt, outcome, finalState, hostCost, run, ?_, bound⟩
  exact ⟨returned, length, outputAt, frame, by simpa only [returned] using fresh⟩

def contract (w outputBound : ℕ) : Contract where
  pre args mem := ∃ input heap,
    args = [input, execution.input.length, heap, execution.values.length,
      MinCostFlow.Num.base execution.limbWidth] ∧
    ListAt mem input execution.input ∧ input + execution.input.length ≤ heap ∧ ZeroFrom mem heap ∧
    heap + 2 ^ (wordSize solver.wordConstant execution.input + 1) + 2 ≤ 2 ^ w ∧
    execution.guestEnd heap + outputBound + execution.values.length < 2 ^ w ∧
    (∀ value ∈ execution.values, value < 2 ^ w) ∧
    MinCostFlow.Num.base execution.limbWidth < 2 ^ w ∧ 2 < 2 ^ w
  post args mem returned mem' :=
    returned = execution.outputBase (args.getD 2 0) + execution.values.length ∧
    ListAt mem' (execution.outputBase (args.getD 2 0)) execution.values ∧
    (∀ address < args.getD 2 0, mem' address = mem address) ∧ ZeroFrom mem' returned
  cost _ _ := runnerScale solver.program *
      (execution.cost + execution.input.length + wordSize solver.wordConstant execution.input + 1) +
    80 * outputBound + 20 * execution.values.length + 100

/-- The same fixed procedure works for every certified encoded input/output
pair and writes precisely that output vector in its given order. -/
theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (ExecutableMinCostFlowArray.module solver b))
    (baseLarge : 1 < MinCostFlow.Num.base execution.limbWidth) (outputBound : ℕ)
    (lengthBound : execution.output.length ≤ outputBound) :
    MeetsContract w host b (contract execution w outputBound) := by
  have solverCall := raw_meetsContract execution (w := w)
    (hasAt_append_left (hasAt_tail installed))
  have decoderInstalled : host.HasAt (ExecutableMinCostFlowArray.decoderBase solver b)
      (decodeModule (ExecutableMinCostFlowArray.decoderBase solver b)) :=
    hasAt_append_right (hasAt_tail installed)
  apply meetsContract_of_runs installed.head
  intro args mem pos hostCoins words pre
  obtain ⟨input, heap, rfl, inputAt, before, zero, guestBudget, arrayBudget,
    valuesFit, baseWord, smallWords⟩ := pre
  have inputWord : input < 2 ^ w := words input (by simp)
  have lengthWord : execution.input.length < 2 ^ w := words _ (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  have countWord : execution.values.length < 2 ^ w := words _ (by simp)
  have guestPositive : 0 < 2 ^ wordSize solver.wordConstant execution.input := pow_pos (by decide) _
  have outputLength : execution.output.length =
      (valuesWords execution.limbWidth execution.values).length + 1 := rfl
  have guestEndWord : execution.guestEnd heap < 2 ^ w := by omega
  have outputLengthWord : execution.output.length < 2 ^ w := by omega
  have outputBaseWord : execution.outputBase heap < 2 ^ w := by
    dsimp only [Execution.outputBase]
    omega
  have finalHeapWord : execution.outputBase heap + execution.values.length < 2 ^ w := by
    dsimp only [Execution.outputBase]
    omega
  have inputPlusTwo : heap + 2 < 2 ^ w := by
    dsimp only [Execution.guestEnd] at guestEndWord
    omega
  have decoded := decode_meetsContract (w := w) (h := execution.limbWidth)
    smallWords baseLarge decoderInstalled execution.values
  apply runs_start_le
  unfold ExecutableMinCostFlowArray.body
  refine runs_seq_call_le solverCall (vs := [input, execution.input.length, heap])
    (by eval_expr) (by wram_words) ?_ ?_
  · exact ⟨input, heap, rfl, inputAt, before, zero, guestBudget⟩
  · intro guestEnd guestMemory guestPos solverPost
    change guestEnd = execution.guestEnd heap ∧ guestMemory heap = execution.output.length ∧
      ListAt guestMemory (heap + 1) execution.output ∧
      (∀ address < heap, guestMemory address = mem address) ∧ ZeroFrom guestMemory guestEnd at solverPost
    obtain ⟨guestEnd_eq, outputLengthAt, outputAt, guestFrame, guestZero⟩ := solverPost
    subst guestEnd
    have valuesAt : ListAt guestMemory (heap + 2) (valuesWords execution.limbWidth execution.values) := by
      simpa only [Nat.add_assoc] using (listAt_cons.mp outputAt).2
    refine runs_seq_assign_le (v := execution.output.length) (by eval_expr) ?_
    refine runs_seq_assign_le (v := execution.outputBase heap) (by unfold Execution.outputBase; eval_expr) ?_
    refine runs_seq_call_le decoded
      (vs := [heap + 2, execution.values.length, MinCostFlow.Num.base execution.limbWidth,
        execution.outputBase heap]) (by eval_expr) (by wram_words) ?_ ?_
    · refine ⟨heap + 2, execution.outputBase heap, rfl, valuesAt, ?_, finalHeapWord, valuesFit⟩
      dsimp only [Execution.outputBase, Execution.guestEnd]
      omega
    · intro finalInput finalMemory finalPos decodedPost
      obtain ⟨_, valuesAt', decoderFrame⟩ := decodedPost
      change ListAt finalMemory (execution.outputBase heap) execution.values at valuesAt'
      change ∀ address, address < execution.outputBase heap ∨
        execution.outputBase heap + execution.values.length ≤ address →
          finalMemory address = guestMemory address at decoderFrame
      refine runs_ret_le (v := execution.outputBase heap + execution.values.length) (by eval_expr) ?_ ?_
      · change execution.outputBase heap + execution.values.length = _ ∧
          ListAt finalMemory (execution.outputBase heap) execution.values ∧
          (∀ address < heap, finalMemory address = mem address) ∧
          ZeroFrom finalMemory (execution.outputBase heap + execution.values.length)
        refine ⟨rfl, valuesAt', ?_, ?_⟩
        · intro address beforeHeap
          rw [decoderFrame address (Or.inl (by dsimp [Execution.outputBase, Execution.guestEnd]; omega)),
            guestFrame address beforeHeap]
        · intro address fresh
          rw [decoderFrame address (Or.inr fresh)]
          exact guestZero address (by dsimp [Execution.outputBase] at fresh; omega)
      · simp only [contract, rawContract, decodeContract, Expr.size_reg, Expr.size_bin,
          Expr.size_const, Expr.size_load, argsSize_cons, argsSize_nil]
        omega

end BuyAtBulkTight.Solver.ExecutableEncodedArrayCall

#print axioms BuyAtBulkTight.Solver.ExecutableEncodedArrayCall.meetsContract
