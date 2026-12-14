import BuyAtBulkTight.Solver.ExecutableEncodedArrayCall
import BuyAtBulkTight.External.MinCostFlow.Scaling.PropagateLabelsProgram
import BuyAtBulkTight.External.MinCostFlow.Scaling.LabelOutputLayout
import BuyAtBulkTight.External.WordRAM.Tactic

set_option autoImplicit false

/-!
# The returned MCF array is consumed by the actual label traversal

The fixed procedure runs the solver/decoder module, derives the arc-array
address from its returned heap pointer, and calls the original label machine
on that same array and memory state. No new initialized memory or separately
selected routing vector appears between the calls.

The graph's five-word records and the direct MCF input must already be laid
out below the input heap. Their construction is not charged here. All work
from the MCF call through decoded flow storage and label traversal is counted.
-/

namespace BuyAtBulkTight.Solver.ExecutableArrayLabels

open WordRAM MinCostFlow.Scaling MinCostFlow.Scaling.Machine
open ExecutableMinCostFlow ExecutableEncodedArrayCall

/-- Arguments `[input, inputLength, heap, arcs, limbBase, graph, root]`. -/
def body (arrayCall labels : ℕ) : Stmt :=
  .call 7 arrayCall [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4] ;;
  .call 8 labels [.reg 5, .bin .sub (.reg 7) (.reg 3), .reg 6, .reg 7] ;;
  .ret (.reg 8)

def labelsBase (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : ℕ :=
  b + 1 + (ExecutableMinCostFlowArray.module solver (b + 1)).length

def module (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : List Stmt :=
  body (b + 1) (labelsBase solver b) ::
    (ExecutableMinCostFlowArray.module solver (b + 1) ++ propagateLabelsModule (labelsBase solver b))

def program (solver : ExecutableMinCostFlow.Solver) : Program := ⟨module solver 0⟩

variable {solver : ExecutableMinCostFlow.Solver} {coins : ℕ → Bool}
  (execution : ExecutableEncodedArrayCall.Execution solver coins)
  (J : Circulation) (flow : Fin J.m → ℤ) (root : Fin J.n)

def contract (w outputBound C : ℕ) : Contract where
  pre args mem := ∃ input heap graph,
    args = [input, execution.input.length, heap, J.m,
      MinCostFlow.Num.base execution.limbWidth, graph, root.val] ∧
    (ExecutableEncodedArrayCall.contract execution w outputBound).pre
      [input, execution.input.length, heap, J.m, MinCostFlow.Num.base execution.limbWidth] mem ∧
    ListAt mem graph J.solverWords ∧ graph + J.solverWords.length ≤ heap ∧
    (∀ e, (J.cost e).natAbs ≤ C) ∧ (J.m + 1) * C < 2 ^ w ∧
    execution.guestEnd heap + outputBound + J.m + 5 + 5 * J.n + 6 * J.m < 2 ^ w ∧ 8 < 2 ^ w
  post args mem returned mem' :=
    let flowAddress := execution.outputBase (args.getD 2 0)
    let labelAddress := flowAddress + J.m
    labelNodes J.n labelAddress ≤ returned ∧ returned ≤ labelNodes J.n labelAddress + 6 * J.m ∧
    LabelStateAt mem' labelAddress returned (J.propagateLabels flow root).1 ∧
    ListAt mem' flowAddress execution.values ∧ ZeroFrom mem' returned ∧
    ∀ address < args.getD 2 0, mem' address = mem address
  cost _ _ := runnerScale solver.program *
      (execution.cost + execution.input.length + wordSize solver.wordConstant execution.input + 1) +
    80 * outputBound + 20 * J.m + 3000 * J.m + 1000

/-- Machine composition preserves the precise returned vector and traverses
it in the same final memory, with the summed measured instruction bound. -/
theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module solver b))
    (baseLarge : 1 < MinCostFlow.Num.base execution.limbWidth)
    (values_eq : execution.values = List.ofFn (fun e => (flow e).toNat))
    (nonnegative : ∀ e, 0 ≤ flow e) (outputBound C : ℕ)
    (lengthBound : execution.output.length ≤ outputBound) :
    MeetsContract w host b (contract execution J flow root w outputBound C) := by
  have arrayCall := ExecutableEncodedArrayCall.meetsContract execution (w := w)
    (hasAt_append_left (hasAt_tail installed)) baseLarge outputBound lengthBound
  have labelsInstalled : host.HasAt (labelsBase solver b) (propagateLabelsModule (labelsBase solver b)) :=
    hasAt_append_right (hasAt_tail installed)
  have labelsCall := propagateLabels_meetsContract (w := w) labelsInstalled C J flow root
  have values_length : execution.values.length = J.m := by rw [values_eq, List.length_ofFn]
  apply meetsContract_of_runs installed.head
  intro args mem pos hostCoins words pre
  obtain ⟨input, heap, graph, rfl, arrayPre, graphAt, graphBefore, costs, labelBudget, space, smallWords⟩ := pre
  have inputWord : input < 2 ^ w := words input (by simp)
  have lengthWord : execution.input.length < 2 ^ w := words _ (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  have countWord : J.m < 2 ^ w := words _ (by simp)
  have baseWord : MinCostFlow.Num.base execution.limbWidth < 2 ^ w := words _ (by simp)
  have graphWord : graph < 2 ^ w := words graph (by simp)
  have rootWord : root.val < 2 ^ w := words root.val (by simp)
  have valuesFit : ∀ value ∈ execution.values, value < 2 ^ w := by
    obtain ⟨_, _, _, _, _, _, _, _, fits, _, _⟩ := arrayPre
    exact fits
  have flowFits : ∀ e, 0 ≤ flow e ∧ (flow e).toNat < 2 ^ w := by
    intro e
    refine ⟨nonnegative e, valuesFit _ ?_⟩
    rw [values_eq]
    exact List.mem_ofFn.mpr ⟨e, rfl⟩
  have arrayEndWord : execution.outputBase heap + J.m < 2 ^ w := by
    dsimp only [Execution.outputBase]
    omega
  have arrayBaseWord : execution.outputBase heap < 2 ^ w := by omega
  have heapBeforeArray : heap ≤ execution.outputBase heap := by
    change heap ≤ heap + 1 + 2 ^ wordSize solver.wordConstant execution.input + execution.output.length
    calc
      heap ≤ heap + 1 := Nat.le_add_right _ _
      _ ≤ heap + 1 + 2 ^ wordSize solver.wordConstant execution.input := Nat.le_add_right _ _
      _ ≤ _ := Nat.le_add_right _ _
  apply runs_start_le
  unfold body
  refine runs_seq_call_le arrayCall
    (vs := [input, execution.input.length, heap, J.m, MinCostFlow.Num.base execution.limbWidth])
    (by eval_expr) (by wram_words) arrayPre ?_
  intro arrayEnd arrayMemory arrayPos arrayPost
  change arrayEnd = execution.outputBase heap + execution.values.length ∧
    ListAt arrayMemory (execution.outputBase heap) execution.values ∧
    (∀ address < heap, arrayMemory address = mem address) ∧ ZeroFrom arrayMemory arrayEnd at arrayPost
  rw [values_length] at arrayPost
  obtain ⟨arrayEnd_eq, arrayAt, arrayFrame, arrayZero⟩ := arrayPost
  subst arrayEnd
  have graphAt' : ListAt arrayMemory graph J.solverWords :=
    graphAt.of_agree_below graphBefore arrayFrame
  have flowAt : ListAt arrayMemory (execution.outputBase heap) (List.ofFn (fun e => (flow e).toNat)) := by
    rw [← values_eq]
    exact arrayAt
  refine runs_seq_call_le labelsCall
    (vs := [graph, execution.outputBase heap, root.val, execution.outputBase heap + J.m])
    (by eval_expr; simp [Expr.eval, BinOp.eval, startState, arrayBaseWord]) (by wram_words) ?_ ?_
  · refine ⟨graph, execution.outputBase heap, execution.outputBase heap + J.m, rfl,
      graphAt', flowAt, by omega, le_rfl, flowFits, costs, labelBudget, arrayZero, ?_, smallWords⟩
    dsimp only [Execution.outputBase]
    omega
  · intro returned finalMemory finalPos labelsPost
    change labelNodes J.n (execution.outputBase heap + J.m) ≤ returned ∧
      returned ≤ labelNodes J.n (execution.outputBase heap + J.m) + 6 * J.m ∧
      LabelStateAt finalMemory (execution.outputBase heap + J.m) returned (J.propagateLabels flow root).1 ∧
      ZeroFrom finalMemory returned ∧
      (∀ address < execution.outputBase heap + J.m, finalMemory address = arrayMemory address) at labelsPost
    obtain ⟨lower, upper, state, zero, frame⟩ := labelsPost
    have returnedWord : returned < 2 ^ w := by
      dsimp only [labelNodes, Execution.outputBase] at upper
      omega
    refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
    · change labelNodes J.n (execution.outputBase heap + J.m) ≤ returned ∧
        returned ≤ labelNodes J.n (execution.outputBase heap + J.m) + 6 * J.m ∧
        LabelStateAt finalMemory (execution.outputBase heap + J.m) returned (J.propagateLabels flow root).1 ∧
        ListAt finalMemory (execution.outputBase heap) execution.values ∧ ZeroFrom finalMemory returned ∧
        ∀ address < heap, finalMemory address = mem address
      refine ⟨lower, upper, state, ?_, zero, ?_⟩
      · exact arrayAt.of_agree_below (by rw [values_length]) frame
      · intro address beforeHeap
        exact (frame address (by omega)).trans (arrayFrame address beforeHeap)
    · simp only [contract, ExecutableEncodedArrayCall.contract, propagateLabelsContract,
        Expr.size_reg, Expr.size_bin, argsSize_cons, argsSize_nil, values_length]
      omega

end BuyAtBulkTight.Solver.ExecutableArrayLabels

#print axioms BuyAtBulkTight.Solver.ExecutableArrayLabels.meetsContract
