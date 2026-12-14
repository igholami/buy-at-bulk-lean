import BuyAtBulkTight.Solver.ExecutableCanonicalInput
import BuyAtBulkTight.Solver.ExecutableRecoveredArrayLabels

set_option autoImplicit false

/-!
# The native second call from field records through recovered labels

The procedure computes the canonical encoding from the fixed field records,
loads its computed limb width, runs the same fixed MCF/decoder, and traverses
the returned arc array. The encoder and solver share one memory state.

The graph-specific field records and five-word adjacency records are inputs
to this procedure. Their construction, the first MCF call, and final price
arithmetic are separate operations. The contract charges every instruction
from these records through the actual recovered-potential table.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableRecordRecovery

open WordRAM MinCostFlow MinCostFlow.Scaling MinCostFlow.Scaling.Machine
open ExecutableInputLayout ExecutableMinCostFlow
open ExecutableRecoveredArrayLabels

/-- Arguments `[records, numberOfFields, heap, graph, arcs, root]`. -/
def body (encoder recovery : ℕ) : Stmt :=
  .call 6 encoder [.reg 0, .reg 1, .reg 2] ;;
  .assign 7 (.load (.reg 2)) ;;
  .call 8 recovery [.reg 2, .bin .sub (.reg 6) (.reg 2), .reg 6, .reg 4,
    .bin .shiftLeft (.const 1) (.reg 7), .reg 3, .reg 5] ;;
  .ret (.reg 8)

def recoveryBase (b : ℕ) : ℕ := b + 1 + (ExecutableCanonicalInput.module (b + 1)).length

def module (solver : ExecutableMinCostFlow.Solver) (b : ℕ) : List Stmt :=
  body (b + 1) (recoveryBase b) ::
    (ExecutableCanonicalInput.module (b + 1) ++ ExecutableArrayLabels.module solver (recoveryBase b))

def program (solver : ExecutableMinCostFlow.Solver) : Program := ⟨module solver 0⟩

variable (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
  {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A) (f : A → ℝ)

abbrev inputInstance := ExecutableFinNetworkEncoding.toInstance (N.recoveryNetwork f)

def contract (w C : ℕ) : Contract where
  pre args mem := ∃ records heap graph,
    args = [records, (instanceTokens (inputInstance N f)).length, heap, graph,
      (N.recoveryGraph f).m, N.toInstance.n] ∧
    (ExecutableCanonicalInput.contract w (inputInstance N f)).pre
      [records, (instanceTokens (inputInstance N f)).length, heap] mem ∧
    ListAt mem graph (N.recoveryGraph f).solverWords ∧
    graph + (N.recoveryGraph f).solverWords.length ≤ heap ∧ ZeroFrom mem heap ∧
    (∀ a, (N.cost a).natAbs ≤ C) ∧
    ((N.recoveryGraph f).m + 1) * C < 2 ^ w ∧
    heap + (inputInstance N f).encode.length +
      2 ^ (wordSize solver.wordConstant (inputInstance N f).encode + 1) + 2 ≤ 2 ^ w ∧
    (execution solver coins N f).guestEnd (heap + (inputInstance N f).encode.length) +
      outputBound N f + (N.recoveryGraph f).m + 5 +
      5 * (N.recoveryGraph f).n + 6 * (N.recoveryGraph f).m < 2 ^ w ∧ 8 < 2 ^ w
  post args mem returned mem' :=
    let start := (execution solver coins N f).outputBase
      (args.getD 2 0 + (inputInstance N f).encode.length)
    labelNodes (N.recoveryGraph f).n (start + (N.recoveryGraph f).m) ≤ returned ∧
    returned ≤ labelNodes (N.recoveryGraph f).n (start + (N.recoveryGraph f).m) + 6 * (N.recoveryGraph f).m ∧
    SignedTableAt mem' (labelLabels (start + (N.recoveryGraph f).m))
      (fun v : Fin N.toInstance.n =>
        N.recoveredPotential f (routingResult solver coins N f).flow (N.vertexEquiv.symm v)) ∧
    ListAt mem' start (execution solver coins N f).values ∧ ZeroFrom mem' returned ∧
    ∀ address < args.getD 2 0, mem' address = mem address
  cost _ _ := ExecutableCanonicalInput.instructionBound (inputInstance N f) +
    runnerScale solver.program *
      ((execution solver coins N f).cost + (inputInstance N f).encode.length +
        wordSize solver.wordConstant (inputInstance N f).encode + 1) +
    80 * outputBound N f + 20 * (N.recoveryGraph f).m + 3000 * (N.recoveryGraph f).m + 1200

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module solver b)) (C : ℕ) :
    MeetsContract w host b (contract solver coins N f w C) := by
  have encoderInstalled := hasAt_append_left (hasAt_tail installed)
  have recoveryInstalled : host.HasAt (recoveryBase b) (ExecutableArrayLabels.module solver (recoveryBase b)) :=
    hasAt_append_right (hasAt_tail installed)
  have recoveryCall := ExecutableRecoveredArrayLabels.meetsContract solver coins N f
    (w := w) recoveryInstalled C
  let I := inputInstance N f
  let X := execution solver coins N f
  let J := N.recoveryGraph f
  have valuesLength : X.values.length = J.m := List.length_ofFn
  apply meetsContract_of_runs installed.head
  intro args mem pos hostCoins words pre
  obtain ⟨records, heap, graph, rfl, encoderPre, graphAt, graphBefore, zero,
    costs, labelBudget, simulatorBudget, space, smallWords⟩ := pre
  change ∀ a ∈ [records, (instanceTokens I).length, heap, graph, J.m, N.toInstance.n],
    a < 2 ^ w at words
  change X.guestEnd (heap + I.encode.length) + outputBound N f + J.m + 5 +
    5 * J.n + 6 * J.m < 2 ^ w at space
  have encoderCall := ExecutableCanonicalInput.meetsContract
    (by omega : 3 < 2 ^ w) encoderInstalled I
  have recordWord : records < 2 ^ w := words records (by simp)
  have countWord : (instanceTokens I).length < 2 ^ w := words _ (by simp)
  have heapWord : heap < 2 ^ w := words heap (by simp)
  have graphWord : graph < 2 ^ w := words graph (by simp)
  have arcsWord : J.m < 2 ^ w := words _ (by simp)
  have rootWord : N.toInstance.n < 2 ^ w := words _ (by simp)
  have encoderNumeric : heap + I.encode.length < 2 ^ w ∧ 2 ^ I.limbWidth < 2 ^ w := by
    obtain ⟨otherInput, otherOutput, arguments, _, _, encodedSpace, _, baseWord, _⟩ := encoderPre
    have positions : records = otherInput ∧ heap = otherOutput := by simpa using arguments
    rw [positions.2]
    exact ⟨encodedSpace, baseWord⟩
  have encodedSpace := encoderNumeric.1
  have baseWord := encoderNumeric.2
  have inputLengthWord : I.encode.length < 2 ^ w := by omega
  have inputEndWord : heap + I.encode.length < 2 ^ w := encodedSpace
  have widthWord : I.limbWidth < 2 ^ w :=
    Nat.lt_two_pow_self.trans baseWord
  have shiftedWord : 1 <<< I.limbWidth < 2 ^ w := by
    simpa only [Nat.shiftLeft_eq, Nat.one_mul] using baseWord
  have vertexWord : J.n < 2 ^ w := by
    omega
  have valuesFit : ∀ value ∈ X.values, value < 2 ^ w := by
    apply ExecutableFinMinCostFlow.array_values_fit solver (N.recoveryNetwork f) coins
      (recoverySeed N f) (fun _ => rfl) J.n
    · intro e
      change (((N.recoveryGraph f).capacity e : ℤ).natAbs) ≤ N.toInstance.n + 1
      simpa only [Int.natAbs_natCast, FiniteNetwork.toInstance_n] using
        (N.recoveryGraph_bounds f).2.2 e
    · exact vertexWord
  apply runs_start_le
  unfold body
  refine runs_seq_call_le encoderCall (vs := [records, (instanceTokens I).length, heap])
    (by eval_expr) (by wram_words) encoderPre ?_
  intro inputEnd encodedMemory encodedPos encodedPost
  change inputEnd = heap + I.encode.length ∧ ListAt encodedMemory heap I.encode ∧
    (∀ address, address < heap ∨ heap + I.encode.length ≤ address →
      encodedMemory address = mem address) at encodedPost
  obtain ⟨inputEnd_eq, encodedAt, encoderFrame⟩ := encodedPost
  subst inputEnd
  have widthAt : encodedMemory heap = I.limbWidth := (listAt_cons.mp encodedAt).1
  have graphAt' : ListAt encodedMemory graph J.solverWords :=
    graphAt.of_agree_below graphBefore (fun address before => encoderFrame address (Or.inl before))
  have encodedZero : ZeroFrom encodedMemory (heap + I.encode.length) := by
    intro address after
    rw [encoderFrame address (Or.inr after)]
    exact zero address (by omega)
  refine runs_seq_assign_le (v := I.limbWidth) (by eval_expr) ?_
  refine runs_seq_call_le recoveryCall
    (vs := [heap, I.encode.length, heap + I.encode.length, J.m, 2 ^ I.limbWidth, graph, N.toInstance.n])
    (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, Nat.shiftLeft_eq,
      baseWord, inputLengthWord, widthWord, show 1 < 2 ^ w by omega]) (by wram_words) ?_ ?_
  · refine ⟨heap, heap + I.encode.length, graph, rfl, ?_, graphAt', by omega,
      N.recoveryGraph_costsBounded f C costs, labelBudget, space, smallWords⟩
    refine ⟨heap, heap + I.encode.length, ?_, encodedAt, le_rfl, encodedZero,
      simulatorBudget, ?_, valuesFit, baseWord, by omega⟩
    · change [heap, I.encode.length, heap + I.encode.length, J.m, 2 ^ I.limbWidth] =
        [heap, I.encode.length, heap + I.encode.length, X.values.length, 2 ^ I.limbWidth]
      rw [valuesLength]
    · rw [valuesLength]
      change X.guestEnd (heap + I.encode.length) + outputBound N f + J.m < 2 ^ w
      omega
  · intro returned finalMemory finalPos post
    have lower := post.1.1
    have upper := post.1.2.1
    have table := post.2
    have vector := post.1.2.2.2.1
    have fresh := post.1.2.2.2.2.1
    have frame := post.1.2.2.2.2.2
    change labelNodes J.n (X.outputBase (heap + I.encode.length) + J.m) ≤ returned at lower
    change returned ≤ labelNodes J.n (X.outputBase (heap + I.encode.length) + J.m) + 6 * J.m at upper
    have outputLength := output_length_le solver coins N f
    change X.output.length ≤ outputBound N f at outputLength
    have returnedWord : returned < 2 ^ w := by
      dsimp only [labelNodes, ExecutableEncodedArrayCall.Execution.outputBase] at upper
      omega
    refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
    · refine ⟨lower, upper, table, vector, fresh, ?_⟩
      intro address beforeHeap
      change address < heap at beforeHeap
      exact (frame address (by change address < heap + I.encode.length; omega)).trans
        (encoderFrame address (Or.inl beforeHeap))
    · have executionInput : (execution solver coins N f).input = (inputInstance N f).encode := rfl
      simp only [contract, ExecutableCanonicalInput.contract,
        ExecutableRecoveredArrayLabels.contract, ExecutableArrayLabels.contract,
        Expr.size_reg, Expr.size_bin, Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil,
        I, J, executionInput]
      omega

theorem program_meetsContract (w C : ℕ) :
    MeetsContract w (program solver) 0 (contract solver coins N f w C) :=
  meetsContract solver coins N f (hasAt_self (module solver 0)) C

end BuyAtBulkTight.Solver.ExecutableRecordRecovery

namespace BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

open WordRAM MinCostFlow.Scaling.Machine
open ExecutableRecoveredArrayLabels ExecutableRecordRecovery

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance : DecidableEq V := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _

/-- Starting from the constructed native field records, this program's
actual signed output table is the potential of the same two-call result. -/
theorem record_machine_contract (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (path : G.Path s t) (calls w C : ℕ) :
    let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
    let N := splitNetwork G M x buying rental s t
    let raw := fun a => (result.first.flow a : ℝ)
    let certified := ExecutableRecordRecovery.contract solver coins N raw w C
    MeetsContract w (ExecutableRecordRecovery.program solver) 0
      { pre := certified.pre
        post := fun args mem returned mem' => certified.post args mem returned mem' ∧
          SignedTableAt mem'
            (labelLabels ((execution solver coins N raw).outputBase
              (args.getD 2 0 + (inputInstance N raw).encode.length) + (N.recoveryGraph raw).m))
            (fun v : Fin N.toInstance.n => result.potential (N.vertexEquiv.symm v))
        cost := certified.cost } := by
  dsimp only
  let result := (runWithState G solver coins hM x hx grid buying rental path calls).1
  let N := splitNetwork G M x buying rental s t
  let raw := fun a => (result.first.flow a : ℝ)
  have original := ExecutableRecordRecovery.program_meetsContract solver coins N raw w C
  have sameRouting := runWithState_routing_eq G solver coins hM x hx grid buying rental path calls
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ :=
    original args mem pos hostCoins words pre
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ⟨post, ?_⟩, bound⟩
  change SignedTableAt finalState.mem
    (labelLabels ((execution solver coins N raw).outputBase
      (args.getD 2 0 + (inputInstance N raw).encode.length) + (N.recoveryGraph raw).m))
    (fun v : Fin N.toInstance.n => N.recoveredPotential raw result.second.flow (N.vertexEquiv.symm v))
  change result.second = routingResult solver coins N raw at sameRouting
  rw [sameRouting]
  exact post.2.2.1

end BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native

#print axioms BuyAtBulkTight.Solver.ExecutableRecordRecovery.meetsContract
#print axioms BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Native.record_machine_contract
