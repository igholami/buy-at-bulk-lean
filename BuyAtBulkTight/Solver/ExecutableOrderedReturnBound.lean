import BuyAtBulkTight.Solver.ExecutableOrderedAllocation
import BuyAtBulkTight.Solver.ExecutableOrderedInstructions

set_option autoImplicit false

/-! Uniform bounds on the actual returned heap pointer, retained through
the complete request execution for allocation by a following pass. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableOrderedStorage

open WordRAM MinCostFlow MinCostFlow.Scaling MinCostFlow.Scaling.Machine
open ExecutableNetworkBounds ExecutableOrderedResponse ExecutableOrderedRequest
open ExecutableRecoveredArrayLabels ExecutableRecordRecovery

variable {n d : ℕ} {G : SimpleGraph (Fin n)} (dartOrder : G.Dart ≃ Fin d) (input : Request G)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance returnBoundDecidableEq : DecidableEq (Fin n) := Classical.decEq _
local instance returnBoundDecidableRel : DecidableRel G.Adj := Classical.decRel _

theorem allocation_le (B heap : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) :
    ExecutableOrderedRequest.allocationBound dartOrder input solver coins heap ≤
      finalEnd solver.wordConstant n d input.M B heap := by
  let N := input.network dartOrder
  let P := N.perturbed (2 * input.M)
  let f := (first dartOrder input solver coins).flow
  let raw := fun a => (f a : ℝ)
  let J := N.recoveryGraph raw
  let I := inputInstance N raw
  let X := execution solver coins N raw
  let H := ExecutablePreparedRequest.inputEnd N (2 * input.M) input.M
    (sourceVertex dartOrder input) (targetVertex dartOrder input) (splitEnd n d heap)
  let F := ExecutableTwoCallPrices.firstEnd N (2 * input.M) solver coins H
  let Q := ExecutableResidualOutput.inputEnd N f F
  have vertices : N.toInstance.n = 2 * n := network_vertices dartOrder input
  have arcs : N.toInstance.m = 2 * n + d := network_arcs dartOrder input
  have pVertices : P.toInstance.n = 2 * n := vertices
  have pArcs : P.toInstance.m = 2 * n + d := by
    simpa only [FiniteNetwork.toInstance_m] using arcs
  have jVertices : J.n = 2 * n + 1 := recovery_vertices dartOrder input raw
  have jArcs : J.m = 6 * n + 2 * d := recovery_arcs dartOrder input raw
  have inputs₁ := first_input_bounds dartOrder input B hb ha
  have inputs₂ := second_input_bounds dartOrder input B hb ha raw
  have bits₁ : P.toInstance.bitLength ≤ firstBits n d input.M B := inputs₁.bit_length
  have bits₂ : I.bitLength ≤ secondBits n d B := inputs₂.bit_length
  have length₁ : P.toInstance.encode.length ≤ firstLength n d input.M B := inputs₁.encoded_length
  have length₂ : I.encode.length ≤ secondLength n d B := inputs₂.encoded_length
  have width₁ : wordSize solver.wordConstant P.toInstance.encode ≤
      firstWidth solver.wordConstant n d input.M B := inputs₁.word_size _
  have width₂ : wordSize solver.wordConstant I.encode ≤
      secondWidth solver.wordConstant n d B := inputs₂.word_size _
  have region₁ : 2 ^ wordSize solver.wordConstant P.toInstance.encode ≤
      2 ^ firstWidth solver.wordConstant n d input.M B := Nat.pow_le_pow_right (by decide) width₁
  have region₂ : 2 ^ wordSize solver.wordConstant I.encode ≤
      2 ^ secondWidth solver.wordConstant n d B := Nat.pow_le_pow_right (by decide) width₂
  have firstRecord : (ExecutableFirstCanonicalInput.recordWords N (2 * input.M) input.M
      (sourceVertex dartOrder input) (targetVertex dartOrder input)).length =
      6 + 15 * (2 * n + d) + 3 * (2 * n) := by
    rw [ExecutableFirstCanonicalInput.recordWords, ExecutableFirstRecordBuilder.recordWords_length,
      ExecutableFirstInputLayout.originalArcs_length, vertices, arcs]
  have firstHeap : H ≤ firstInputEnd n d input.M B heap := by
    dsimp only [H, ExecutablePreparedRequest.inputEnd, ExecutableFirstCanonicalInput.inputStart,
      firstInputEnd]
    rw [firstRecord]
    exact Nat.add_le_add_left length₁ _
  have output₁ : (solver.execution P coins).output.length ≤ firstOutputLength n d input.M := by
    have bound := ExecutableOutputFlow.method_output_length_le P solver coins
      (input.feasible dartOrder) (input.zero_lower dartOrder) (2 * input.M) (input.upper_natAbs dartOrder)
    simpa only [pArcs, firstOutputLength] using bound
  have firstArray : F ≤ firstArrayEnd solver.wordConstant n d input.M B heap := by
    dsimp only [F, ExecutableTwoCallPrices.firstEnd, ExecutableMinCostFlowArray.outputBase,
      firstArrayEnd]
    change H + 1 + 2 ^ wordSize solver.wordConstant P.toInstance.encode +
      (solver.execution P coins).output.length + P.toInstance.m ≤ _
    rw [pArcs]
    omega
  have graphLength : J.solverWords.length = 2 + 5 * (6 * n + 2 * d) := by
    rw [Circulation.solverWords_length, jArcs]
  have recoveryRecord : (ExecutableRecoveryRecordBuilder.recordWords N raw).length =
      9 + 15 * (6 * n + 2 * d) + 3 * (2 * n) := by
    rw [ExecutableRecoveryRecordBuilder.recordWords, ExecutableRecoveryFields.native_record_length,
      vertices, jArcs]
  have secondHeap : Q ≤ secondInputEnd solver.wordConstant n d input.M B heap := by
    dsimp only [Q, ExecutableResidualOutput.inputEnd, secondInputEnd]
    change F + J.solverWords.length + (ExecutableRecoveryRecordBuilder.recordWords N raw).length +
      I.encode.length ≤ _
    rw [graphLength, recoveryRecord]
    omega
  have output₂ : X.output.length ≤ secondOutputLength n d := by
    have bound := output_length_le solver coins N raw
    change X.output.length ≤ 1 + J.m * integerWords J.n at bound
    rw [jVertices, jArcs] at bound
    exact bound
  change labelNodes J.n (X.outputBase Q + J.m) + 6 * J.m + 1 + n ≤ _
  change Q + 1 + 2 ^ wordSize solver.wordConstant I.encode + X.output.length +
    J.m + 3 + 5 * J.n + 6 * J.m + 1 + n ≤ _
  rw [jVertices, jArcs]
  dsimp only [finalEnd]
  omega

/-- The exact physical return pointer lies between the producer's end
and the uniform final allocation bound, for the same actual response. -/
theorem uniform_allocated_meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (ExecutableOrderedRequest.module solver b))
    (B : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) :
    MeetsContract w host b
      { pre := arraysPre dartOrder input solver B w
        post := fun args before returned after =>
          Output dartOrder input solver coins w (args.getD 7 0) returned before after ∧
          splitEnd n d (args.getD 7 0) ≤ returned ∧
          returned ≤ finalEnd solver.wordConstant n d input.M B (args.getD 7 0)
        cost := fun _ _ => instructionBound solver n d input.M B } := by
  have original := ExecutableOrderedRequest.allocated_meetsContract dartOrder input solver coins
    (w := w) installed (2 * B)
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ :=
    original args mem pos hostCoins words (pre_of_arrays dartOrder input solver coins B w hb ha pre)
  have bounded := bound.trans (cost_le solver dartOrder input coins B w hb ha args mem)
  obtain ⟨coefficient, directed, heap, rfl, _⟩ := pre
  obtain ⟨post, lower, upper⟩ := post
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ?_, bounded⟩
  exact ⟨post_output dartOrder input solver coins w (2 * B) coefficient directed heap
      outcome.value mem finalState.mem post, lower,
    upper.trans (allocation_le dartOrder input solver coins B heap hb ha)⟩

end BuyAtBulkTight.Solver.ExecutableOrderedStorage

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedStorage.allocation_le
#print axioms BuyAtBulkTight.Solver.ExecutableOrderedStorage.uniform_allocated_meetsContract
