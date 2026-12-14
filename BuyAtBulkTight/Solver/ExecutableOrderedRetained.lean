import BuyAtBulkTight.Solver.ExecutableOrderedReturnBound

set_option autoImplicit false

/-! Bounds for every cell read by the observable first-flow descriptor.
They allow a subsequent allocation to retain the same flow array. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableOrderedRequest

open WordRAM MinCostFlow.Scaling.Machine ExecutableOrderedResponse

def FirstArrayBelow (n d heap limit : ℕ) (mem : ℕ → ℕ) : Prop :=
  splitEnd n d heap + 1 < limit ∧
  mem (splitEnd n d heap) + mem (splitEnd n d heap + 1) < limit ∧
  firstArray n d heap mem + (2 * n + d) ≤ limit ∧ heap ≤ firstArray n d heap mem

theorem FirstArrayBelow.preserve {n d heap limit : ℕ} {before after : ℕ → ℕ}
    (stored : FirstArrayBelow n d heap limit before)
    (frame : ∀ address < limit, after address = before address) :
    firstArray n d heap after = firstArray n d heap before ∧ FirstArrayBelow n d heap limit after := by
  obtain ⟨descriptorBound, inputBound, arrayBound, arrayLower⟩ := stored
  have first := frame (splitEnd n d heap) (by omega)
  have second := frame (splitEnd n d heap + 1) descriptorBound
  have pointer : firstArray n d heap after = firstArray n d heap before := by
    simp only [firstArray, first, second]
    exact frame _ inputBound
  exact ⟨pointer, descriptorBound, by simpa only [first, second] using inputBound,
    by simpa only [pointer] using arrayBound, by simpa only [pointer] using arrayLower⟩

variable {n d : ℕ} {G : SimpleGraph (Fin n)} (dartOrder : G.Dart ≃ Fin d) (input : Request G)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance retainedDecidableEq : DecidableEq (Fin n) := Classical.decEq _
local instance retainedDecidableRel : DecidableRel G.Adj := Classical.decRel _

theorem post_firstArray_below (w C coefficient directed heap returned : ℕ) (before after : ℕ → ℕ)
    (post : (contract dartOrder input solver coins w C).post
      [coefficient, n, directed, d, input.source.val, input.target.val, input.M, heap] before returned after)
    (bound : firstArrayEnd dartOrder input solver coins heap ≤ returned) :
    FirstArrayBelow n d heap returned after := by
  obtain ⟨builtMemory, builtFrame, preparedPost⟩ := post
  let N := input.network dartOrder
  let P := N.perturbed (2 * input.M)
  let D := splitEnd n d heap
  let S := ExecutableFirstCanonicalInput.inputStart N (2 * input.M) input.M
    (sourceVertex dartOrder input) (targetVertex dartOrder input) D
  let H := ExecutablePreparedRequest.inputEnd N (2 * input.M) input.M
    (sourceVertex dartOrder input) (targetVertex dartOrder input) D
  let F := ExecutableMinCostFlowArray.outputBase solver P coins H
  have startAt : after D = S := preparedPost.2.1
  have lengthAt : after (D + 1) = P.toInstance.encode.length := preparedPost.2.2.1
  have pointerAt : after H = F := preparedPost.2.2.2.2.2.1
  have inputPosition : after D + after (D + 1) = H := by rw [startAt, lengthAt]; rfl
  have arrayPosition : firstArray n d heap after = F := by
    change after (after D + after (D + 1)) = F
    rw [inputPosition]
    exact pointerAt
  have descriptorBefore : D + 1 < H := by
    have length := ExecutableFirstRecordBuilder.recordWords_length N.toInstance.n
      (N.vertexEquiv (sourceVertex dartOrder input)).val (N.vertexEquiv (targetVertex dartOrder input)).val
      input.M (2 * input.M) (ExecutableFirstInputLayout.originalArcs N)
    change D + 1 < D + (ExecutableFirstCanonicalInput.recordWords N (2 * input.M) input.M
      (sourceVertex dartOrder input) (targetVertex dartOrder input)).length + P.toInstance.encode.length
    dsimp only [ExecutableFirstCanonicalInput.recordWords]
    omega
  have inputBefore : H < F := by
    change H < H + 1 + 2 ^ wordSize solver.wordConstant P.toInstance.encode +
      (solver.execution P coins).output.length
    exact (Nat.lt_succ_self H).trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have arcs : P.toInstance.m = 2 * n + d := by
    simpa only [FiniteNetwork.toInstance_m] using network_arcs dartOrder input
  change F + P.toInstance.m ≤ returned at bound
  refine ⟨descriptorBefore.trans (inputBefore.trans_le (by omega)), ?_, ?_, ?_⟩
  · change after D + after (D + 1) < returned
    rw [inputPosition]
    omega
  · rw [arrayPosition, ← arcs]
    exact bound
  · rw [arrayPosition]
    have heapBefore : heap ≤ D := by dsimp only [D, splitEnd]; omega
    exact heapBefore.trans ((by omega : D ≤ H).trans inputBefore.le)

end BuyAtBulkTight.Solver.ExecutableOrderedRequest

namespace BuyAtBulkTight.Solver.ExecutableOrderedStorage

open WordRAM MinCostFlow.Scaling.Machine ExecutableOrderedResponse ExecutableOrderedRequest

variable {n d : ℕ} {G : SimpleGraph (Fin n)} (dartOrder : G.Dart ≃ Fin d) (input : Request G)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance retainedStorageDecidableEq : DecidableEq (Fin n) := Classical.decEq _
local instance retainedStorageDecidableRel : DecidableRel G.Adj := Classical.decRel _

/-- The uniform request bound retains all first-flow descriptor and array
addresses needed by a following pass, for this very returned flow. -/
theorem uniform_retained_meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (ExecutableOrderedRequest.module solver b))
    (B : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) :
    MeetsContract w host b
      { pre := arraysPre dartOrder input solver B w
        post := fun args before returned after =>
          Output dartOrder input solver coins w (args.getD 7 0) returned before after ∧
          splitEnd n d (args.getD 7 0) ≤ returned ∧
          returned ≤ finalEnd solver.wordConstant n d input.M B (args.getD 7 0) ∧
          FirstArrayBelow n d (args.getD 7 0) returned after
        cost := fun _ _ => instructionBound solver n d input.M B } := by
  have original := ExecutableOrderedRequest.retained_meetsContract dartOrder input solver coins
    (w := w) installed (2 * B)
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ :=
    original args mem pos hostCoins words (pre_of_arrays dartOrder input solver coins B w hb ha pre)
  have bounded := bound.trans (cost_le solver dartOrder input coins B w hb ha args mem)
  obtain ⟨coefficient, directed, heap, rfl, _⟩ := pre
  obtain ⟨⟨post, lower, upper⟩, firstBound⟩ := post
  exact ⟨body, bodyAt, outcome, finalState, cost, run,
    ⟨post_output dartOrder input solver coins w (2 * B) coefficient directed heap
        outcome.value mem finalState.mem post, lower,
      upper.trans (allocation_le dartOrder input solver coins B heap hb ha),
      post_firstArray_below dartOrder input solver coins w (2 * B) coefficient directed heap
        outcome.value mem finalState.mem post firstBound⟩, bounded⟩

end BuyAtBulkTight.Solver.ExecutableOrderedStorage

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedStorage.uniform_retained_meetsContract
