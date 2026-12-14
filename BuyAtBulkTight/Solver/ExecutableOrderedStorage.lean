import BuyAtBulkTight.Solver.ExecutableOrderedRequestOutput
import BuyAtBulkTight.Solver.ExecutableOrderedMagnitude
import BuyAtBulkTight.Solver.ExecutableLayoutMagnitude

set_option autoImplicit false

/-!
# Uniform storage for the complete ordered request program

The envelope counts the producer's records, both canonical input arrays,
both host simulation regions, decoded arc arrays, the recovery traversal,
its observable pointer, and the final price array. Its parameters are the
original vertex/dart counts, denominator, retained coefficient bound,
fixed solver word constant, and starting heap. It contains no selected
flow, potential or execution-dependent size.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableOrderedStorage

open WordRAM MinCostFlow MinCostFlow.Scaling MinCostFlow.Scaling.Machine
open ExecutableNetworkBounds ExecutableOrderedResponse ExecutableOrderedRequest
open ExecutableRecoveredArrayLabels ExecutableRecordRecovery ExecutableLayoutMagnitude

/-- The encoded lengths and widths use the actual proved input bounds. -/
def firstBits (n d M B : ℕ) : ℕ :=
  bitBound (2 * n) (2 * n + d) (2 * M) (orderedFirstCostBound n d M B) M

def firstLength (n d M B : ℕ) : ℕ :=
  lengthBound (2 * n) (2 * n + d) (2 * M) (orderedFirstCostBound n d M B) M

def firstWidth (constant n d M B : ℕ) : ℕ :=
  wordBound constant (2 * n) (2 * n + d) (2 * M) (orderedFirstCostBound n d M B) M

def secondBits (n d B : ℕ) : ℕ :=
  bitBound (2 * n + 1) (6 * n + 2 * d) (2 * n + 1) (2 * B) (2 * n + 1)

def secondLength (n d B : ℕ) : ℕ :=
  lengthBound (2 * n + 1) (6 * n + 2 * d) (2 * n + 1) (2 * B) (2 * n + 1)

def secondWidth (constant n d B : ℕ) : ℕ :=
  wordBound constant (2 * n + 1) (6 * n + 2 * d) (2 * n + 1) (2 * B) (2 * n + 1)

def firstOutputLength (n d M : ℕ) : ℕ := 1 + (2 * n + d) * integerWords (2 * M)
def secondOutputLength (n d : ℕ) : ℕ := 1 + (6 * n + 2 * d) * integerWords (2 * n + 1)

/-- Space through the complete first canonical input. -/
def firstInputEnd (n d M B heap : ℕ) : ℕ :=
  splitEnd n d heap + (6 + 15 * (2 * n + d) + 3 * (2 * n)) + firstLength n d M B

/-- Space through the decoded first-flow array. -/
def firstArrayEnd (constant n d M B heap : ℕ) : ℕ :=
  firstInputEnd n d M B heap + 1 + 2 ^ firstWidth constant n d M B +
    firstOutputLength n d M + (2 * n + d)

/-- Space through the canonical recovery input. -/
def secondInputEnd (constant n d M B heap : ℕ) : ℕ :=
  firstArrayEnd constant n d M B heap + (2 + 5 * (6 * n + 2 * d)) +
    (9 + 15 * (6 * n + 2 * d) + 3 * (2 * n)) + secondLength n d B

/-- Space through traversal, the stored label pointer and every price. -/
def finalEnd (constant n d M B heap : ℕ) : ℕ :=
  secondInputEnd constant n d M B heap + 1 + 2 ^ secondWidth constant n d B +
    secondOutputLength n d + (6 * n + 2 * d) + 5 + 5 * (2 * n + 1) +
    6 * (6 * n + 2 * d) + 1 + n

/-- Scalar magnitudes used by the record writers and signed-label scan. -/
def scalarBound (n d M B : ℕ) : ℕ :=
  20 + 2 * n + (2 * n + d) + 2 * M + 2 * B + M +
    (2 * M * (2 * n + d) + 1) + orderedFirstCostBound n d M B +
    2 * firstBits n d M B + 2 * secondBits n d B +
    (6 * n + 2 * d + 1) * (2 * B) + (8 * n * B + B) +
    (2 * n + 1) + (6 * n + 2 * d)

/-- A single uniform upper bound on every scalar and allocated address. -/
def storageBound (constant n d M B heap : ℕ) : ℕ :=
  scalarBound n d M B +
    (firstInputEnd n d M B heap + 2 * 2 ^ firstWidth constant n d M B + 2) +
    (secondInputEnd constant n d M B heap + 2 * 2 ^ secondWidth constant n d B + 2) +
    finalEnd constant n d M B heap

variable {n d : ℕ} {G : SimpleGraph (Fin n)} (dartOrder : G.Dart ≃ Fin d) (input : Request G)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance : DecidableEq (Fin n) := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _

/-- Discharge every scalar/allocation premise of the complete request
from one uniform host-memory bound. -/
theorem budget (B w coefficient heap : ℕ)
    (hb : ∀ v, (input.buying v).natAbs ≤ B) (ha : ∀ v, (input.rental v).natAbs ≤ B)
    (space : storageBound solver.wordConstant n d input.M B heap < 2 ^ w) :
    ExecutableOrderedRequest.Budget dartOrder input solver coins w (2 * B) coefficient heap := by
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
  have double₁ : 2 ^ (wordSize solver.wordConstant P.toInstance.encode + 1) ≤
      2 * 2 ^ firstWidth solver.wordConstant n d input.M B := by
    simpa only [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left 2 region₁
  have double₂ : 2 ^ (wordSize solver.wordConstant I.encode + 1) ≤
      2 * 2 ^ secondWidth solver.wordConstant n d B := by
    simpa only [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left 2 region₂
  have scalarSpace : scalarBound n d input.M B < 2 ^ w := by
    exact lt_of_le_of_lt (by unfold storageBound; omega) space
  have firstSpace : firstInputEnd n d input.M B heap +
      2 * 2 ^ firstWidth solver.wordConstant n d input.M B + 2 < 2 ^ w := by
    exact lt_of_le_of_lt (by unfold storageBound; omega) space
  have secondSpace : secondInputEnd solver.wordConstant n d input.M B heap +
      2 * 2 ^ secondWidth solver.wordConstant n d B + 2 < 2 ^ w := by
    exact lt_of_le_of_lt (by unfold storageBound; omega) space
  have finalSpace : finalEnd solver.wordConstant n d input.M B heap < 2 ^ w := by
    exact lt_of_le_of_lt (by unfold storageBound; omega) space
  have costs := network_costs dartOrder input B hb ha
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
  have bound₂ : outputBound N raw = secondOutputLength n d := by
    change 1 + J.m * integerWords J.n = _
    rw [jVertices, jArcs]
    rfl
  have finalAllocation : X.guestEnd Q + outputBound N raw + J.m + 5 +
      5 * J.n + 6 * J.m + 1 + n ≤ finalEnd solver.wordConstant n d input.M B heap := by
    change Q + 1 + 2 ^ wordSize solver.wordConstant I.encode + outputBound N raw +
      J.m + 5 + 5 * J.n + 6 * J.m + 1 + n ≤ _
    rw [bound₂, jVertices, jArcs]
    dsimp only [finalEnd]
    omega
  have small : 8 < 2 ^ w := by dsimp only [scalarBound] at scalarSpace; omega
  have capacityWord : 2 * input.M < 2 ^ w := by dsimp only [scalarBound] at scalarSpace; omega
  have base₁ : 2 ^ P.toInstance.limbWidth < 2 ^ w := by
    have bound := (limb_base_le P.toInstance).trans (Nat.mul_le_mul_left 2 bits₁)
    dsimp only [scalarBound] at scalarSpace
    omega
  have base₂ : 2 ^ I.limbWidth < 2 ^ w := by
    have bound := (limb_base_le I).trans (Nat.mul_le_mul_left 2 bits₂)
    dsimp only [scalarBound] at scalarSpace
    omega
  have originalWords : ∀ value ∈ ExecutableFirstRecordBuilder.inputWords N.toInstance.n
      (ExecutableFirstInputLayout.originalArcs N), value < 2 ^ w := by
    intro value member
    have bound := original_words_le N (2 * input.M) (2 * B) (input.upper_natAbs dartOrder)
      costs value member
    rw [vertices, arcs] at bound
    dsimp only [scalarBound] at scalarSpace
    omega
  have multiplier : ExecutableFirstRecordBuilder.multiplier (2 * input.M)
      (ExecutableFirstInputLayout.originalArcs N) = 2 * input.M * (2 * n + d) + 1 := by
    rw [ExecutableFirstRecordBuilder.multiplier, ExecutableFirstInputLayout.originalArcs_length, arcs]
  have continuation : ExecutableTwoCallBudget.Budget N (2 * input.M) solver coins
      (input.feasible dartOrder) w (2 * B) input.M (queries dartOrder input coefficient) H := by
    constructor
    · change H + 2 ^ (wordSize solver.wordConstant P.toInstance.encode + 1) + 2 ≤ 2 ^ w
      omega
    · change H + 1 + 2 ^ wordSize solver.wordConstant P.toInstance.encode +
        (1 + P.toInstance.m * integerWords (2 * input.M)) + P.toInstance.m < 2 ^ w
      rw [pArcs]
      have bound : firstArrayEnd solver.wordConstant n d input.M B heap ≤
          finalEnd solver.wordConstant n d input.M B heap := by
        dsimp only [finalEnd, secondInputEnd]
        omega
      dsimp only [firstArrayEnd, firstOutputLength] at bound
      omega
    · exact capacityWord
    · exact base₁
    · omega
    · apply query_fits dartOrder input solver coins B w coefficient hb ha
      · dsimp only [scalarBound] at scalarSpace; omega
      · exact capacityWord
    · rw [vertices]; dsimp only [scalarBound] at scalarSpace; omega
    · change ExecutableResidualRecovery.Budget N f solver coins w (2 * B) (F + J.solverWords.length)
      constructor
      · intro value member
        have capacities : ∀ e, J.capacity e ≤ 2 * n + 1 := by
          intro e
          have bound := (N.recoveryGraph_bounds raw).2.2 e
          change J.capacity e ≤ N.toInstance.n + 1 at bound
          rwa [vertices] at bound
        have bound := circulation_words_le J (2 * n + 1) (2 * B) capacities
          (N.recoveryGraph_costsBounded raw (2 * B) costs) value member
        rw [jVertices, jArcs] at bound
        dsimp only [scalarBound] at scalarSpace
        omega
      · change Q < 2 ^ w
        omega
      · change I.bitLength < 2 ^ w
        dsimp only [scalarBound] at scalarSpace
        omega
      · exact base₂
      · exact costs
      · change (J.m + 1) * (2 * B) < 2 ^ w
        rw [jArcs]
        dsimp only [scalarBound] at scalarSpace
        omega
      · change Q + 2 ^ (wordSize solver.wordConstant I.encode + 1) + 2 ≤ 2 ^ w
        omega
      · change X.guestEnd Q + outputBound N raw + J.m + 5 + 5 * J.n + 6 * J.m < 2 ^ w
        omega
      · exact small
    · change X.guestEnd Q + outputBound N raw + J.m + 5 + 5 * J.n + 6 * J.m + 1 < 2 ^ w
      omega
    · change labelNodes J.n (X.outputBase Q + J.m) + 6 * J.m + 1 +
        (queries dartOrder input coefficient).length < 2 ^ w
      have queryLength : (queries dartOrder input coefficient).length = n := by
        simp only [queries, List.length_ofFn]
      rw [queryLength]
      dsimp only [labelNodes, ExecutableEncodedArrayCall.Execution.outputBase]
      rw [bound₂] at finalAllocation
      omega
  refine ⟨originalWords, ?_, ?_, ?_, ?_, base₁, ?_, continuation⟩
  · rw [multiplier]
    dsimp only [scalarBound] at scalarSpace
    omega
  · intro arc member
    have bound : arc.cost.natAbs ≤ 2 * B := by
      simp only [ExecutableFirstInputLayout.originalArcs, FiniteNetwork.toInstance, List.map_ofFn] at member
      obtain ⟨e, rfl⟩ := List.mem_ofFn.mp member
      exact costs _
    rw [multiplier]
    have product := Nat.mul_le_mul_left (2 * input.M * (2 * n + d) + 1) bound
    dsimp only [scalarBound, orderedFirstCostBound] at scalarSpace
    omega
  · change H < 2 ^ w
    omega
  · change P.toInstance.bitLength < 2 ^ w
    dsimp only [scalarBound] at scalarSpace
    omega
  · intro token member
    have bound := token_value_le P.toInstance P.toInstance_valid (2 * input.M)
      (orderedFirstCostBound n d input.M B) input.M
      (finiteNetwork_dataBounds P _ _ _ (first_input_fields dartOrder input B hb ha)) token member
    rw [pVertices, pArcs] at bound
    dsimp only [scalarBound] at scalarSpace
    omega

end BuyAtBulkTight.Solver.ExecutableOrderedStorage

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedStorage.budget
