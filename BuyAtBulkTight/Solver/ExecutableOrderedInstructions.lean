import BuyAtBulkTight.Solver.ExecutableOrderedUniformInput

set_option autoImplicit false

/-!
# Uniform instruction count for the complete two-call request

The two MCF instruction envelopes are multiplied by the proved fixed
host-simulator scale. The remaining bound counts original record and query
construction, canonical encoding, output decoding, auxiliary construction,
label traversal and the final masked-price scan. No path enumeration is
executed or charged. Both MCF counts belong to the actual outputs retained
by the ordered response.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableOrderedStorage

open WordRAM MinCostFlow MinCostFlow.Scaling.Machine
open ExecutableNetworkBounds ExecutableOrderedResponse ExecutableOrderedRequest
open ExecutableRecoveredArrayLabels ExecutableRecordRecovery ExecutableLayoutMagnitude

variable (solver : ExecutableMinCostFlow.Solver)

def firstTime (n d M B : ℕ) : ℝ :=
  timeEnvelope solver.timeConstant solver.exponent (2 * n + d)
    (2 * n) (2 * n + d) (2 * M) (orderedFirstCostBound n d M B) M

def secondTime (n d B : ℕ) : ℝ :=
  timeEnvelope solver.timeConstant solver.exponent (6 * n + 2 * d)
    (2 * n + 1) (6 * n + 2 * d) (2 * n + 1) (2 * B) (2 * n + 1)

/-- A uniform count, with the two narrow executions and every surrounding
machine pass represented explicitly. The fixed numeric factor only
bounds the linear passes already proved by their concrete contracts. -/
def instructionBound (n d M B : ℕ) : ℕ :=
  runnerScale solver.program *
    (⌈firstTime solver n d M B⌉₊ + ⌈secondTime solver n d B⌉₊ +
      firstLength n d M B + secondLength n d B +
      firstWidth solver.wordConstant n d M B + secondWidth solver.wordConstant n d B + 2) +
    60000 * (n + d + firstBits n d M B + secondBits n d B +
      firstLength n d M B + secondLength n d B +
      firstOutputLength n d M + secondOutputLength n d + 1)

variable {n d : ℕ} {G : SimpleGraph (Fin n)} (dartOrder : G.Dart ≃ Fin d) (input : Request G)
  (coins : ℕ → Bool)
local instance : DecidableEq (Fin n) := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _

set_option maxHeartbeats 1000000 in
/-- The full existing execution contract satisfies the uniform count. -/
theorem cost_le (B w : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) (args : List ℕ) (mem : ℕ → ℕ) :
    (ExecutableOrderedRequest.contract dartOrder input solver coins w (2 * B)).cost args mem ≤
      instructionBound solver n d input.M B := by
  let N := input.network dartOrder
  let P := N.perturbed (2 * input.M)
  let f := (first dartOrder input solver coins).flow
  let raw := fun a => (f a : ℝ)
  let J := N.recoveryGraph raw
  let I := inputInstance N raw
  let X := execution solver coins N raw
  have vertices : N.toInstance.n = 2 * n := network_vertices dartOrder input
  have arcs : N.toInstance.m = 2 * n + d := network_arcs dartOrder input
  have pVertices : P.toInstance.n = 2 * n := vertices
  have pArcs : P.toInstance.m = 2 * n + d := by
    simpa only [FiniteNetwork.toInstance_m] using arcs
  have jVertices : J.n = 2 * n + 1 := recovery_vertices dartOrder input raw
  have jArcs : J.m = 6 * n + 2 * d := recovery_arcs dartOrder input raw
  have iArcs : I.m = 6 * n + 2 * d := by
    rw [ExecutableFinNetworkEncoding.toInstance_m]
    exact jArcs
  obtain ⟨call₁, call₂⟩ := call_bounds dartOrder input solver coins B hb ha
  have bits₁ : P.toInstance.bitLength ≤ firstBits n d input.M B := call₁.input_bounds.bit_length
  have bits₂ : I.bitLength ≤ secondBits n d B := call₂.input_bounds.bit_length
  have length₁ : P.toInstance.encode.length ≤ firstLength n d input.M B := call₁.input_bounds.encoded_length
  have length₂ : I.encode.length ≤ secondLength n d B := call₂.input_bounds.encoded_length
  have width₁ : wordSize solver.wordConstant P.toInstance.encode ≤
      firstWidth solver.wordConstant n d input.M B := call₁.word_bound
  have width₂ : wordSize solver.wordConstant I.encode ≤
      secondWidth solver.wordConstant n d B := call₂.word_bound
  have time₁ : ((solver.execution P coins).cost : ℝ) ≤ firstTime solver n d input.M B := by
    have bound := call₁.cost_bound
    change ((solver.execution P coins).cost : ℝ) ≤
      timeEnvelope solver.timeConstant solver.exponent P.toInstance.m
        (2 * n) (2 * n + d) (2 * input.M) (orderedFirstCostBound n d input.M B) input.M at bound
    simpa only [pArcs, firstTime] using bound
  have time₂ : (X.cost : ℝ) ≤ secondTime solver n d B := by
    have bound := call₂.cost_bound
    change (X.cost : ℝ) ≤ timeEnvelope solver.timeConstant solver.exponent I.m
      (2 * n + 1) (6 * n + 2 * d) (2 * n + 1) (2 * B) (2 * n + 1) at bound
    simpa only [iArcs, secondTime] using bound
  have cost₁ : (solver.execution P coins).cost ≤ ⌈firstTime solver n d input.M B⌉₊ := by
    exact_mod_cast time₁.trans (Nat.le_ceil _)
  have cost₂ : X.cost ≤ ⌈secondTime solver n d B⌉₊ := by
    exact_mod_cast time₂.trans (Nat.le_ceil _)
  have tokens₁ : (ExecutableInputLayout.instanceTokens P.toInstance).length = 2 + 5 * (2 * n + d) + 2 * n := by
    rw [ExecutableInputLayout.instance_tokens_length, P.toInstance_valid.2, pVertices, pArcs]
  have tokens₂ : (ExecutableInputLayout.instanceTokens I).length = 2 + 5 * (6 * n + 2 * d) + (2 * n + 1) := by
    have count := ExecutableGraphRecovery.field_count N raw
    change (ExecutableInputLayout.instanceTokens I).length = 2 + 5 * J.m + J.n at count
    rwa [jVertices, jArcs] at count
  have limb₁ : P.toInstance.limbWidth ≤ firstBits n d input.M B + 1 :=
    (limb_width_le P.toInstance).trans (Nat.add_le_add_right bits₁ 1)
  have limb₂ : I.limbWidth ≤ secondBits n d B + 1 :=
    (limb_width_le I).trans (Nat.add_le_add_right bits₂ 1)
  have encoder₁ : ExecutableCanonicalInput.instructionBound P.toInstance ≤
      54 * firstBits n d input.M B + 40 * firstLength n d input.M B +
        300 * (2 + 5 * (2 * n + d) + 2 * n) + 114 := by
    rw [ExecutableCanonicalInput.instructionBound, tokens₁]
    omega
  have encoder₂ : ExecutableCanonicalInput.instructionBound I ≤
      54 * secondBits n d B + 40 * secondLength n d B +
        300 * (2 + 5 * (6 * n + 2 * d) + (2 * n + 1)) + 114 := by
    rw [ExecutableCanonicalInput.instructionBound, tokens₂]
    omega
  have calls : runnerScale solver.program *
      ((solver.execution P coins).cost + P.toInstance.encode.length +
        wordSize solver.wordConstant P.toInstance.encode + 1) +
      runnerScale solver.program *
        (X.cost + I.encode.length + wordSize solver.wordConstant I.encode + 1) ≤
      runnerScale solver.program *
        (⌈firstTime solver n d input.M B⌉₊ + ⌈secondTime solver n d B⌉₊ +
          firstLength n d input.M B + secondLength n d B +
          firstWidth solver.wordConstant n d input.M B + secondWidth solver.wordConstant n d B + 2) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have output₂ : outputBound N raw = secondOutputLength n d := by
    change 1 + J.m * integerWords J.n = _
    rw [jVertices, jArcs]
    rfl
  simp only [ExecutableOrderedRequest.contract, ExecutablePreparedRequest.contract,
    ExecutableFirstCanonicalInput.contract, ExecutableFirstRecordBuilder.contract,
    ExecutableTwoCallPrices.contract, ExecutableMinCostFlowArray.contract,
    ExecutableResidualPrices.contract, ExecutableResidualOutput.contract,
    ExecutableResidualRecovery.contract, ExecutableActiveGraph.contract,
    ExecutableGraphRecovery.contract, ExecutableRecordRecovery.contract,
    ExecutableActiveGraphLayout.items_length, ExecutableFirstInputLayout.originalArcs_length,
    queries, List.length_ofFn]
  change 500 * n + 180 * d + 250 +
    (550 * N.toInstance.m + 180 * N.toInstance.n + 300 +
      ExecutableCanonicalInput.instructionBound P.toInstance + 150 +
      (runnerScale solver.program *
          ((solver.execution P coins).cost + P.toInstance.encode.length +
            wordSize solver.wordConstant P.toInstance.encode + 1) +
        80 * (1 + P.toInstance.m * integerWords (2 * input.M)) + 20 * P.toInstance.m + 100 +
        (600 * N.toInstance.m + 160 * N.toInstance.n + 250 +
          (450 * J.m + 80 * N.toInstance.n + 500 +
            (ExecutableCanonicalInput.instructionBound I +
              runnerScale solver.program *
                (X.cost + I.encode.length + wordSize solver.wordConstant I.encode + 1) +
              80 * outputBound N raw + 20 * J.m + 3000 * J.m + 1200)) + 50 + 150 +
          450 * n + 70) + 80) + 200) + 200 ≤ _
  rw [vertices, arcs, pArcs, jArcs, output₂]
  dsimp only [instructionBound, firstOutputLength]
  omega

/-- The same uniform contract is available at an installed entry in a
larger program, so the returned arrays can feed the outer update without
restarting or selecting another execution. -/
theorem uniform_meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (ExecutableOrderedRequest.module solver b))
    (B : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) :
    MeetsContract w host b
      { pre := arraysPre dartOrder input solver B w
        post := fun args before returned after =>
          Output dartOrder input solver coins w (args.getD 7 0) returned before after
        cost := fun _ _ => instructionBound solver n d input.M B } := by
  have original := ExecutableOrderedRequest.meetsContract dartOrder input solver coins (w := w) installed (2 * B)
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ :=
    original args mem pos hostCoins words (pre_of_arrays dartOrder input solver coins B w hb ha pre)
  have bounded := bound.trans (cost_le solver dartOrder input coins B w hb ha args mem)
  obtain ⟨coefficient, directed, heap, rfl, _⟩ := pre
  exact ⟨body, bodyAt, outcome, finalState, cost, run,
    post_output dartOrder input solver coins w (2 * B) coefficient directed heap
      outcome.value mem finalState.mem post, bounded⟩

/-- The complete fixed program has both the uniform original-array
precondition and the uniform instruction envelope. -/
theorem uniform_contract (B w : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) :
    MeetsContract w (ExecutableOrderedRequest.program solver) 0
      { pre := arraysPre dartOrder input solver B w
        post := fun args before returned after =>
          Output dartOrder input solver coins w (args.getD 7 0) returned before after
        cost := fun _ _ => instructionBound solver n d input.M B } := by
  have original := array_contract dartOrder input solver coins B w hb ha
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ :=
    original args mem pos hostCoins words pre
  exact ⟨body, bodyAt, outcome, finalState, cost, run, post,
    bound.trans (cost_le solver dartOrder input coins B w hb ha args mem)⟩

end BuyAtBulkTight.Solver.ExecutableOrderedStorage

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedStorage.cost_le
#print axioms BuyAtBulkTight.Solver.ExecutableOrderedStorage.uniform_contract
