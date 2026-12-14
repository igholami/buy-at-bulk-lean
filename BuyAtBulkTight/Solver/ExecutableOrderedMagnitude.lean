import BuyAtBulkTight.Solver.ExecutableOrderedPrices
import BuyAtBulkTight.Solver.ExecutableNativeRequestCalls

set_option autoImplicit false

/-!
# Uniform magnitudes for the actual ordered two-call inputs

Both input bounds refer to the execution used by `ExecutableOrderedResponse`.
The second network is the native recovery network of its actual first arc
array. Bounds depend on the original vertex/dart counts, the denominator,
and a common bound on the retained buying/rental integers, rather than the
particular optimum or recovered labels returned by the machine.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableOrderedResponse

open Sequential ExecutableSplitNumbering ExecutableNetworkBounds ExecutableMinCostFlow
open ExecutableSparseCalls ExecutableNativeRequestCalls

variable {n d : ℕ} {G : SimpleGraph (Fin n)} (dartOrder : G.Dart ≃ Fin d) (input : Request G)
local instance : DecidableEq (Fin n) := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _

theorem network_vertices : (input.network dartOrder).toInstance.n = 2 * n := by
  change (canonicalModel G dartOrder input.M input.opening input.buying input.rental input.source input.target).toInstance.n = _
  erw [canonical_input]
  rfl

theorem network_arcs : (input.network dartOrder).toInstance.m = 2 * n + d := by
  change (canonicalModel G dartOrder input.M input.opening input.buying input.rental input.source input.target).toInstance.m = _
  erw [canonical_input]
  exact input_arcCount _ _ _ _ _ _ _ _

theorem vertex_type_card : Fintype.card (Fin (inputInstance G dartOrder input.M input.opening
    input.buying input.rental input.source input.target).n) = 2 * n := network_vertices dartOrder input

theorem arc_type_card : Fintype.card (Fin (inputInstance G dartOrder input.M input.opening
    input.buying input.rental input.source input.target).m) = 2 * n + d := by
  simpa only [FiniteNetwork.toInstance_m] using network_arcs dartOrder input

def orderedFirstCostBound (n d M B : ℕ) : ℕ := (2 * M * (2 * n + d) + 1) * (2 * B) + 1

theorem network_costs (B : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) :
    ∀ a, ((input.network dartOrder).cost a).natAbs ≤ 2 * B := by
  intro a
  obtain ⟨original, rfl⟩ := (input.iso dartOrder).arc.surjective a
  rw [(input.iso dartOrder).cost]
  exact splitCost_natAbs_le G input.buying input.rental B hb ha original

theorem first_input_fields (B : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) :
    SparseRestricted.NetworkInputBounds ((input.network dartOrder).perturbed (2 * input.M))
      (2 * input.M) (orderedFirstCostBound n d input.M B) input.M := by
  let iso := (input.iso dartOrder).perturbed (2 * input.M)
  have original := perturbedSplitNetwork_input_magnitudes G input.positive input.opening input.grid input.cap
    input.buying input.rental B hb ha (s := input.source) (t := input.target)
  have count : Fintype.card (SplitArc G) = 2 * n + d := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (arcNumber G dartOrder)
  rw [count] at original
  constructor
  · intro a
    obtain ⟨b, rfl⟩ := iso.arc.surjective a
    simpa only [iso.lower, iso.upper, iso.cost, orderedFirstCostBound, Request.original,
      perturbedSplitNetwork] using original.1 b
  · intro v
    obtain ⟨u, rfl⟩ := iso.vertex.surjective v
    simpa only [iso.demand, Request.original, perturbedSplitNetwork] using original.2 u

theorem first_input_bounds (B : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) :
    EncodingBounds ((input.network dartOrder).perturbed (2 * input.M)).toInstance
      (2 * n) (2 * n + d) (2 * input.M) (orderedFirstCostBound n d input.M B) input.M := by
  apply finiteNetwork_encodingBounds _ _ _ _ _ _
  · exact (network_vertices dartOrder input).le
  · simpa only [FiniteNetwork.toInstance_m] using (network_arcs dartOrder input).le
  · exact first_input_fields dartOrder input B hb ha

theorem recovery_vertices (flow : _ → ℝ) :
    ((input.network dartOrder).recoveryGraph flow).n = 2 * n + 1 := by
  change (input.network dartOrder).toInstance.n + 1 = _
  rw [network_vertices]

theorem recovery_arcs (flow : _ → ℝ) :
    ((input.network dartOrder).recoveryGraph flow).m = 6 * n + 2 * d := by
  change (input.network dartOrder).toInstance.m + (input.network dartOrder).toInstance.m +
    (input.network dartOrder).toInstance.n = _
  rw [network_vertices, network_arcs]
  omega

theorem second_input_bounds (B : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) (flow : _ → ℝ) :
    EncodingBounds (ExecutableFinNetworkEncoding.toInstance ((input.network dartOrder).recoveryNetwork flow))
      (2 * n + 1) (6 * n + 2 * d) (2 * n + 1) (2 * B) (2 * n + 1) := by
  have fields := (input.network dartOrder).recoveryNetwork_input_magnitudes flow (2 * B)
    (network_costs dartOrder input B hb ha)
  rw [vertex_type_card] at fields
  apply native_encodingBounds _ _ _ _ _ _
  · exact (recovery_vertices dartOrder input flow).le
  · exact (recovery_arcs dartOrder input flow).le
  · exact fields

variable (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)

theorem labels_natAbs_le (B : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) (v : Fin (input.network dartOrder).toInstance.n) :
    (labels dartOrder input solver coins v).natAbs ≤ 4 * n * B := by
  have bound := (recovery dartOrder input solver coins).recoveredPotential_natAbs_le (2 * B)
    (network_costs dartOrder input B hb ha) ((input.network dartOrder).vertexEquiv.symm v)
  rw [vertex_type_card] at bound
  change (labels dartOrder input solver coins v).natAbs ≤ (2 * n) * (2 * B) at bound
  convert bound using 1
  ring

theorem query_fits (B w coefficient : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B)
    (labelWord : 8 * n * B + B < 2 ^ w) (openingWord : 2 * input.M < 2 ^ w) :
    ∀ q ∈ queries dartOrder input coefficient, q.Fits w (labels dartOrder input solver coins) := by
  intro q member
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp member
  have firstBound := labels_natAbs_le dartOrder input solver coins B hb ha
    (query dartOrder input coefficient v).inputVertex
  have secondBound := labels_natAbs_le dartOrder input solver coins B hb ha
    (query dartOrder input coefficient v).outputVertex
  have rentalBound : (input.rental v).toNat ≤ B := by
    have magnitude := ha v
    omega
  have capacity := (splitCapacity_bounds_for_perturbation G input.positive input.opening input.grid input.cap
    (.inl (v, false))).2
  have openingBound : openingUnits input.M input.opening v ≤ 2 * input.M := by
    change (openingUnits input.M input.opening v : ℤ) ≤ 2 * input.M at capacity
    exact_mod_cast capacity
  constructor
  · change (labels dartOrder input solver coins (query dartOrder input coefficient v).inputVertex).natAbs +
      (labels dartOrder input solver coins (query dartOrder input coefficient v).outputVertex).natAbs +
      (input.rental v).toNat < 2 ^ w
    nlinarith only [firstBound, secondBound, rentalBound, labelWord]
  · exact openingBound.trans_lt openingWord

/-- Both actual machine calls, their particular decoded outputs, their
word bounds and their uniform instruction envelopes. -/
theorem call_bounds (B : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) :
    FlowCall solver ((input.network dartOrder).perturbed (2 * input.M)) coins
      (first dartOrder input solver coins).flow
      (2 * n) (2 * n + d) (2 * input.M) (orderedFirstCostBound n d input.M B) input.M ∧
    NativeFlowCall solver ((input.network dartOrder).recoveryNetwork
      (fun a => ((first dartOrder input solver coins).flow a : ℝ))) coins
      (second dartOrder input solver coins).flow
      (2 * n + 1) (6 * n + 2 * d) (2 * n + 1) (2 * B) (2 * n + 1) :=
  ⟨flowCall_of_method solver ((input.network dartOrder).perturbed (2 * input.M)) coins
      (input.feasible dartOrder) _ _ _ _ _
      (first_input_bounds dartOrder input B hb ha),
    nativeFlowCall_of_result solver _ coins (ExecutableRecoveredArrayLabels.recoverySeed _ _) _ _ _ _ _
      (second_input_bounds dartOrder input B hb ha _)⟩

end BuyAtBulkTight.Solver.ExecutableOrderedResponse

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedResponse.first_input_bounds
#print axioms BuyAtBulkTight.Solver.ExecutableOrderedResponse.labels_natAbs_le
#print axioms BuyAtBulkTight.Solver.ExecutableOrderedResponse.call_bounds
