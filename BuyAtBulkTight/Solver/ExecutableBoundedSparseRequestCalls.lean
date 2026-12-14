import BuyAtBulkTight.Solver.ExecutableSparseCalls
import BuyAtBulkTight.Solver.BoundedSparsePreprocessed

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Both MCF calls after deletion at the Section 13 threshold

The retained graph uses the actual threshold `A*Z`, independently of the
request count, and its integer coefficients are bounded by `A*Q`. The last
specialization fixes exactly `Q=2*r*h*K` and `M=r*h*A*K^2`, as in
`BoundedSparsePreprocessed`. Every execution/output bound concerns the two
results returned by the same `runWithState` call. This module counts the
MCF programs only; surrounding layout construction is a separate obligation.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableBoundedSparseCalls

open BuyAtBulk Sequential Sequential.SparseRestricted
open ExecutableMinCostFlow ExecutableNetworkBounds ExecutableSparseCalls

attribute [local instance] Classical.propDecidable
local instance {V : Type} : DecidableEq V := Classical.decEq _
local instance {V : Type} (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (D : GraphData)
  (buying : NodeReduction.Vertex D → ℝ)
  (rental : Fin D.requestCount → NodeReduction.Vertex D → ℝ)
  (hb : ∀ v, 0 ≤ buying v) (hc : ∀ i v, 0 ≤ rental i v)

/-- The same sparse retained carrier used by the bounded preprocessing. -/
def requestGraph (A : ℕ) (Z : ℝ) (i : Fin D.requestCount) :
    SimpleGraph (SparseSubdivision.Carrier D i) :=
  SparseSubdivision.Subgraph.graph D i
    (RestrictedNodeSystem.retainedGraphs (fun _ => NodeReduction.graph D)
      buying rental ((A : ℝ) * Z) i)

abbrev requestSystem (A : ℕ) (Z : ℝ) :=
  (SparseRestricted.original D buying rental hb hc).restrictedSystem ((A : ℝ) * Z)

def requestBuying (A Q : ℕ) (Z : ℝ) (i : Fin D.requestCount)
    (v : SparseSubdivision.Carrier D i) : ℤ :=
  integerCoefficient Q Z ((requestSystem D buying rental hb hc A Z).buying v.val)

def requestRental (A Q : ℕ) (Z : ℝ) (i : Fin D.requestCount)
    (v : SparseSubdivision.Carrier D i) : ℤ :=
  integerCoefficient Q Z ((requestSystem D buying rental hb hc A Z).rental i v.val)

def requestNetwork (A Q : ℕ) (Z : ℝ) (M : ℕ)
    (x : NodeReduction.Vertex D → ℝ) (i : Fin D.requestCount) :=
  splitNetwork (requestGraph D buying rental A Z i) M (fun v => x v.val)
    (requestBuying D buying rental hb hc A Q Z i)
    (requestRental D buying rental hb hc A Q Z i)
    (SparseSubdivision.source D i) (SparseSubdivision.target D i)

def firstRequestNetwork (A Q : ℕ) (Z : ℝ) (M : ℕ)
    (x : NodeReduction.Vertex D → ℝ) (i : Fin D.requestCount) :=
  perturbedSplitNetwork (requestGraph D buying rental A Z i) M (fun v => x v.val)
    (requestBuying D buying rental hb hc A Q Z i)
    (requestRental D buying rental hb hc A Q Z i)
    (SparseSubdivision.source D i) (SparseSubdivision.target D i)

def firstCostBound (A Q : ℕ) (c : Parameters) : ℕ :=
  (2 * c.denominator * requestArcBound D + 1) * (2 * (A * Q)) + 1

theorem coefficients_bounded (A Q : ℕ) {Z : ℝ} (hZ : 0 < Z)
    (i : Fin D.requestCount) :
    (∀ v, (requestBuying D buying rental hb hc A Q Z i v).natAbs ≤ A * Q) ∧
    ∀ v, (requestRental D buying rental hb hc A Q Z i v).natAbs ≤ A * Q := by
  have bounds :
      (∀ v, (requestSystem D buying rental hb hc A Z).buying v ≤ (A : ℝ) * Z) ∧
      ∀ j v, (requestSystem D buying rental hb hc A Z).rental j v ≤ (A : ℝ) * Z := by
    constructor
    · intro v
      change (if buying v ≤ (A : ℝ) * Z then buying v else 0) ≤ _
      split_ifs with bounded
      · exact bounded
      · exact mul_nonneg (Nat.cast_nonneg _) hZ.le
    · intro j v
      change (if rental j v ≤ (A : ℝ) * Z then rental j v else 0) ≤ _
      split_ifs with bounded
      · exact bounded
      · exact mul_nonneg (Nat.cast_nonneg _) hZ.le
  constructor
  · intro v
    exact integerCoefficient_natAbs_le Q A hZ (bounds.1 v.val)
  · intro v
    exact integerCoefficient_natAbs_le Q A hZ (bounds.2 i v.val)

theorem requestGraph_card (i : Fin D.requestCount) :
    Fintype.card (SparseSubdivision.Carrier D i) = requestVertexCount D :=
  SparseSubdivision.carrier_card D i

theorem requestGraph_split_arc_card_le (A : ℕ) (Z : ℝ) (i : Fin D.requestCount) :
    Fintype.card (SplitArc (requestGraph D buying rental A Z i)) ≤ requestArcBound D := by
  have darts := SparseSubdivision.Subgraph.dart_card_le D i _
    (retained_subgraph D buying rental ((A : ℝ) * Z) i)
  change Fintype.card (requestGraph D buying rental A Z i).Dart ≤
    4 * D.graph.edgeFinset.card + 4 at darts
  simp only [SplitArc, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    requestGraph_card]
  dsimp only [requestVertexCount, requestArcBound] at *
  omega

theorem requestNetwork_size (A Q : ℕ) (Z : ℝ) (M : ℕ)
    (x : NodeReduction.Vertex D → ℝ) (i : Fin D.requestCount) :
    (requestNetwork D buying rental hb hc A Q Z M x i).toInstance.n =
      2 * requestVertexCount D ∧
    (requestNetwork D buying rental hb hc A Q Z M x i).toInstance.m ≤ requestArcBound D := by
  constructor
  · simp only [FiniteNetwork.toInstance_n, SplitVertex, Fintype.card_prod,
      Fintype.card_bool, requestGraph_card, Nat.mul_comm]
  · simpa only [FiniteNetwork.toInstance_m] using
      requestGraph_split_arc_card_le D buying rental A Z i

theorem requestNetwork_input_magnitudes (A Q : ℕ) {Z : ℝ} (hZ : 0 < Z)
    (c : Parameters) (x : GridOpening (NodeReduction.Vertex D) c) (i : Fin D.requestCount) :
    NetworkInputBounds (requestNetwork D buying rental hb hc A Q Z c.denominator x.value i)
      (2 * c.denominator) (2 * (A * Q)) c.denominator := by
  have coefficients := coefficients_bounded D buying rental hb hc A Q hZ i
  constructor
  · intro e
    have nonnegative := splitCapacity_nonnegative
      (requestGraph D buying rental A Z i) c.denominator (fun v => x.value v.val) e
    have upper := splitCapacity_le (requestGraph D buying rental A Z i)
      c.positive (fun v => x.value v.val) (fun v => x.grid v.val)
      (fun v => (x.bounded c v.val).2) e
    refine ⟨rfl, nonnegative, ?_, ?_⟩
    · change (splitCapacity (requestGraph D buying rental A Z i) c.denominator
        (fun v => x.value v.val) e).natAbs ≤ 2 * c.denominator
      have bound : ((splitCapacity (requestGraph D buying rental A Z i) c.denominator
          (fun v => x.value v.val) e).natAbs : ℤ) ≤ (2 * c.denominator : ℕ) := by
        rw [Int.natAbs_of_nonneg nonnegative]
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using upper
      exact_mod_cast bound
    · exact splitCost_natAbs_le (requestGraph D buying rental A Z i) _ _
        (A * Q) coefficients.1 coefficients.2 e
  · intro v
    change (splitDemand c.denominator (SparseSubdivision.source D i)
      (SparseSubdivision.target D i) v).natAbs ≤ c.denominator
    have bound : ((splitDemand c.denominator (SparseSubdivision.source D i)
        (SparseSubdivision.target D i) v).natAbs : ℤ) ≤ (c.denominator : ℤ) := by
      rw [Int.natCast_natAbs]
      exact splitDemand_abs_le c.denominator (SparseSubdivision.source D i)
        (SparseSubdivision.target D i) v
    exact_mod_cast bound

theorem first_input_bounds (A Q : ℕ) {Z : ℝ} (hZ : 0 < Z) (c : Parameters)
    (x : GridOpening (NodeReduction.Vertex D) c) (i : Fin D.requestCount) :
    EncodingBounds
      (firstRequestNetwork D buying rental hb hc A Q Z c.denominator x.value i).toInstance
      (2 * requestVertexCount D) (requestArcBound D)
      (2 * c.denominator) (firstCostBound D A Q c) c.denominator := by
  have size := requestNetwork_size D buying rental hb hc A Q Z c.denominator x.value i
  apply finiteNetwork_encodingBounds
    (firstRequestNetwork D buying rental hb hc A Q Z c.denominator x.value i) _ _ _ _ _
    (by simpa only [FiniteNetwork.toInstance_n] using size.1.le)
    (by simpa only [FiniteNetwork.toInstance_m] using size.2)
  have inputs := requestNetwork_input_magnitudes D buying rental hb hc A Q hZ c x i
  refine ⟨fun e => ⟨(inputs.1 e).1, (inputs.1 e).2.1, (inputs.1 e).2.2.1, ?_⟩,
    inputs.2⟩
  have cost := (requestNetwork D buying rental hb hc A Q Z c.denominator x.value i).perturbed_cost_natAbs_le
      (2 * c.denominator) (2 * (A * Q))
      (fun a => (inputs.1 a).2.2.2) e
  apply cost.trans
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_left _ (requestGraph_split_arc_card_le D buying rental A Z i)

theorem second_input_bounds (A Q : ℕ) {Z : ℝ} (hZ : 0 < Z) (c : Parameters)
    (x : GridOpening (NodeReduction.Vertex D) c) (i : Fin D.requestCount)
    (flow : SplitArc (requestGraph D buying rental A Z i) → ℝ) :
    EncodingBounds
      ((requestNetwork D buying rental hb hc A Q Z c.denominator x.value i).recoveryNetwork flow).toInstance
      (2 * requestVertexCount D + 1) (recoveryArcBound D)
      (2 * requestVertexCount D + 1) (2 * (A * Q)) (2 * requestVertexCount D + 1) := by
  have coefficients := coefficients_bounded D buying rental hb hc A Q hZ i
  have inputs := splitNetwork_recovery_input_magnitudes
    (requestGraph D buying rental A Z i) c.denominator (fun v => x.value v.val)
    (requestBuying D buying rental hb hc A Q Z i)
    (requestRental D buying rental hb hc A Q Z i) (A * Q)
    coefficients.1 coefficients.2 flow
    (s := SparseSubdivision.source D i) (t := SparseSubdivision.target D i)
  rw [requestGraph_card] at inputs
  apply finiteNetwork_encodingBounds _ _ _ _ _ _ ?_ ?_ inputs.2.2
  · simpa only [FiniteNetwork.toInstance_n, Fintype.card_fin] using inputs.1.le
  · have arcs := requestGraph_split_arc_card_le D buying rental A Z i
    have vertices := (requestNetwork_size D buying rental hb hc A Q Z c.denominator x.value i).1
    simp only [FiniteNetwork.toInstance_m, Fintype.card_fin]
    change Fintype.card (SplitArc (requestGraph D buying rental A Z i)) +
      Fintype.card (SplitArc (requestGraph D buying rental A Z i)) +
      (requestNetwork D buying rental hb hc A Q Z c.denominator x.value i).toInstance.n ≤ _
    rw [vertices]
    dsimp only [requestVertexCount, requestArcBound, recoveryArcBound] at arcs ⊢
    omega

/-- The actual two returned flows for a retained Section 13 request. -/
def requestRunWithState (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    (A Q : ℕ) (Z : ℝ) (c : Parameters) (x : GridOpening (NodeReduction.Vertex D) c)
    (i : Fin D.requestCount)
    (path : (requestGraph D buying rental A Z i).Path
      (SparseSubdivision.source D i) (SparseSubdivision.target D i)) :=
  OneRequestExecution.runWithState (requestGraph D buying rental A Z i)
    (solver.integralMethod coins) c.positive (fun v => x.value v.val)
    (fun v => (x.bounded c v.val).1) (fun v => x.grid v.val)
    (requestBuying D buying rental hb hc A Q Z i)
    (requestRental D buying rental hb hc A Q Z i) path

/-- Both actual encodings, exact outputs, word sizes and measured MCF costs. -/
theorem requestRunWithState_resource_bounds
    (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    (A Q : ℕ) {Z : ℝ} (hZ : 0 < Z) (c : Parameters)
    (x : GridOpening (NodeReduction.Vertex D) c) (i : Fin D.requestCount)
    (path : (requestGraph D buying rental A Z i).Path
      (SparseSubdivision.source D i) (SparseSubdivision.target D i)) (calls : ℕ) :
    let result := (requestRunWithState D buying rental hb hc solver coins A Q Z c x i path calls).1
    let first := firstRequestNetwork D buying rental hb hc A Q Z c.denominator x.value i
    let second := (requestNetwork D buying rental hb hc A Q Z c.denominator x.value i).recoveryNetwork
      (fun a => (result.first.flow a : ℝ))
    (requestRunWithState D buying rental hb hc solver coins A Q Z c x i path calls).2 = calls + 2 ∧
    FlowCall solver first coins result.first.flow
      (2 * requestVertexCount D) (requestArcBound D)
      (2 * c.denominator) (firstCostBound D A Q c) c.denominator ∧
    FlowCall solver second coins result.second.flow
      (2 * requestVertexCount D + 1) (recoveryArcBound D)
      (2 * requestVertexCount D + 1) (2 * (A * Q)) (2 * requestVertexCount D + 1) ∧
    ((solver.execution first coins).cost : ℝ) + (solver.execution second coins).cost ≤
      timeEnvelope solver.timeConstant solver.exponent first.toInstance.m
        (2 * requestVertexCount D) (requestArcBound D)
        (2 * c.denominator) (firstCostBound D A Q c) c.denominator +
      timeEnvelope solver.timeConstant solver.exponent second.toInstance.m
        (2 * requestVertexCount D + 1) (recoveryArcBound D)
        (2 * requestVertexCount D + 1) (2 * (A * Q)) (2 * requestVertexCount D + 1) := by
  let result := (requestRunWithState D buying rental hb hc solver coins A Q Z c x i path calls).1
  exact runWithState_flow_calls solver coins (requestGraph D buying rental A Z i)
    c.positive (fun v => x.value v.val) (fun v => (x.bounded c v.val).1) (fun v => x.grid v.val)
    (requestBuying D buying rental hb hc A Q Z i)
    (requestRental D buying rental hb hc A Q Z i) path calls
    (2 * requestVertexCount D) (requestArcBound D)
    (2 * c.denominator) (firstCostBound D A Q c) c.denominator
    (2 * requestVertexCount D + 1) (recoveryArcBound D)
    (2 * requestVertexCount D + 1) (2 * (A * Q)) (2 * requestVertexCount D + 1)
    (first_input_bounds D buying rental hb hc A Q hZ c x i)
    (second_input_bounds D buying rental hb hc A Q hZ c x i
      (fun a => (result.first.flow a : ℝ)))

/-- Literal bounded-run parameters, with the aspect bound kept independent
of the request count. -/
abbrev boundedRequestRunWithState
    (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    (r A K : ℕ) (hr : 0 < r) (hh : 0 < D.requestCount) (hA : 0 < A) (hK : 4 ≤ K)
    (Z : ℝ) (x : GridOpening (NodeReduction.Vertex D)
      (boundedParameters r D.requestCount A K hr hh hA hK))
    (i : Fin D.requestCount)
    (path : (requestGraph D buying rental A Z i).Path
      (SparseSubdivision.source D i) (SparseSubdivision.target D i)) :=
  requestRunWithState D buying rental hb hc solver coins A (costScale r D.requestCount K)
    Z (boundedParameters r D.requestCount A K hr hh hA hK) x i path

end BuyAtBulkTight.Solver.ExecutableBoundedSparseCalls

#print axioms BuyAtBulkTight.Solver.ExecutableBoundedSparseCalls.requestRunWithState_resource_bounds
