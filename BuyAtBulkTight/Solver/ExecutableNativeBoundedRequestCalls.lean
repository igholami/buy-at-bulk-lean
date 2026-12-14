import BuyAtBulkTight.Solver.ExecutableNativeRequestCalls
import BuyAtBulkTight.Solver.ExecutableBoundedSparseRequestCalls

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Native two-call bounds at the actual Section 13 threshold

This specialization uses the retained `A*Z` graph and the `A*Q` price cap.
Its second input is the direct ordered encoding of the residual recovery
network of the first returned vector. All counters, outputs and MCF costs
refer to the same `Native.runWithState` transition.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableNativeBoundedRequestCalls

open BuyAtBulk Sequential ExecutableMinCostFlow ExecutableNetworkBounds
open ExecutableBoundedSparseCalls ExecutableSparseCalls ExecutableNativeRequestCalls

attribute [local instance] Classical.propDecidable
local instance {V : Type} : DecidableEq V := Classical.decEq _
local instance {V : Type} (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

variable (D : GraphData)
  (buying : NodeReduction.Vertex D → ℝ)
  (rental : Fin D.requestCount → NodeReduction.Vertex D → ℝ)
  (hb : ∀ v, 0 ≤ buying v) (hc : ∀ i v, 0 ≤ rental i v)

theorem second_input_bounds (A Q : ℕ) {Z : ℝ} (hZ : 0 < Z) (c : Parameters)
    (x : GridOpening (NodeReduction.Vertex D) c) (i : Fin D.requestCount)
    (flow : SplitArc (requestGraph D buying rental A Z i) → ℝ) :
    EncodingBounds (ExecutableFinNetworkEncoding.toInstance
      ((requestNetwork D buying rental hb hc A Q Z c.denominator x.value i).recoveryNetwork flow))
      (2 * SparseRestricted.requestVertexCount D + 1) (SparseRestricted.recoveryArcBound D)
      (2 * SparseRestricted.requestVertexCount D + 1) (2 * (A * Q))
      (2 * SparseRestricted.requestVertexCount D + 1) := by
  have coefficients := coefficients_bounded D buying rental hb hc A Q hZ i
  have inputs := splitNetwork_recovery_input_magnitudes
    (requestGraph D buying rental A Z i) c.denominator (fun v => x.value v.val)
    (requestBuying D buying rental hb hc A Q Z i)
    (requestRental D buying rental hb hc A Q Z i) (A * Q) coefficients.1 coefficients.2 flow
    (s := SparseSubdivision.source D i) (t := SparseSubdivision.target D i)
  rw [ExecutableBoundedSparseCalls.requestGraph_card] at inputs
  apply native_encodingBounds _ _ _ _ _ _ inputs.1.le ?_ inputs.2.2
  have arcs := requestGraph_split_arc_card_le D buying rental A Z i
  have vertices := (requestNetwork_size D buying rental hb hc A Q Z c.denominator x.value i).1
  change (requestNetwork D buying rental hb hc A Q Z c.denominator x.value i).toInstance.m +
    (requestNetwork D buying rental hb hc A Q Z c.denominator x.value i).toInstance.m +
    (requestNetwork D buying rental hb hc A Q Z c.denominator x.value i).toInstance.n ≤ _
  rw [vertices, FiniteNetwork.toInstance_m]
  dsimp only [SparseRestricted.requestVertexCount, SparseRestricted.requestArcBound,
    SparseRestricted.recoveryArcBound] at arcs ⊢
  omega

def requestRunWithState (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    (A Q : ℕ) (Z : ℝ) (c : Parameters) (x : GridOpening (NodeReduction.Vertex D) c)
    (i : Fin D.requestCount)
    (path : (requestGraph D buying rental A Z i).Path
      (SparseSubdivision.source D i) (SparseSubdivision.target D i)) :=
  OneRequestExecution.Native.runWithState (requestGraph D buying rental A Z i) solver coins
    c.positive (fun v => x.value v.val) (fun v => (x.bounded c v.val).1) (fun v => x.grid v.val)
    (requestBuying D buying rental hb hc A Q Z i)
    (requestRental D buying rental hb hc A Q Z i) path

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
      (2 * SparseRestricted.requestVertexCount D) (SparseRestricted.requestArcBound D)
      (2 * c.denominator) (ExecutableBoundedSparseCalls.firstCostBound D A Q c) c.denominator ∧
    NativeFlowCall solver second coins result.second.flow
      (2 * SparseRestricted.requestVertexCount D + 1) (SparseRestricted.recoveryArcBound D)
      (2 * SparseRestricted.requestVertexCount D + 1) (2 * (A * Q))
      (2 * SparseRestricted.requestVertexCount D + 1) ∧
    ((solver.execution first coins).cost : ℝ) + (ExecutableFinMinCostFlow.answer solver second coins).cost ≤
      timeEnvelope solver.timeConstant solver.exponent first.toInstance.m
        (2 * SparseRestricted.requestVertexCount D) (SparseRestricted.requestArcBound D)
        (2 * c.denominator) (ExecutableBoundedSparseCalls.firstCostBound D A Q c) c.denominator +
      timeEnvelope solver.timeConstant solver.exponent (ExecutableFinNetworkEncoding.toInstance second).m
        (2 * SparseRestricted.requestVertexCount D + 1) (SparseRestricted.recoveryArcBound D)
        (2 * SparseRestricted.requestVertexCount D + 1) (2 * (A * Q))
        (2 * SparseRestricted.requestVertexCount D + 1) := by
  let result := (requestRunWithState D buying rental hb hc solver coins A Q Z c x i path calls).1
  exact ExecutableNativeRequestCalls.runWithState_resource_bounds solver coins
    (requestGraph D buying rental A Z i) c.positive (fun v => x.value v.val)
    (fun v => (x.bounded c v.val).1) (fun v => x.grid v.val)
    (requestBuying D buying rental hb hc A Q Z i)
    (requestRental D buying rental hb hc A Q Z i) path calls
    (2 * SparseRestricted.requestVertexCount D) (SparseRestricted.requestArcBound D)
    (2 * c.denominator) (ExecutableBoundedSparseCalls.firstCostBound D A Q c) c.denominator
    (2 * SparseRestricted.requestVertexCount D + 1) (SparseRestricted.recoveryArcBound D)
    (2 * SparseRestricted.requestVertexCount D + 1) (2 * (A * Q))
    (2 * SparseRestricted.requestVertexCount D + 1)
    (ExecutableBoundedSparseCalls.first_input_bounds D buying rental hb hc A Q hZ c x i)
    (second_input_bounds D buying rental hb hc A Q hZ c x i
      (fun a => (result.first.flow a : ℝ)))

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

end BuyAtBulkTight.Solver.ExecutableNativeBoundedRequestCalls

#print axioms BuyAtBulkTight.Solver.ExecutableNativeBoundedRequestCalls.requestRunWithState_resource_bounds
