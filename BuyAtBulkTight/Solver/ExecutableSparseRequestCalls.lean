import BuyAtBulkTight.Solver.ExecutableSparseCalls

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Machine-call bounds for the actual deleted and rounded sparse request

The networks, maintained opening, denominator, and integer coefficients are
the ones defined in `SparseOracleMagnitude`. The two returned flows are
those of `runWithState` with the fixed machine-derived method. Both encoded
inputs and measured MCF costs therefore share the returned first/second
results. The surrounding layout-construction costs are not included.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSparseCalls

open BuyAtBulk Sequential Sequential.SparseRestricted
open ExecutableMinCostFlow ExecutableNetworkBounds

attribute [local instance] Classical.propDecidable
local instance {V : Type} : DecidableEq V := Classical.decEq _
local instance {V : Type} (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

def firstCostBound (D : GraphData) (Q : ℕ) (c : Parameters) : ℕ :=
  (2 * c.denominator * requestArcBound D + 1) * (2 * (D.requestCount * Q)) + 1

variable (D : GraphData)
  (buying : NodeReduction.Vertex D → ℝ)
  (rental : Fin D.requestCount → NodeReduction.Vertex D → ℝ)
  (hb : ∀ v, 0 ≤ buying v) (hc : ∀ i v, 0 ≤ rental i v)

theorem first_input_bounds (Q : ℕ) {L : ℝ} (hL : 0 < L) (c : Parameters)
    (x : GridOpening (NodeReduction.Vertex D) c) (i : Fin D.requestCount) :
    EncodingBounds (firstRequestNetwork D buying rental hb hc Q L c.denominator x.value i).toInstance
      (2 * requestVertexCount D) (requestArcBound D)
      (2 * c.denominator) (firstCostBound D Q c) c.denominator := by
  have size := firstRequestNetwork_size D buying rental hb hc Q L c.denominator x.value i
  exact finiteNetwork_encodingBounds _ _ _ _ _ _ size.1.le size.2
    (firstRequestNetwork_input_magnitudes D buying rental hb hc Q hL c.positive
      x.value x.grid (fun v => (x.bounded c v).2) i)

theorem second_input_bounds (Q : ℕ) {L : ℝ} (hL : 0 < L) (c : Parameters)
    (x : GridOpening (NodeReduction.Vertex D) c) (i : Fin D.requestCount)
    (flow : SplitArc (requestGraph D buying rental L i) → ℝ) :
    EncodingBounds
      ((requestNetwork D buying rental hb hc Q L c.denominator x.value i).recoveryNetwork flow).toInstance
      (2 * requestVertexCount D + 1) (recoveryArcBound D)
      (2 * requestVertexCount D + 1) (2 * (D.requestCount * Q)) (2 * requestVertexCount D + 1) := by
  have inputs := requestRecovery_input_magnitudes D buying rental hb hc Q hL
    c.denominator x.value i flow
  exact finiteNetwork_encodingBounds _ _ _ _ _ _ inputs.1.le inputs.2.1 inputs.2.2

/-- The sparse request invokes the fixed machine-derived method twice. -/
def requestRunWithState (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    (Q : ℕ) (L : ℝ) (c : Parameters) (x : GridOpening (NodeReduction.Vertex D) c)
    (i : Fin D.requestCount)
    (path : (requestGraph D buying rental L i).Path
      (SparseSubdivision.source D i) (SparseSubdivision.target D i)) :=
  OneRequestExecution.runWithState (requestGraph D buying rental L i)
    (solver.integralMethod coins) c.positive (fun v => x.value v.val)
    (fun v => (x.bounded c v.val).1) (fun v => x.grid v.val)
    (requestBuying D buying rental hb hc Q L i)
    (requestRental D buying rental hb hc Q L i) path

/-- All resource bounds are instantiated for the networks of this exact
state transition, including the residual input of its returned first flow. -/
theorem requestRunWithState_resource_bounds
    (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    (Q : ℕ) {L : ℝ} (hL : 0 < L) (c : Parameters)
    (x : GridOpening (NodeReduction.Vertex D) c) (i : Fin D.requestCount)
    (path : (requestGraph D buying rental L i).Path
      (SparseSubdivision.source D i) (SparseSubdivision.target D i)) (calls : ℕ) :
    let result := (requestRunWithState D buying rental hb hc solver coins Q L c x i path calls).1
    let first := firstRequestNetwork D buying rental hb hc Q L c.denominator x.value i
    let second := (requestNetwork D buying rental hb hc Q L c.denominator x.value i).recoveryNetwork
      (fun a => (result.first.flow a : ℝ))
    (requestRunWithState D buying rental hb hc solver coins Q L c x i path calls).2 = calls + 2 ∧
    FlowCall solver first coins result.first.flow
      (2 * requestVertexCount D) (requestArcBound D)
      (2 * c.denominator) (firstCostBound D Q c) c.denominator ∧
    FlowCall solver second coins result.second.flow
      (2 * requestVertexCount D + 1) (recoveryArcBound D)
      (2 * requestVertexCount D + 1) (2 * (D.requestCount * Q)) (2 * requestVertexCount D + 1) ∧
    ((solver.execution first coins).cost : ℝ) + (solver.execution second coins).cost ≤
      timeEnvelope solver.timeConstant solver.exponent first.toInstance.m
        (2 * requestVertexCount D) (requestArcBound D)
        (2 * c.denominator) (firstCostBound D Q c) c.denominator +
      timeEnvelope solver.timeConstant solver.exponent second.toInstance.m
        (2 * requestVertexCount D + 1) (recoveryArcBound D)
        (2 * requestVertexCount D + 1) (2 * (D.requestCount * Q))
        (2 * requestVertexCount D + 1) := by
  let result := (requestRunWithState D buying rental hb hc solver coins Q L c x i path calls).1
  have first := first_input_bounds D buying rental hb hc Q hL c x i
  have second := second_input_bounds D buying rental hb hc Q hL c x i
    (fun a => (result.first.flow a : ℝ))
  exact runWithState_flow_calls solver coins (requestGraph D buying rental L i)
    c.positive (fun v => x.value v.val) (fun v => (x.bounded c v.val).1) (fun v => x.grid v.val)
    (requestBuying D buying rental hb hc Q L i)
    (requestRental D buying rental hb hc Q L i) path calls
    (2 * requestVertexCount D) (requestArcBound D)
    (2 * c.denominator) (firstCostBound D Q c) c.denominator
    (2 * requestVertexCount D + 1) (recoveryArcBound D)
    (2 * requestVertexCount D + 1) (2 * (D.requestCount * Q)) (2 * requestVertexCount D + 1)
    first second

end BuyAtBulkTight.Solver.ExecutableSparseCalls

#print axioms BuyAtBulkTight.Solver.ExecutableSparseCalls.requestRunWithState_resource_bounds
