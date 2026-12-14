import BuyAtBulkTight.Solver.OneRequestExecutionNative
import BuyAtBulkTight.Solver.ExecutableSparseCalls
import BuyAtBulkTight.Solver.ExecutableFinNetworkResources

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Resource bounds for the actual native-recovery state transition

The first call keeps the split-network encoding. The second call uses the
direct native Fin encoding from the same returned first flow. This file
records the executions and exact output identities of `Native.runWithState`,
and charges the two recorded MCF costs. Surrounding encoding, array decoding,
and traversal instructions are accounted for by their separate machine
contracts rather than silently included in this two-call sum.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableNativeRequestCalls

open WordRAM MinCostFlow ExecutableMinCostFlow ExecutableNetworkBounds
open Sequential ExecutableSparseCalls

local instance {V : Type} : DecidableEq V := Classical.decEq _
local instance {V : Type} (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

theorem native_encodingBounds {n m : ℕ} (N : FiniteNetwork (Fin n) (Fin m))
    (nBound mBound capacity cost demand : ℕ) (vertices : n ≤ nBound) (arcs : m ≤ mBound)
    (inputs : SparseRestricted.NetworkInputBounds N capacity cost demand) :
    EncodingBounds (ExecutableFinNetworkEncoding.toInstance N) nBound mBound capacity cost demand := by
  apply encodingBounds_of_data _ (ExecutableFinNetworkEncoding.valid N) _ _ _ _ _ vertices
    (by simpa only [ExecutableFinNetworkEncoding.toInstance_m] using arcs)
  constructor
  · intro edge member
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp member
    have bounds := inputs.1 e
    refine ⟨?_, bounds.2.2.1, bounds.2.2.2⟩
    change (N.lower e).natAbs ≤ capacity
    rw [bounds.1, Int.natAbs_zero]
    exact Nat.zero_le _
  · intro z member
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp member
    exact inputs.2 v

structure NativeFlowCall (solver : ExecutableMinCostFlow.Solver) {n m : ℕ}
    (N : FiniteNetwork (Fin n) (Fin m)) (coins : ℕ → Bool) (flow : Fin m → ℤ)
    (nBound mBound capacity cost demand : ℕ) : Prop where
  input_bounds : EncodingBounds (ExecutableFinNetworkEncoding.toInstance N)
    nBound mBound capacity cost demand
  execution : RunsTo (wordSize solver.wordConstant (ExecutableFinNetworkEncoding.toInstance N).encode)
    solver.program (ExecutableFinNetworkEncoding.toInstance N).encode coins
    (ExecutableFinMinCostFlow.answer solver N coins).output (ExecutableFinMinCostFlow.answer solver N coins).cost
  output_flow : (ExecutableFinMinCostFlow.answer solver N coins).output =
    1 :: (List.finRange (ExecutableFinNetworkEncoding.toInstance N).m).flatMap
      (fun e => encodeInt (ExecutableFinNetworkEncoding.toInstance N).limbWidth
        (ExecutableFinNetworkEncoding.encodeFlow N flow e))
  cost_bound : ((ExecutableFinMinCostFlow.answer solver N coins).cost : ℝ) ≤
    timeEnvelope solver.timeConstant solver.exponent (ExecutableFinNetworkEncoding.toInstance N).m
      nBound mBound capacity cost demand
  word_bound : wordSize solver.wordConstant (ExecutableFinNetworkEncoding.toInstance N).encode ≤
    wordBound solver.wordConstant nBound mBound capacity cost demand

theorem nativeFlowCall_of_result (solver : ExecutableMinCostFlow.Solver) {n m : ℕ}
    (N : FiniteNetwork (Fin n) (Fin m)) (coins : ℕ → Bool) (feasible : ∃ flow, N.Feasible flow)
    (nBound mBound capacity cost demand : ℕ)
    (bounds : EncodingBounds (ExecutableFinNetworkEncoding.toInstance N)
      nBound mBound capacity cost demand) :
    NativeFlowCall solver N coins (ExecutableFinMinCostFlow.result solver N coins feasible).flow
      nBound mBound capacity cost demand :=
  ⟨bounds, (ExecutableFinMinCostFlow.answer solver N coins).execution,
    ExecutableFinMinCostFlow.result_output solver N coins feasible,
    (ExecutableFinMinCostFlow.answer solver N coins).time_bound.trans
      (timeBound_le _ _ _ _ _ _ _ _ bounds), bounds.word_size solver.wordConstant⟩

theorem runWithState_resource_bounds (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (path : G.Path s t) (calls : ℕ)
    (n₁ m₁ capacity₁ cost₁ demand₁ n₂ m₂ capacity₂ cost₂ demand₂ : ℕ) :
    let result := (OneRequestExecution.Native.runWithState G solver coins hM x hx grid buying rental path calls).1
    let first := perturbedSplitNetwork G M x buying rental s t
    let second := (splitNetwork G M x buying rental s t).recoveryNetwork
      (fun a => (result.first.flow a : ℝ))
    EncodingBounds first.toInstance n₁ m₁ capacity₁ cost₁ demand₁ →
    EncodingBounds (ExecutableFinNetworkEncoding.toInstance second) n₂ m₂ capacity₂ cost₂ demand₂ →
    (OneRequestExecution.Native.runWithState G solver coins hM x hx grid buying rental path calls).2 = calls + 2 ∧
    FlowCall solver first coins result.first.flow n₁ m₁ capacity₁ cost₁ demand₁ ∧
    NativeFlowCall solver second coins result.second.flow n₂ m₂ capacity₂ cost₂ demand₂ ∧
    ((solver.execution first coins).cost : ℝ) + (ExecutableFinMinCostFlow.answer solver second coins).cost ≤
      timeEnvelope solver.timeConstant solver.exponent first.toInstance.m n₁ m₁ capacity₁ cost₁ demand₁ +
      timeEnvelope solver.timeConstant solver.exponent (ExecutableFinNetworkEncoding.toInstance second).m
        n₂ m₂ capacity₂ cost₂ demand₂ := by
  dsimp only
  let result := (OneRequestExecution.Native.runWithState G solver coins hM x hx grid buying rental path calls).1
  let first := perturbedSplitNetwork G M x buying rental s t
  let second := (splitNetwork G M x buying rental s t).recoveryNetwork
    (fun a => (result.first.flow a : ℝ))
  intro firstBounds secondBounds
  have firstCall : FlowCall solver first coins result.first.flow n₁ m₁ capacity₁ cost₁ demand₁ :=
    flowCall_of_method solver first coins ⟨_, result.first.optimal.1⟩
      n₁ m₁ capacity₁ cost₁ demand₁ firstBounds
  have secondCall : NativeFlowCall solver second coins result.second.flow n₂ m₂ capacity₂ cost₂ demand₂ :=
    nativeFlowCall_of_result solver second coins ⟨_, result.second.optimal.1⟩
      n₂ m₂ capacity₂ cost₂ demand₂ secondBounds
  exact ⟨OneRequestExecution.Native.runWithState_calls G solver coins
      hM x hx grid buying rental path calls, firstCall, secondCall,
    add_le_add firstCall.cost_bound secondCall.cost_bound⟩

end BuyAtBulkTight.Solver.ExecutableNativeRequestCalls

#print axioms BuyAtBulkTight.Solver.ExecutableNativeRequestCalls.runWithState_resource_bounds
