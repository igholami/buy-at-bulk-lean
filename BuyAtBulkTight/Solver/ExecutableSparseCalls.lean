import BuyAtBulkTight.Solver.ExecutableNetworkResources

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# The two actual MCF calls of the sparse one-request computation

Each call below records the fixed program execution, its exact output words,
their equality to the returned integral flow, and input/word/instruction
bounds. The second input is built from the returned first arc flow. The sum
bound charges precisely these two MCF executions; graph encoding, output
parsing, residual construction, and subsequent label/price work remain
separate machine-composition obligations.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSparseCalls

open MinCostFlow WordRAM ExecutableMinCostFlow ExecutableNetworkBounds
open ExecutableNetworkEncoding Sequential

local instance {V : Type} : DecidableEq V := Classical.decEq _
local instance {V : Type} (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

/-- One actual call and the particular integral vector parsed from its output. -/
structure FlowCall (solver : ExecutableMinCostFlow.Solver) {V A : Type}
    [Fintype V] [Fintype A] (N : FiniteNetwork V A) (coins : ℕ → Bool)
    (flow : A → ℤ) (n m capacity cost demand : ℕ) : Prop where
  input_bounds : EncodingBounds N.toInstance n m capacity cost demand
  execution : RunsTo (wordSize solver.wordConstant N.toInstance.encode) solver.program
    N.toInstance.encode coins (solver.execution N coins).output (solver.execution N coins).cost
  output_flow : (solver.execution N coins).output =
    1 :: (List.finRange N.toInstance.m).flatMap
      (fun e => encodeInt N.toInstance.limbWidth (N.encodeFlow flow e))
  cost_bound : ((solver.execution N coins).cost : ℝ) ≤
    timeEnvelope solver.timeConstant solver.exponent N.toInstance.m n m capacity cost demand
  word_bound : wordSize solver.wordConstant N.toInstance.encode ≤
    wordBound solver.wordConstant n m capacity cost demand

theorem flowCall_of_method (solver : ExecutableMinCostFlow.Solver) {V A : Type}
    [Fintype V] [Fintype A] (N : FiniteNetwork V A) (coins : ℕ → Bool)
    (feasible : ∃ f : A → ℝ, N.Feasible f) (n m capacity cost demand : ℕ)
    (bounds : EncodingBounds N.toInstance n m capacity cost demand) :
    FlowCall solver N coins (solver.integralMethod coins N feasible).flow
      n m capacity cost demand :=
  ⟨bounds, (solver.execution N coins).execution, solver.integralMethod_output N coins feasible,
    (solver.execution_resource_bound N coins n m capacity cost demand bounds).1,
    (solver.execution_resource_bound N coins n m capacity cost demand bounds).2⟩

/-- The counter, both encoded program executions, and their summed costs
belong to the very result returned by `runWithState`. -/
theorem runWithState_flow_calls (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
    {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (path : G.Path s t) (calls : ℕ)
    (n₁ m₁ capacity₁ cost₁ demand₁ n₂ m₂ capacity₂ cost₂ demand₂ : ℕ) :
    let result := (OneRequestExecution.runWithState G (solver.integralMethod coins)
      hM x hx grid buying rental path calls).1
    let first := perturbedSplitNetwork G M x buying rental s t
    let second := (splitNetwork G M x buying rental s t).recoveryNetwork
      (fun a => (result.first.flow a : ℝ))
    EncodingBounds first.toInstance n₁ m₁ capacity₁ cost₁ demand₁ →
    EncodingBounds second.toInstance n₂ m₂ capacity₂ cost₂ demand₂ →
    (OneRequestExecution.runWithState G (solver.integralMethod coins)
      hM x hx grid buying rental path calls).2 = calls + 2 ∧
    FlowCall solver first coins result.first.flow n₁ m₁ capacity₁ cost₁ demand₁ ∧
    FlowCall solver second coins result.second.flow n₂ m₂ capacity₂ cost₂ demand₂ ∧
    ((solver.execution first coins).cost : ℝ) + (solver.execution second coins).cost ≤
      timeEnvelope solver.timeConstant solver.exponent first.toInstance.m n₁ m₁ capacity₁ cost₁ demand₁ +
      timeEnvelope solver.timeConstant solver.exponent second.toInstance.m n₂ m₂ capacity₂ cost₂ demand₂ := by
  dsimp only
  let result := (OneRequestExecution.runWithState G (solver.integralMethod coins)
    hM x hx grid buying rental path calls).1
  let first := perturbedSplitNetwork G M x buying rental s t
  let second := (splitNetwork G M x buying rental s t).recoveryNetwork
    (fun a => (result.first.flow a : ℝ))
  intro firstBounds secondBounds
  have firstCall : FlowCall solver first coins result.first.flow n₁ m₁ capacity₁ cost₁ demand₁ :=
    flowCall_of_method solver first coins ⟨_, result.first.optimal.1⟩
      n₁ m₁ capacity₁ cost₁ demand₁ firstBounds
  have secondCall : FlowCall solver second coins result.second.flow n₂ m₂ capacity₂ cost₂ demand₂ :=
    flowCall_of_method solver second coins ⟨_, result.second.optimal.1⟩
      n₂ m₂ capacity₂ cost₂ demand₂ secondBounds
  exact ⟨OneRequestExecution.runWithState_calls G (solver.integralMethod coins)
    hM x hx grid buying rental path calls, firstCall, secondCall,
    add_le_add firstCall.cost_bound secondCall.cost_bound⟩

end BuyAtBulkTight.Solver.ExecutableSparseCalls
