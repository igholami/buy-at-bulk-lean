import BuyAtBulkTight.Solver.ExecutableNetworkEncoding
import BuyAtBulkTight.External.MinCostFlow.Statement.Main

set_option autoImplicit false

/-!
# A fixed MCF machine supplies the integral-result method

This module uses exactly `MinCostFlowStatement`: one fixed deterministic
program, one word-size multiplier, one real time constant, and one vanishing
exponent function. An identified successful execution is selected for each
encoded network, and its actual output is parsed by `decodedFlow`.

The theorem accepting `MinCostFlowStatement` is an intermediate composition
interface. It introduces no axiom and does not assert that the large upstream
runtime theorem has already been instantiated. The final project wrapper can
supply that proved theorem without changing any result-producing operation
below. Input construction, decoding, and surrounding algorithm work are not
charged to the MCF program's instruction bound.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableMinCostFlow

open MinCostFlow WordRAM Filter Topology
open ExecutableNetworkEncoding

/-- The data and proof fields of the precise upstream machine statement. -/
structure Solver where
  program : Program
  wordConstant : ℕ
  timeConstant : ℝ
  exponent : ℕ → ℝ
  deterministic : program.IsDeterministic
  exponent_tendsto : Tendsto exponent atTop (𝓝 0)
  executions : ∀ I : Instance, I.IsValid → ∀ coins, ∃ output cost,
    RunsTo (wordSize wordConstant I.encode) program I.encode coins output cost ∧
      I.IsCorrectAnswer output ∧ (cost : ℝ) ≤ timeBound timeConstant exponent I

theorem exists_solver (statement : MinCostFlowStatement) : Nonempty Solver := by
  obtain ⟨program, words, constant, exponent, deterministic, vanishing, executions⟩ := statement
  exact ⟨⟨program, words, constant, exponent, deterministic, vanishing, executions⟩⟩

/-- The program and all constants are chosen once, independently of inputs. -/
def ofStatement (statement : MinCostFlowStatement) : Solver :=
  Classical.choice (exists_solver statement)

namespace Solver

variable (solver : Solver) {V A : Type} [Fintype V] [Fintype A]
  (N : FiniteNetwork V A) (coins : ℕ → Bool)

/-- The recorded time is the cost of this same recorded execution. -/
structure BoundedAnswer extends ExecutedAnswer N solver.program solver.wordConstant coins where
  time_bound : (cost : ℝ) ≤ timeBound solver.timeConstant solver.exponent N.toInstance

theorem exists_boundedAnswer : Nonempty (BoundedAnswer solver N coins) := by
  obtain ⟨output, cost, execution, correct, bound⟩ :=
    solver.executions N.toInstance N.toInstance_valid coins
  exact ⟨⟨⟨output, cost, execution, correct⟩, bound⟩⟩

/-- A selected execution of the fixed program. Its vector will be obtained
only by parsing its output words. -/
def answer : BoundedAnswer solver N coins :=
  Classical.choice (exists_boundedAnswer solver N coins)

def execution : ExecutedAnswer N solver.program solver.wordConstant coins :=
  (solver.answer N coins).toExecutedAnswer

theorem execution_time_bound :
    ((solver.execution N coins).cost : ℝ) ≤
      timeBound solver.timeConstant solver.exponent N.toInstance :=
  (solver.answer N coins).time_bound

/-- Every returned integral vector comes from this program's output. -/
def integralMethod : Sequential.OneRequestExecution.IntegralMethod :=
  integralMethodOfExecutions solver.program solver.wordConstant coins
    (fun network _ => solver.execution network coins)

theorem integralMethod_flow (feasible : ∃ f : A → ℝ, N.Feasible f) :
    (solver.integralMethod coins N feasible).flow =
      N.decodeFlow ((decodeAnswer N.toInstance (solver.execution N coins).output).getD
        (fun _ => 0)) := rfl

theorem integralMethod_output (feasible : ∃ f : A → ℝ, N.Feasible f) :
    (solver.execution N coins).output = 1 :: (List.finRange N.toInstance.m).flatMap
      (fun e => encodeInt N.toInstance.limbWidth
        (N.encodeFlow (solver.integralMethod coins N feasible).flow e)) :=
  decodedFlow_encoding N feasible _ (solver.execution N coins).correct

/-- Actual machine execution, exact parsed flow, and instruction bound are
packaged together for the same selected output. -/
theorem integralMethod_spec (feasible : ∃ f : A → ℝ, N.Feasible f) :
    RunsTo (wordSize solver.wordConstant N.toInstance.encode) solver.program
      N.toInstance.encode coins (solver.execution N coins).output (solver.execution N coins).cost ∧
    (solver.execution N coins).output = 1 :: (List.finRange N.toInstance.m).flatMap
      (fun e => encodeInt N.toInstance.limbWidth
        (N.encodeFlow (solver.integralMethod coins N feasible).flow e)) ∧
    ((solver.execution N coins).cost : ℝ) ≤
      timeBound solver.timeConstant solver.exponent N.toInstance :=
  ⟨(solver.execution N coins).execution, solver.integralMethod_output N coins feasible,
    solver.execution_time_bound N coins⟩

end Solver

end BuyAtBulkTight.Solver.ExecutableMinCostFlow

#print axioms BuyAtBulkTight.Solver.ExecutableMinCostFlow.exists_solver
#print axioms BuyAtBulkTight.Solver.ExecutableMinCostFlow.Solver.integralMethod_spec
