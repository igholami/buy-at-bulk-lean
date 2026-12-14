import BuyAtBulkTight.Solver.ExecutableMinCostFlow
import BuyAtBulkTight.External.WordRAM.Link
import BuyAtBulkTight.External.WordRAM.Layout
import BuyAtBulkTight.External.MinCostFlow.Scaling.DeterministicExecution
import BuyAtBulkTight.External.MinCostFlow.Scaling.ModulePlacement

set_option autoImplicit false

/-!
# A verified MCF call inside a larger-word host

The host installs `WordRAM.runner`, whose proved `runner_spec` simulates
the original program's own wrapping word arithmetic. No monotonicity of
machine execution with respect to word size is assumed. Its output is the
same selected output used by the integral method, stored in a fresh region.

The simulator is imported from mahdi-jfri/WordRam, pinned commit
5e0efa9b01c6788c00b4e14df334179bd9aa7013, `WordRAM/Link.lean`, Apache-2.0.
Tape independence uses the original MinCostFlowAlmostLinear module
`MinCostFlow/Scaling/DeterministicExecution.lean`, commit
ed429e34c6c83449d922cad76e1cb47f26d7c4bf. Their licenses remain under
`External/WordRAM` and `External/MinCostFlow`.
-/

namespace BuyAtBulkTight.Solver.ExecutableMinCostFlow

open WordRAM MinCostFlow MinCostFlow.Scaling.Machine

/-- A deterministic top-level run has the same output and measured cost on
any random tape, including the tape supplied by the width simulator. -/
theorem replay_runsTo {w : ℕ} {program : Program} (deterministic : program.IsDeterministic)
    {input output : List ℕ} {cost : ℕ} {coins otherCoins : ℕ → Bool}
    (execution : RunsTo w program input coins output cost) :
    RunsTo w program input otherCoins output cost := by
  obtain ⟨fuel, execution⟩ := execution
  refine ⟨fuel, ?_⟩
  unfold WordRAM.run at execution ⊢
  rw [exec_eq_of_deterministic deterministic otherCoins coins fuel
    (.call 0 0 [.const input.length])
    { mem := initMem input, regs := fun _ => 0, pos := 0 } (by trivial)]
  exact execution

/-- A fixed host-call program; its entry takes `[input, length, heap]`. -/
def Solver.hostProgram (solver : Solver) : Program :=
  ⟨runner solver.program solver.wordConstant 0⟩

noncomputable section

namespace Solver

variable (solver : Solver) {V A : Type} [Fintype V] [Fintype A]
  (N : FiniteNetwork V A) (coins : ℕ → Bool)

def outputFlowWords (feasible : ∃ f : A → ℝ, N.Feasible f) : List ℕ :=
  1 :: (List.finRange N.toInstance.m).flatMap
    (fun e => encodeInt N.toInstance.limbWidth
      (N.encodeFlow (solver.integralMethod coins N feasible).flow e))

theorem outputFlowWords_eq (feasible : ∃ f : A → ℝ, N.Feasible f) :
    solver.outputFlowWords N coins feasible = (solver.execution N coins).output :=
  (solver.integralMethod_output N coins feasible).symm

/-- The call preserves existing memory and stores the same integral result
whose output words define the method. The explicit heap budget reserves the
inner address space used by the verified simulator. -/
def hostContract (feasible : ∃ f : A → ℝ, N.Feasible f) (w : ℕ) : Contract where
  pre args mem := ∃ input heap,
    args = [input, N.toInstance.encode.length, heap] ∧
    ListAt mem input N.toInstance.encode ∧
    input + N.toInstance.encode.length ≤ heap ∧ ZeroFrom mem heap ∧
    heap + 2 ^ (wordSize solver.wordConstant N.toInstance.encode + 1) + 2 ≤ 2 ^ w
  post args mem ret mem' :=
    ret = heapArg args + 1 + 2 ^ wordSize solver.wordConstant N.toInstance.encode ∧
    mem' (heapArg args) = (solver.outputFlowWords N coins feasible).length ∧
    ListAt mem' (heapArg args + 1) (solver.outputFlowWords N coins feasible) ∧
    (∀ address < heapArg args, mem' address = mem address) ∧ ZeroFrom mem' ret
  cost _ _ := runnerScale solver.program * ((solver.execution N coins).cost +
    N.toInstance.encode.length + wordSize solver.wordConstant N.toInstance.encode + 1)

theorem hostContract_pre_words (feasible : ∃ f : A → ℝ, N.Feasible f) (w : ℕ)
    (args : List ℕ) (mem : ℕ → ℕ) (pre : (solver.hostContract N coins feasible w).pre args mem) :
    ∀ arg ∈ args, arg < 2 ^ w := by
  obtain ⟨input, heap, rfl, _, before, _, budget⟩ := pre
  have heap_lt : heap < 2 ^ w := calc
    heap ≤ heap + 2 ^ (wordSize solver.wordConstant N.toInstance.encode + 1) :=
      Nat.le_add_right _ _
    _ < heap + 2 ^ (wordSize solver.wordConstant N.toInstance.encode + 1) + 2 :=
      Nat.lt_add_of_pos_right (by decide)
    _ ≤ 2 ^ w := budget
  intro arg member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> omega

/-- A reusable host procedure contract obtained from the proved width
simulator. The selected output survives arbitrary host random tapes. -/
theorem host_meetsContract {w b : ℕ} {program : Program}
    (installed : program.HasAt b (runner solver.program solver.wordConstant b))
    (feasible : ∃ f : A → ℝ, N.Feasible f) :
    MeetsContract w program b (solver.hostContract N coins feasible w) := by
  intro args mem pos hostCoins _ pre
  obtain ⟨input, heap, rfl, inputAt, before, zero, budget⟩ := pre
  have inner := replay_runsTo solver.deterministic
    (otherCoins := subBits w (wordSize solver.wordConstant N.toInstance.encode) pos hostCoins)
    (solver.execution N coins).execution
  obtain ⟨body, outcome, finalState, hostCost, bodyAt, run, returned,
      length, outputAt, frame, fresh, bound⟩ :=
    runner_spec installed before rfl inputAt zero budget inner
  refine ⟨body, bodyAt, outcome, finalState, hostCost, run, ?_, bound⟩
  change outcome.value = heap + 1 + 2 ^ wordSize solver.wordConstant N.toInstance.encode ∧
    finalState.mem heap = (solver.outputFlowWords N coins feasible).length ∧
    ListAt finalState.mem (heap + 1) (solver.outputFlowWords N coins feasible) ∧
    (∀ address < heap, finalState.mem address = mem address) ∧ ZeroFrom finalState.mem outcome.value
  rw [solver.outputFlowWords_eq N coins feasible]
  exact ⟨returned, length, outputAt, frame, by simpa only [returned] using fresh⟩

/-- A closed program installation for the reusable host-call contract. -/
theorem hostProgram_meetsContract (feasible : ∃ f : A → ℝ, N.Feasible f) (w : ℕ) :
    MeetsContract w solver.hostProgram 0 (solver.hostContract N coins feasible w) :=
  solver.host_meetsContract N coins (hasAt_self (runner solver.program solver.wordConstant 0)) feasible

end Solver

end

end BuyAtBulkTight.Solver.ExecutableMinCostFlow

#print axioms BuyAtBulkTight.Solver.ExecutableMinCostFlow.Solver.host_meetsContract
