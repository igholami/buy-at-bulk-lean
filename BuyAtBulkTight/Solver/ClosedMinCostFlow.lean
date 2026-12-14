import BuyAtBulkTight.Solver.ExecutableMinCostFlow
import BuyAtBulkTight.External.MinCostFlow.Final.Theorem11Goals

/-! Instantiation with the concrete, fully assembled minimum-cost-flow
program. The program is built from the named upstream machine packages;
it is not selected separately for each instance or from an optimum witness.
The execution proof follows the package assembly in the pinned dependency's
`NarrowTop/Theorem.lean`, with the same constants and instruction bound. -/

set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.ClosedMinCostFlow
open WordRAM MinCostFlow Filter Topology
open MinCostFlow.Scaling MinCostFlow.Scaling.Machine MinCostFlow.Final
open MinCostFlow.Narrow MinCostFlow.NarrowProg MinCostFlow.NarrowTop

def fromPackages (P : DyadicWithVConcretePrograms) (pkg : NarrowMainPkg)
    (bnds : NarrowBoundsPkg) : ExecutableMinCostFlow.Solver where
  program := narrowProgram P pkg
  wordConstant := bnds.wordMult P.scratchDegree
  timeConstant := bnds.timeConst (P.solver.regBound + 6)
    (3400 * scratchWordMultiplier 1 P.scratchDegree + P.solver.regBound + 6000)
    pkg.a0 narrowStage1Const
  exponent := bnds.timeExp P (P.solver.regBound + 6)
    (3400 * scratchWordMultiplier 1 P.scratchDegree + P.solver.regBound + 6000)
    pkg.a0 narrowStage1Const
  deterministic := narrowProgram_isDeterministic P pkg
  exponent_tendsto := bnds.timeExp_tendsto P _ _ _ _
  executions I valid coins := by
    have fits := bnds.fits (narrowSolverSpace_poly P.scratchDegree) I valid
    obtain ⟨inputLength, inputWords⟩ := bnds.wordsAndLen P.scratchDegree I
    let envelope : ℕ → ℕ → ℕ → ℕ → ℕ := fun _ m U C =>
      narrowStage1Const * bnds.stage1Env (narrowSolverTime P) m U C
    have monotone : ∀ n n' m m' u u' c c', n ≤ n' → m ≤ m' → u ≤ u' → c ≤ c' →
        envelope n m u c ≤ envelope n' m' u' c' :=
      fun _ _ _ _ _ _ _ _ _ hm hu hc => Nat.mul_le_mul_left narrowStage1Const
        (bnds.stage1Env_mono (narrowSolverTime_mono P) hm hu hc)
    have shape : ∀ (K : Circulation) (k : ℕ),
        narrowStage1Const * narrowStage1CostShape (narrowSolverTime P) K k ≤
          envelope K.n K.m (circMaxCapacity K) (circMaxCost K) :=
      fun K k => Nat.mul_le_mul_left narrowStage1Const
        (bnds.stage1Shape_le (narrowSolverTime_mono P) K k)
    obtain ⟨output, cost, run, correct, bound⟩ :=
      narrowProgram_runsTo P pkg envelope monotone shape valid fits inputLength inputWords coins
    refine ⟨output, cost, run, correct, ?_⟩
    have total : cost ≤ pkg.a0 *
        (I.n + I.m * (narrowMaxCapLimbs I + narrowMaxCostLimbs I + 1) + 1) +
        narrowStage1Const *
          (bnds.stage1Env (narrowSolverTime P) (3 * I.m)
            (FlowReduction.scalingCapacityBudget I I.maxCapacity) 1 +
           bnds.stage1Env (narrowSolverTime P) (2 * I.m) (2 * I.maxCapacity) I.maxCost) + 2 := by
      dsimp only [envelope] at bound ⊢
      rw [Nat.mul_add narrowStage1Const]
      omega
    exact bnds.cost_le_timeBound P (narrowSolverTime_mono P) (fun _ _ => le_rfl)
      pkg.a0 narrowStage1Const I cost total

/-- One concrete program and one collection of constants for every input. -/
def solver : ExecutableMinCostFlow.Solver :=
  fromPackages MinCostFlow.Final.DryRun.dryDyadicWithVBundle_proved
    (narrowMainPkg stage0CallsPkg) narrowBoundsPkg

theorem program_eq : solver.program =
    narrowProgram MinCostFlow.Final.DryRun.dryDyadicWithVBundle_proved
      (narrowMainPkg stage0CallsPkg) := rfl

theorem deterministic : solver.program.IsDeterministic := solver.deterministic

theorem exponent_tendsto : Tendsto solver.exponent atTop (𝓝 0) :=
  solver.exponent_tendsto

/-- Every well-formed input is handled by this same program, with the same
output simultaneously satisfying the execution, correctness and time bound. -/
theorem runs_correct (I : Instance) (valid : I.IsValid) (coins : ℕ → Bool) :
    ∃ output cost,
      RunsTo (wordSize solver.wordConstant I.encode) solver.program I.encode coins output cost ∧
        I.IsCorrectAnswer output ∧ (cost : ℝ) ≤ timeBound solver.timeConstant solver.exponent I :=
  solver.executions I valid coins

end BuyAtBulkTight.Solver.ClosedMinCostFlow

#print axioms BuyAtBulkTight.Solver.ClosedMinCostFlow.runs_correct
