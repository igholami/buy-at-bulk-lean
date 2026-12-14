import BuyAtBulkTight.Solver.OneRequestExecution
import BuyAtBulkTight.Solver.ResidualPotentialMagnitude
import BuyAtBulkTight.External.MinCostFlow.Scaling.PropagateLabelsProgram
import BuyAtBulkTight.External.MinCostFlow.Scaling.LabelOutputLayout
import BuyAtBulkTight.External.MinCostFlow.Scaling.ModulePlacement

set_option autoImplicit false

/-!
# The actual machine traversal stores the recovered potential

This module installs the original label-propagation program from
Mahdi JafariRaviz's MinCostFlowAlmostLinear, commit
ed429e34c6c83449d922cad76e1cb47f26d7c4bf, Apache-2.0, original modules
`MinCostFlow/Scaling/PropagateLabelsProgram.lean` and `LabelOutputLayout.lean`.
The upstream source and license remain in `External/MinCostFlow`.

The program traverses the exact second integral result on the residual graph
of the exact first result. Its signed output table is the existing
`recoveredPotential`, and hence `OneRequestExecution.Result.potential`.
The explicit initialized layout discharges its input representation and
nonnegative-flow conditions. Only numerical word budgets remain as premises.
The bound counts the traversal instructions; it does not count either MCF
call or construction of the input layout.
-/

namespace BuyAtBulkTight.Solver.ExecutablePotentialRecovery

open WordRAM MinCostFlow.Scaling MinCostFlow.Scaling.Machine

/-- A fixed program, with the propagation entry at procedure zero. -/
def program : Program := ⟨propagateLabelsModule 0⟩

theorem program_noRand : ∀ body ∈ program.procs, body.NoRand :=
  propagateLabelsModule_noRand 0

noncomputable section

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A)

/-- The auxiliary graph followed by the particular returned routing vector. -/
def inputWords (f : A → ℝ) (routing : Fin (N.recoveryGraph f).m → ℤ) : List ℕ :=
  (N.recoveryGraph f).solverWords ++ List.ofFn (fun e => (routing e).toNat)

def inputArguments (f : A → ℝ) (routing : Fin (N.recoveryGraph f).m → ℤ) : List ℕ :=
  [0, (N.recoveryGraph f).solverWords.length, N.toInstance.n,
    (inputWords N f routing).length]

theorem inputWords_length (f : A → ℝ) (routing : Fin (N.recoveryGraph f).m → ℤ) :
    (inputWords N f routing).length = 2 + 6 * (N.recoveryGraph f).m := by
  simp only [inputWords, List.length_append, Circulation.solverWords_length,
    List.length_ofFn]
  omega

/-- The original traversal state contains exactly the project potential at
the old vertex indices, without copying the signed labels. -/
theorem table_eq_recoveredPotential (f : A → ℝ)
    (routing : Fin (N.recoveryGraph f).m → ℤ) {mem : ℕ → ℕ} {base bound : ℕ}
    (state : LabelStateAt mem base bound
      ((N.recoveryGraph f).propagateLabels routing (Fin.last N.toInstance.n)).1) :
    SignedTableAt mem (labelLabels base)
      (fun v : Fin N.toInstance.n => N.recoveredPotential f routing (N.vertexEquiv.symm v)) := by
  simpa only [FiniteNetwork.recoveredPotential, Equiv.apply_symm_apply] using
    state.labels.castSucc

/-- The original execution contract, strengthened with its precise output
view in the finite-network vertex numbering. -/
def contract (w C : ℕ) (f : A → ℝ)
    (routing : Fin (N.recoveryGraph f).m → ℤ) : Contract where
  pre := (propagateLabelsContract w C (N.recoveryGraph f) routing
    (Fin.last N.toInstance.n)).pre
  post args mem ret mem' :=
    (propagateLabelsContract w C (N.recoveryGraph f) routing
      (Fin.last N.toInstance.n)).post args mem ret mem' ∧
    SignedTableAt mem' (labelLabels (heapArg args))
      (fun v : Fin N.toInstance.n => N.recoveredPotential f routing (N.vertexEquiv.symm v))
  cost := (propagateLabelsContract w C (N.recoveryGraph f) routing
    (Fin.last N.toInstance.n)).cost

theorem program_meetsContract (w C : ℕ) (f : A → ℝ)
    (routing : Fin (N.recoveryGraph f).m → ℤ) :
    MeetsContract w program 0 (contract N w C f routing) := by
  have original := propagateLabels_meetsContract (w := w)
    (hasAt_self (propagateLabelsModule 0)) C (N.recoveryGraph f) routing
    (Fin.last N.toInstance.n)
  intro args mem pos coins words pre
  obtain ⟨body, installed, outcome, finalState, cost, execution, post, bound⟩ :=
    original args mem pos coins words pre
  exact ⟨body, installed, outcome, finalState, cost, execution,
    ⟨post, table_eq_recoveredPotential N f routing post.2.2.1⟩, bound⟩

/-- Feasibility of the actual second result supplies all flow-word bounds.
The chosen input list supplies the graph, vector, disjointness, and zero tail. -/
theorem initialized_pre (w C : ℕ) (f : A → ℝ)
    (result : (N.recoveryNetwork f).IntegralFlowResult)
    (costs : ∀ a, (N.cost a).natAbs ≤ C)
    (labelBudget : ((N.recoveryGraph f).m + 1) * C < 2 ^ w)
    (spaceBudget : 7 + 5 * (N.recoveryGraph f).n + 12 * (N.recoveryGraph f).m < 2 ^ w)
    (smallWords : 8 < 2 ^ w) :
    (∀ a ∈ inputArguments N f result.flow, a < 2 ^ w) ∧
    (contract N w C f result.flow).pre (inputArguments N f result.flow)
      (initMem (inputWords N f result.flow)) := by
  have inputLength := inputWords_length N f result.flow
  have graphLength := (N.recoveryGraph f).solverWords_length
  have root_lt : N.toInstance.n < (N.recoveryGraph f).n := Nat.lt_succ_self _
  have fields := listAt_append.mp (listAt_initMem (inputWords N f result.flow))
  have values (e : Fin (N.recoveryGraph f).m) :
      0 ≤ result.flow e ∧ (result.flow e).toNat < 2 ^ w := by
    have feasible := result.optimal.1.2 e
    have nonneg : 0 ≤ result.flow e := by
      have lower : (N.recoveryNetwork f).lower e = 0 := rfl
      have h : (0 : ℝ) ≤ result.flow e := by
        simpa only [lower, Int.cast_zero] using feasible.1
      exact_mod_cast h
    have upper : result.flow e ≤ ((N.recoveryGraph f).capacity e : ℤ) := by
      have h : (result.flow e : ℝ) ≤ ((N.recoveryGraph f).capacity e : ℝ) := feasible.2
      exact_mod_cast h
    have bounded : (result.flow e).toNat ≤ (N.recoveryGraph f).n := by
      have ht := Int.toNat_le_toNat upper
      simp only [Int.toNat_natCast] at ht
      exact ht.trans ((N.recoveryGraph_bounds f).2.2 e)
    exact ⟨nonneg, lt_of_le_of_lt bounded (by omega)⟩
  constructor
  · intro a member
    simp only [inputArguments, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> omega
  · refine ⟨0, (N.recoveryGraph f).solverWords.length, (inputWords N f result.flow).length,
      rfl, fields.1, ?_, ?_, ?_, values, N.recoveryGraph_costsBounded f C costs,
      labelBudget, zeroFrom_initMem _, ?_, smallWords⟩
    · simpa only [Nat.zero_add] using fields.2
    · omega
    · omega
    · omega

/-- Concrete machine execution of the initialized second-flow traversal.
The cost and sufficient word budgets use the original network's dimensions. -/
theorem runs (w C : ℕ) (f : A → ℝ)
    (result : (N.recoveryNetwork f).IntegralFlowResult)
    (costs : ∀ a, (N.cost a).natAbs ≤ C)
    (labelBudget : (2 * Fintype.card A + Fintype.card V + 1) * C < 2 ^ w)
    (spaceBudget : 12 + 17 * Fintype.card V + 24 * Fintype.card A < 2 ^ w)
    (smallWords : 8 < 2 ^ w) (coins : ℕ → Bool) :
    ∃ outcome finalState cost,
      Runs w program coins (propagateLabelsBody 1 9)
        (startState (inputArguments N f result.flow)
          (initMem (inputWords N f result.flow)) 0) outcome finalState cost ∧
      SignedTableAt finalState.mem (labelLabels (inputWords N f result.flow).length)
        (fun v : Fin N.toInstance.n => N.recoveredPotential f result.flow (N.vertexEquiv.symm v)) ∧
      cost ≤ 3000 * (2 * Fintype.card A + Fintype.card V) + 800 ∧
      ZeroFrom finalState.mem outcome.value := by
  have sizes := N.recoveryGraph_bounds f
  have ready := initialized_pre N w C f result costs
    (by
      change (N.toInstance.m + N.toInstance.m + N.toInstance.n + 1) * C < 2 ^ w
      simpa only [N.toInstance_m, N.toInstance_n, two_mul] using labelBudget)
    (by rw [sizes.1, sizes.2.1]; omega) smallWords
  obtain ⟨body, installed, outcome, finalState, cost, execution, post, bound⟩ :=
    program_meetsContract N w C f result.flow
      (inputArguments N f result.flow) (initMem (inputWords N f result.flow))
      0 coins ready.1 ready.2
  have body_eq : body = propagateLabelsBody 1 9 := by
    simpa only [program, propagateLabelsModule, List.getElem?_cons_zero,
      Option.some.injEq] using installed.symm
  subst body
  refine ⟨outcome, finalState, cost, execution, ?_, ?_, post.1.2.2.2.1⟩
  · exact post.2
  · change cost ≤ 3000 * (N.toInstance.m + N.toInstance.m + N.toInstance.n) + 800 at bound
    simpa only [N.toInstance_m, N.toInstance_n, two_mul] using bound

end

end BuyAtBulkTight.Solver.ExecutablePotentialRecovery

noncomputable section

namespace BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Result

open WordRAM MinCostFlow.Scaling.Machine
open ExecutablePotentialRecovery

variable {V : Type} [Fintype V] {G : SimpleGraph V} {M : ℕ} {x : V → ℝ}
  {buying rental : V → ℤ} {s t : V}
  (result : Result G M x buying rental s t)

local instance : DecidableEq V := Classical.decEq _
local instance : DecidableRel G.Adj := Classical.decRel _

/-- The machine's signed output table is exactly the potential used to form
this result's integer masked prices. Both integral results are unchanged. -/
theorem potential_machine_runs (w C : ℕ)
    (costs : ∀ a, (splitCost G buying rental a).natAbs ≤ C)
    (labelBudget : (2 * Fintype.card (SplitArc G) +
      Fintype.card (SplitVertex V) + 1) * C < 2 ^ w)
    (spaceBudget : 12 + 17 * Fintype.card (SplitVertex V) +
      24 * Fintype.card (SplitArc G) < 2 ^ w)
    (smallWords : 8 < 2 ^ w) (coins : ℕ → Bool) :
    let N := splitNetwork G M x buying rental s t
    let raw := fun a => (result.first.flow a : ℝ)
    ∃ outcome finalState cost,
      Runs w program coins (propagateLabelsBody 1 9)
        (startState (inputArguments N raw result.second.flow)
          (initMem (inputWords N raw result.second.flow)) 0) outcome finalState cost ∧
      SignedTableAt finalState.mem (labelLabels (inputWords N raw result.second.flow).length)
        (fun v : Fin N.toInstance.n => result.potential (N.vertexEquiv.symm v)) ∧
      cost ≤ 3000 * (2 * Fintype.card (SplitArc G) + Fintype.card (SplitVertex V)) + 800 ∧
      ZeroFrom finalState.mem outcome.value :=
  ExecutablePotentialRecovery.runs (splitNetwork G M x buying rental s t)
    w C (fun a => (result.first.flow a : ℝ)) result.second costs
    labelBudget spaceBudget smallWords coins

end BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Result

#print axioms BuyAtBulkTight.Solver.ExecutablePotentialRecovery.runs
#print axioms BuyAtBulkTight.Solver.Sequential.OneRequestExecution.Result.potential_machine_runs
