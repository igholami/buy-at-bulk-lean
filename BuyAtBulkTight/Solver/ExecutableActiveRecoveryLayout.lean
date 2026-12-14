import BuyAtBulkTight.Solver.ExecutableRecoveryFields
import BuyAtBulkTight.External.MinCostFlow.Scaling.ResidualLayout

set_option autoImplicit false

/-!
# Auxiliary graph records from the actual integral first flow

For zero lower capacities, activation is determined by two unsigned tests:
the returned flow is below the original capacity, and the returned flow is
positive. This file connects those tests and the original signed costs to
the precise native recovery graph. The graph builder can therefore work on
the compact returned flow array; no path decomposition is executed.

The forward/reverse block arrangement follows the Apache-2.0 upstream
`MinCostFlow/Scaling/ResidualLayout.lean`, commit
ed429e34c6c83449d922cad76e1cb47f26d7c4bf, by Mahdi JafariRaviz. Here active
arcs receive the recovery capacity n+1 and source arcs are appended.
-/

noncomputable section
attribute [local instance] Classical.propDecidable

namespace BuyAtBulkTight.Solver.ExecutableActiveRecoveryLayout

open MinCostFlow MinCostFlow.Scaling MinCostFlow.Scaling.Machine

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A) (flow : A → ℤ)

def originalWords (e : Fin N.toInstance.m) : List ℕ :=
  [(N.toInstance.edge e).tail, (N.toInstance.edge e).head, (N.toInstance.edge e).upper.toNat,
    if (N.toInstance.edge e).cost < 0 then 1 else 0, (N.toInstance.edge e).cost.natAbs]

def forwardWords (e : Fin N.toInstance.m) : List ℕ :=
  [(N.toInstance.edge e).tail, (N.toInstance.edge e).head,
    if (N.encodeFlow flow e).toNat < (N.toInstance.edge e).upper.toNat then N.toInstance.n + 1 else 0,
    if (N.toInstance.edge e).cost < 0 then 1 else 0, (N.toInstance.edge e).cost.natAbs]

def reverseWords (e : Fin N.toInstance.m) : List ℕ :=
  [(N.toInstance.edge e).head, (N.toInstance.edge e).tail,
    if 0 < (N.encodeFlow flow e).toNat then N.toInstance.n + 1 else 0,
    (1 - (if (N.toInstance.edge e).cost < 0 then 1 else 0)) *
      (if 0 < (N.toInstance.edge e).cost.natAbs then 1 else 0),
    (N.toInstance.edge e).cost.natAbs]

def sourceWords (v : Fin N.toInstance.n) : List ℕ :=
  [N.toInstance.n, v.val, N.toInstance.n + 1, 0, 0]

theorem encoded_bounds (zeroLower : ∀ a, N.lower a = 0)
    (feasible : N.Feasible (fun a => (flow a : ℝ))) (e : Fin N.toInstance.m) :
    (N.toInstance.edge e).lower = 0 ∧
    0 ≤ N.encodeFlow flow e ∧ N.encodeFlow flow e ≤ (N.toInstance.edge e).upper := by
  have lower : (N.toInstance.edge e).lower = 0 := by
    obtain ⟨a, rfl⟩ := N.arcEquiv.surjective e
    rw [N.edge_arcEquiv]
    exact zeroLower a
  have bounds := ((N.encoded_feasible_iff _).mpr feasible).2 e
  rw [lower, Int.cast_zero] at bounds
  change (0 : ℝ) ≤ ((N.encodeFlow flow e : ℤ) : ℝ) ∧
    ((N.encodeFlow flow e : ℤ) : ℝ) ≤ ((N.toInstance.edge e).upper : ℝ) at bounds
  refine ⟨lower, ?_, ?_⟩
  · exact_mod_cast bounds.1
  · exact_mod_cast bounds.2

theorem forward_test (zeroLower : ∀ a, N.lower a = 0)
    (feasible : N.Feasible (fun a => (flow a : ℝ))) (e : Fin N.toInstance.m) :
    N.encodeFlow (fun a => (flow a : ℝ)) e < ((N.toInstance.edge e).upper : ℝ) ↔
      (N.encodeFlow flow e).toNat < (N.toInstance.edge e).upper.toNat := by
  have bounds := encoded_bounds N flow zeroLower feasible e
  have integerTest : N.encodeFlow flow e < (N.toInstance.edge e).upper ↔
      (N.encodeFlow flow e).toNat < (N.toInstance.edge e).upper.toNat := by omega
  rw [← integerTest]
  change ((N.encodeFlow flow e : ℤ) : ℝ) < ((N.toInstance.edge e).upper : ℝ) ↔ _
  constructor <;> intro comparison <;> exact_mod_cast comparison

theorem reverse_test (zeroLower : ∀ a, N.lower a = 0)
    (feasible : N.Feasible (fun a => (flow a : ℝ))) (e : Fin N.toInstance.m) :
    ((N.toInstance.edge e).lower : ℝ) < N.encodeFlow (fun a => (flow a : ℝ)) e ↔
      0 < (N.encodeFlow flow e).toNat := by
  have bounds := encoded_bounds N flow zeroLower feasible e
  rw [bounds.1, Int.cast_zero]
  have integerTest : (0 : ℤ) < N.encodeFlow flow e ↔ 0 < (N.encodeFlow flow e).toNat := by omega
  rw [← integerTest]
  change (0 : ℝ) < ((N.encodeFlow flow e : ℤ) : ℝ) ↔ _
  constructor <;> intro comparison <;> exact_mod_cast comparison

theorem forward_graph_record (zeroLower : ∀ a, N.lower a = 0)
    (feasible : N.Feasible (fun a => (flow a : ℝ))) (e : Fin N.toInstance.m) :
    (N.recoveryGraph (fun a => (flow a : ℝ))).solverEdgeWords
      (Fin.castAdd N.toInstance.n (Fin.castAdd N.toInstance.m e)) = forwardWords N flow e := by
  simp only [FiniteNetwork.recoveryGraph, Circulation.shortestRoutingGraph,
    Circulation.solverEdgeWords, FiniteNetwork.recoveryResidual, MCF.activeResidual,
    Fin.addCases_left, FlowReduction.shiftedGraph, forwardWords,
    forward_test N flow zeroLower feasible e]
  split <;> rfl

theorem reverse_graph_record (zeroLower : ∀ a, N.lower a = 0)
    (feasible : N.Feasible (fun a => (flow a : ℝ))) (e : Fin N.toInstance.m) :
    (N.recoveryGraph (fun a => (flow a : ℝ))).solverEdgeWords
      (Fin.castAdd N.toInstance.n (Fin.natAdd N.toInstance.m e)) = reverseWords N flow e := by
  simp only [FiniteNetwork.recoveryGraph, Circulation.shortestRoutingGraph,
    Circulation.solverEdgeWords, FiniteNetwork.recoveryResidual, MCF.activeResidual,
    Fin.addCases_left, Fin.addCases_right, FlowReduction.shiftedGraph, reverseWords,
    reverse_test N flow zeroLower feasible e, Int.natAbs_neg, negatedCostSign_eq]
  split <;> rfl

theorem source_graph_record (v : Fin N.toInstance.n) :
    (N.recoveryGraph (fun a => (flow a : ℝ))).solverEdgeWords
      (Fin.natAdd (N.toInstance.m + N.toInstance.m) v) = sourceWords N v := by
  simp only [FiniteNetwork.recoveryGraph, Circulation.shortestRoutingGraph,
    Circulation.solverEdgeWords, FiniteNetwork.recoveryResidual, MCF.activeResidual,
    Fin.addCases_right, Fin.val_last, Fin.val_castSucc, sourceWords]
  norm_num

end BuyAtBulkTight.Solver.ExecutableActiveRecoveryLayout

#print axioms BuyAtBulkTight.Solver.ExecutableActiveRecoveryLayout.forward_graph_record
#print axioms BuyAtBulkTight.Solver.ExecutableActiveRecoveryLayout.reverse_graph_record
