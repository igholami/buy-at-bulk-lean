import BuyAtBulkTight.Solver.ResidualPotentialRecovery

set_option autoImplicit false

/-!
# A supplied second integral result determines its recovered labels

This adapter takes the particular result of the second minimum-cost-flow
invocation and applies the proved finite label traversal to it.  It does not
select a new recovery record.  Its optimality premise is an intermediate
composition interface; the closed construction instantiates it with the
proved integral-optimum theorem.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.FiniteNetwork

open MinCostFlow MinCostFlow.Scaling

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A)

/-- An identified integral result, with optimality against every real
feasible competitor. -/
structure IntegralFlowResult where
  flow : A → ℤ
  optimal : N.Optimal (fun a => (flow a : ℝ))

/-- Closed mathematical instantiation.  Selecting an optimum from the
proved theorem is not an implementation or a running-time claim. -/
def selectedIntegralResult (feasible : ∃ f : A → ℝ, N.Feasible f) : N.IntegralFlowResult :=
  ⟨Classical.choose (N.exists_integral_optimum feasible),
    Classical.choose_spec (N.exists_integral_optimum feasible)⟩

/-- Recover labels from this exact second result. -/
def recoveryOfIntegralResult (f : A → ℝ) (hf : N.Optimal f)
    (result : (N.recoveryNetwork f).IntegralFlowResult) : N.PotentialRecovery f := by
  classical
  let R := N.recoveryResidual f
  have zero := MCF.activeResidual_zero_optimal N.toInstance N.toInstance_valid
    (N.encodeFlow f) ((N.encoded_optimal_iff f).mpr hf)
  have closed : ∀ v : Fin R.n, ∀ p : R.DirectedWalk v v, 0 ≤ p.cost :=
    fun _ p => p.cost_nonneg_of_zero_optimal zero
  have labels := R.shortestRoutingNetwork_labels closed result.flow result.optimal
  have residual := R.shortestRouting_old_potential result.flow labels
  refine ⟨result.flow, result.optimal, labels, ?_, ?_⟩
  · intro a active
    have encoded : N.encodeFlow f (N.arcEquiv a) <
        (N.toInstance.edge (N.arcEquiv a)).upper := by
      simpa only [encodeFlow_arcEquiv, edge_arcEquiv, edgeData] using active
    have hr := residual (Fin.castAdd N.toInstance.m (N.arcEquiv a)) (by
      simp only [R, Fin.addCases_left, ite_eq_left encoded, Nat.zero_lt_one])
    change ((N.recoveryGraph f).propagateLabels result.flow (Fin.last N.toInstance.n)).1.labels
      ((N.recoveryResidual f).tail (Fin.castAdd N.toInstance.m (N.arcEquiv a))).castSucc -
        ((N.recoveryGraph f).propagateLabels result.flow (Fin.last N.toInstance.n)).1.labels
          ((N.recoveryResidual f).head (Fin.castAdd N.toInstance.m (N.arcEquiv a))).castSucc ≤
            (N.recoveryResidual f).cost (Fin.castAdd N.toInstance.m (N.arcEquiv a)) at hr
    rw [recoveryResidual_tail_forward, recoveryResidual_head_forward,
      recoveryResidual_cost_forward] at hr
    exact hr
  · intro a active
    have encoded : ((N.toInstance.edge (N.arcEquiv a)).lower : ℝ) <
        N.encodeFlow f (N.arcEquiv a) := by
      simpa only [encodeFlow_arcEquiv, edge_arcEquiv, edgeData] using active
    have hr := residual (Fin.natAdd N.toInstance.m (N.arcEquiv a)) (by
      simp only [R, Fin.addCases_right, ite_eq_left encoded, Nat.zero_lt_one])
    change ((N.recoveryGraph f).propagateLabels result.flow (Fin.last N.toInstance.n)).1.labels
      ((N.recoveryResidual f).tail (Fin.natAdd N.toInstance.m (N.arcEquiv a))).castSucc -
        ((N.recoveryGraph f).propagateLabels result.flow (Fin.last N.toInstance.n)).1.labels
          ((N.recoveryResidual f).head (Fin.natAdd N.toInstance.m (N.arcEquiv a))).castSucc ≤
            (N.recoveryResidual f).cost (Fin.natAdd N.toInstance.m (N.arcEquiv a)) at hr
    rw [recoveryResidual_tail_reverse, recoveryResidual_head_reverse,
      recoveryResidual_cost_reverse] at hr
    have inequality : N.recoveredPotential f result.flow (N.head a) -
        N.recoveredPotential f result.flow (N.tail a) ≤ -N.cost a := hr
    omega

@[simp] theorem recoveryOfIntegralResult_routing (f : A → ℝ) (hf : N.Optimal f)
    (result : (N.recoveryNetwork f).IntegralFlowResult) :
    (N.recoveryOfIntegralResult f hf result).routing = result.flow := rfl

end BuyAtBulkTight.Solver.FiniteNetwork

#print axioms BuyAtBulkTight.Solver.FiniteNetwork.recoveryOfIntegralResult
