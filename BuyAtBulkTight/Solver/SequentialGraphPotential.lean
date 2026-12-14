import BuyAtBulkTight.Solver.SequentialPathFlows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! Potential lower bounds on actual paths and exact potential pairing
with the directed transport of an actual unit simple-path distribution. -/

noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {V : Type} [Fintype V] (G : SimpleGraph V)
local instance graphPotentialDecEq : DecidableEq V := Classical.decEq _
local instance graphPotentialDecRel : DecidableRel G.Adj := Classical.decRel _

theorem walk_potential_lower (pin pout cost : V → ℝ)
    (node : ∀ v, pin v-pout v ≤ cost v)
    (transit : ∀ u v, G.Adj u v → pout u-pin v ≤ 0)
    {s t : V} (p : G.Walk s t) :
    pin s-pout t ≤ (p.support.map cost).sum := by
  induction p with
  | nil => simpa only [SimpleGraph.Walk.support_nil,List.map_singleton,List.sum_singleton] using node _
  | @cons u v w adjacent p ih =>
    simp only [SimpleGraph.Walk.support_cons,List.map_cons,List.sum_cons]
    linarith only [node u,transit u v adjacent,ih]

theorem path_potential_lower (pin pout cost : V → ℝ)
    (node : ∀ v, pin v-pout v ≤ cost v)
    (transit : ∀ u v, G.Adj u v → pout u-pin v ≤ 0)
    {s t : V} (p : G.Path s t) :
    pin s-pout t ≤ ∑ v ∈ p.val.support.toFinset, cost v := by
  have sum_eq := List.sum_toFinset cost p.property.support_nodup
  rw [sum_eq]
  exact walk_potential_lower G pin pout cost node transit p.val

namespace UnitFlow
variable {s t : V}

theorem potential_pairing (f : UnitFlow (G.Path s t)) (pin pout : V → ℝ) :
    (∑ v, (pin v-pout v)*f.nodeLoad G v) = pin s-pout t -
      ∑ u, ∑ v, (pout u-pin v)*f.transport G u v := by
  have incoming_pair : (∑ v, pin v*f.nodeLoad G v) =
      (∑ u, ∑ v, pin v*f.transport G u v)+pin s := by
    simp_rw [f.incoming G]
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_comm]
    simp
  have outgoing_pair : (∑ v, pout v*f.nodeLoad G v) =
      (∑ u, ∑ v, pout u*f.transport G u v)+pout t := by
    simp_rw [f.outgoing G]
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_ite,mul_one,mul_zero]
    simp
  have difference : (∑ u, ∑ v, (pout u-pin v)*f.transport G u v) =
      (∑ u, ∑ v, pout u*f.transport G u v)-
      (∑ u, ∑ v, pin v*f.transport G u v) := by
    simp only [sub_mul,Finset.sum_sub_distrib]
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [incoming_pair,outgoing_pair]
  ring

theorem potential_pairing_of_tight_transport (f : UnitFlow (G.Path s t))
    (pin pout : V → ℝ)
    (tight : ∀ u v, (pout u-pin v)*f.transport G u v = 0) :
    (∑ v, (pin v-pout v)*f.nodeLoad G v) = pin s-pout t := by
  rw [f.potential_pairing G pin pout]
  simp only [tight,Finset.sum_const_zero,sub_zero]

end UnitFlow

#print axioms path_potential_lower
#print axioms UnitFlow.potential_pairing_of_tight_transport

end BuyAtBulkTight.Solver.Sequential
