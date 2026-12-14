import BuyAtBulkTight.Solver.SequentialModel
import BuyAtBulk.Model.CompactFlowDecomposition
import Mathlib.Data.Rat.BigOperators

set_option autoImplicit false

/-! Actual simple-path distributions and their directed transport flows. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open BuyAtBulk.CompactFlow
open scoped BigOperators
variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance pathFlowsDecEq : DecidableEq V := Classical.decEq _
local instance pathFlowsDecRel : DecidableRel G.Adj := Classical.decRel _

namespace UnitFlow

def nodeLoad (f : UnitFlow (G.Path s t)) (v : V) : ℝ :=
  ∑ p, f.mass p * (nodeVisits p.val v : ℝ)

def transport (f : UnitFlow (G.Path s t)) (u v : V) : ℝ :=
  ∑ p, f.mass p * (transportVisits p.val u v : ℝ)

theorem nodeLoad_eq (f : UnitFlow (G.Path s t)) (v : V) :
    f.nodeLoad G v = ∑ p, if v ∈ p.val.support then f.mass p else 0 := by
  simp only [nodeLoad, nodeVisits_path]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp

theorem nodeLoad_nonneg (f : UnitFlow (G.Path s t)) (v : V) : 0 ≤ f.nodeLoad G v := by
  rw [f.nodeLoad_eq G v]
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact f.nonneg p
  · rfl

theorem nodeLoad_le_one (f : UnitFlow (G.Path s t)) (v : V) : f.nodeLoad G v ≤ 1 := by
  rw [f.nodeLoad_eq G v, ← f.unit]
  apply Finset.sum_le_sum
  intro p _
  split_ifs
  · rfl
  · exact f.nonneg p

theorem transport_nonneg (f : UnitFlow (G.Path s t)) (u v : V) : 0 ≤ f.transport G u v :=
  Finset.sum_nonneg fun p _ => mul_nonneg (f.nonneg p)
    (by exact_mod_cast transportVisits_nonneg p.val u v)

theorem transport_nonedge (f : UnitFlow (G.Path s t)) (u v : V) (huv : ¬G.Adj u v) :
    f.transport G u v = 0 := by
  simp only [transport, transportVisits_nonedge _ u v huv, Rat.cast_zero, mul_zero, Finset.sum_const_zero]

theorem incoming (f : UnitFlow (G.Path s t)) (v : V) :
    f.nodeLoad G v = (∑ u, f.transport G u v) + if s=v then 1 else 0 := by
  simp only [nodeLoad, transport]
  simp_rw [visits_incoming]
  by_cases hs : s=v
  all_goals simp only [hs, ite_true, ite_false, Rat.cast_add, Rat.cast_sum, Rat.cast_one, Rat.cast_zero,
    mul_add, mul_one, mul_zero, add_zero, Finset.sum_add_distrib, Finset.mul_sum, f.unit]
  all_goals rw [Finset.sum_comm]

theorem outgoing (f : UnitFlow (G.Path s t)) (v : V) :
    f.nodeLoad G v = (∑ u, f.transport G v u) + if t=v then 1 else 0 := by
  simp only [nodeLoad, transport]
  simp_rw [visits_outgoing]
  by_cases ht : t=v
  all_goals simp only [ht, ite_true, ite_false, Rat.cast_add, Rat.cast_sum, Rat.cast_one, Rat.cast_zero,
    mul_add, mul_one, mul_zero, add_zero, Finset.sum_add_distrib, Finset.mul_sum, f.unit]
  all_goals rw [Finset.sum_comm]

theorem transport_le_one (f : UnitFlow (G.Path s t)) (u v : V) : f.transport G u v ≤ 1 := by
  have hs := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => f.transport_nonneg G u j) (Finset.mem_univ v)
  have ho := f.outgoing G u
  have hn : (0 : ℝ) ≤ if t=u then 1 else 0 := by split_ifs <;> norm_num
  have hl := f.nodeLoad_le_one G u
  linarith

end UnitFlow

/-- Actual rational decomposition discards residual circulations and cannot
increase any original node throughput. -/
theorem unitPathFlow_of_transport (transport : V → V → ℚ) (node : V → ℚ)
    (nonnegative : ∀ u v, 0 ≤ transport u v)
    (nonedge : ∀ u v, ¬G.Adj u v → transport u v = 0)
    (hin : ∀ v, node v = (∑ u, transport u v) + if s=v then 1 else 0)
    (hout : ∀ v, node v = (∑ u, transport v u) + if t=v then 1 else 0) :
    ∃ f : UnitFlow (G.Path s t), (∀ p, ∃ q : ℚ, f.mass p = q) ∧
      (∀ u v, f.transport G u v ≤ (transport u v : ℝ)) ∧
      (∀ v, f.nodeLoad G v ≤ (node v : ℝ)) := by
  classical
  have balance : ∀ v, (∑ u, transport v u)-(∑ u, transport u v) =
      1*((if s=v then 1 else 0)-(if t=v then 1 else 0)) := by
    intro v
    linarith [hin v, hout v]
  obtain ⟨w, hnon, hsum, harc, _⟩ := decompose_transport (G := G) transport s t 1
    (by norm_num) nonnegative nonedge balance
  let f : UnitFlow (G.Path s t) := {
    mass := fun p => (w p : ℝ)
    nonneg := fun p => by exact_mod_cast hnon p
    unit := by exact_mod_cast hsum }
  have arcs : ∀ u v, f.transport G u v ≤ (transport u v : ℝ) := by
    intro u v
    have hc := harc u v
    change (∑ p, (w p : ℝ)*(transportVisits p.val u v : ℝ)) ≤ _
    exact_mod_cast hc
  refine ⟨f, fun p => ⟨w p, rfl⟩, arcs, ?_⟩
  intro v
  rw [f.incoming G v]
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => arcs u v
  have hinc : (node v : ℝ) = (∑ u, (transport u v : ℝ)) + if s=v then 1 else 0 := by
    have hi := congrArg (fun q : ℚ => (q : ℝ)) (hin v)
    by_cases hv : s=v
    all_goals simpa only [hv, ite_true, ite_false, Rat.cast_add, Rat.cast_sum,
      Rat.cast_one, Rat.cast_zero] using hi
  rw [hinc]
  exact add_le_add hsum (le_refl _)

end BuyAtBulkTight.Solver.Sequential
