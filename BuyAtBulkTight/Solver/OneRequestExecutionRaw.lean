import BuyAtBulkTight.Solver.PerturbedFlowSplit
import BuyAtBulkTight.Solver.SequentialGraphOracle

set_option autoImplicit false

/-!
# Compact semantics of the perturbed first flow

The first integral result is retained as an arc flow.  A path decomposition
is used only in the proof: comparison with its canonical relift forces exact
agreement of every transit amount and every resource throughput.  Consequently
the throughput and residual input can be computed from the original integer
arc result without executing the path decomposition or the relift.

No operation bound is claimed in this file.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.FiniteNetwork

open scoped BigOperators

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A)

omit [Fintype V] in
theorem perturbed_objective (U : ℕ) (f : A → ℝ) :
    (N.perturbed U).objective f =
      (N.perturbationScale U : ℝ) * N.objective f + ∑ a, f a := by
  simp only [objective, perturbed, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_one, add_mul, one_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

end BuyAtBulkTight.Solver.FiniteNetwork

namespace BuyAtBulkTight.Solver.Sequential.OneRequestExecution

open scoped BigOperators

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance rawDecEq : DecidableEq V := Classical.decEq _
local instance rawDecRel : DecidableRel G.Adj := Classical.decRel _

/-- Resource segments are grouped only for this proof.  Transit arc identities
remain separate. -/
def groupedFlow (f : SplitArc G → ℝ) : V ⊕ G.Dart → ℝ
  | .inl v => f (.inl (v, false)) + f (.inl (v, true))
  | .inr d => f (.inr d)

theorem sum_groupedFlow (f : SplitArc G → ℝ) :
    (∑ k, groupedFlow G f k) = ∑ a, f a := by
  simp only [groupedFlow, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- A dominated semantic path decomposition of the perturbed optimum has
exactly the original transit flow and resource throughput.  This theorem
does not execute the decomposition in the compact response. -/
theorem perturbed_projection_exact {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v))
    (buying rental : V → ℤ) (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v)
    (g : SplitArc G → ℤ)
    (optimal : (perturbedSplitNetwork G M x buying rental s t).Optimal
      (fun a => (g a : ℝ)))
    (f : UnitFlow (G.Path s t))
    (arcs : ∀ u v, f.transport G u v ≤ (projectedTransport G M g u v : ℝ))
    (nodes : ∀ v, f.nodeLoad G v ≤ (projectedNode G M g v : ℝ)) :
    (∀ v, (M : ℝ) * f.nodeLoad G v =
      (g (.inl (v, false)) : ℝ) + (g (.inl (v, true)) : ℝ)) ∧
    ∀ d : G.Dart, (M : ℝ) * f.transport G d.fst d.snd = (g (.inr d) : ℝ) := by
  let N := splitNetwork G M x buying rental s t
  let raw : SplitArc G → ℝ := fun a => (g a : ℝ)
  let lifted := liftedFlow G M x f
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have feasible : N.Feasible raw := optimal.1
  have pointwise : ∀ k, groupedFlow G lifted k ≤ groupedFlow G raw k := by
    intro k
    cases k with
    | inl v =>
      change liftedFlow G M x f (.inl (v, false)) +
        liftedFlow G M x f (.inl (v, true)) ≤ _
      rw [liftedFlow_node]
      have bound := nodes v
      simp only [projectedNode, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
        Rat.cast_natCast] at bound
      simpa only [groupedFlow, raw, mul_comm] using (le_div_iff₀ hm).mp bound
    | inr d =>
      change (M : ℝ) * f.transport G d.fst d.snd ≤ (g (.inr d) : ℝ)
      have bound := arcs d.fst d.snd
      simp only [projectedTransport, extendDart_apply, Rat.cast_div,
        Rat.cast_intCast, Rat.cast_natCast] at bound
      simpa only [mul_comm] using (le_div_iff₀ hm).mp bound
  have total_le : (∑ a, lifted a) ≤ ∑ a, raw a := by
    rw [← sum_groupedFlow, ← sum_groupedFlow]
    exact Finset.sum_le_sum (fun k _ => pointwise k)
  have cost_le : N.objective lifted ≤ N.objective raw := by
    have bound := projected_cost_le G hM x grid buying rental hb ha g feasible f nodes
    rw [splitNetwork_objective, liftedFlow_objective, splitNetwork_objective]
    simpa only [mul_comm] using (le_div_iff₀ hm).mp bound
  have perturbed_le := optimal.2 lifted
    (liftedFlow_feasible G hM x hx grid buying rental f)
  change (N.perturbed (2 * M)).objective raw ≤
    (N.perturbed (2 * M)).objective lifted at perturbed_le
  rw [N.perturbed_objective, N.perturbed_objective] at perturbed_le
  have scaled_le := mul_le_mul_of_nonneg_left cost_le
    (Nat.cast_nonneg (N.perturbationScale (2 * M)) :
      (0 : ℝ) ≤ N.perturbationScale (2 * M))
  have total_eq : (∑ a, lifted a) = ∑ a, raw a := by linarith
  have differences : (∑ k, (groupedFlow G raw k - groupedFlow G lifted k)) = 0 := by
    rw [Finset.sum_sub_distrib, sum_groupedFlow, sum_groupedFlow, total_eq, sub_self]
  have exact_group : ∀ k, groupedFlow G lifted k = groupedFlow G raw k := by
    intro k
    have zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => sub_nonneg.mpr (pointwise j))).mp differences
      k (Finset.mem_univ k)
    exact (sub_eq_zero.mp zero).symm
  constructor
  · intro v
    have equality := exact_group (.inl v)
    change liftedFlow G M x f (.inl (v, false)) +
      liftedFlow G M x f (.inl (v, true)) = _ at equality
    rwa [liftedFlow_node] at equality
  · intro d
    exact exact_group (.inr d)

/-- Every actual first-result arc carries at most the required amount `M`.
The two resource segments are bounded through their common throughput. -/
theorem raw_arc_le_required {M : ℕ} (_hM : 0 < M)
    (x : V → ℝ) (buying rental : V → ℤ) (g : SplitArc G → ℤ)
    (feasible : (splitNetwork G M x buying rental s t).Feasible (fun a => (g a : ℝ)))
    (f : UnitFlow (G.Path s t))
    (nodes : ∀ v, (M : ℝ) * f.nodeLoad G v =
      (g (.inl (v, false)) : ℝ) + (g (.inl (v, true)) : ℝ))
    (arcs : ∀ d : G.Dart, (M : ℝ) * f.transport G d.fst d.snd = (g (.inr d) : ℝ))
    (a : SplitArc G) : 0 ≤ g a ∧ g a ≤ (M : ℤ) := by
  have hm : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have nonneg : ∀ e, (0 : ℝ) ≤ g e := by
    intro e
    simpa only [splitNetwork, Int.cast_zero] using (feasible.2 e).1
  constructor
  · exact_mod_cast nonneg a
  · have bound : (g a : ℝ) ≤ M := by
      cases a with
      | inl vb =>
        obtain ⟨v, b⟩ := vb
        have load := mul_le_mul_of_nonneg_left (f.nodeLoad_le_one G v) hm
        rw [nodes v, mul_one] at load
        cases b <;> linarith [nonneg (.inl (v, false)), nonneg (.inl (v, true))]
      | inr d =>
        rw [← arcs d]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (f.transport_le_one G d.fst d.snd) hm
    exact_mod_cast bound

end BuyAtBulkTight.Solver.Sequential.OneRequestExecution

#print axioms BuyAtBulkTight.Solver.Sequential.OneRequestExecution.perturbed_projection_exact
