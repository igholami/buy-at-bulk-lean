import BuyAtBulkTight.Solver.PerturbedFlow
import BuyAtBulkTight.Solver.ResidualPotentialMagnitude
import BuyAtBulkTight.Solver.SequentialSplitOptimum

set_option autoImplicit false

/-!
# The paper's perturbed first flow and its extracted paths

The first network below is the actual split network with the exact costs
`(2*M*m'+1)*c+1`. Its integral optimum is optimal for the restored costs and
has acyclic positive support. The existing finite path-extraction algorithm
is applied to that same witness, preserving denominator `M`. Its transport
does not exceed the original transport, and the two-segment relift has no
positive endpoint pair absent from the original flow. Thus the relift used
for residual potentials is both optimal and acyclic.

Only mathematical construction, extraction correctness, and input-magnitude
bounds are claimed here; no running-time theorem is asserted.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.Sequential

open scoped BigOperators

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance perturbedSplitDecEq : DecidableEq V := Classical.decEq _
local instance perturbedSplitDecRel : DecidableRel G.Adj := Classical.decRel _

def perturbedSplitNetwork (M : ℕ) (x : V → ℝ) (buying rental : V → ℤ) (s t : V) :=
  (splitNetwork G M x buying rental s t).perturbed (2 * M)

@[simp] theorem perturbedSplitNetwork_cost (M : ℕ) (x : V → ℝ)
    (buying rental : V → ℤ) (e : SplitArc G) :
    (perturbedSplitNetwork G M x buying rental s t).cost e =
      ((2 * M * Fintype.card (SplitArc G) + 1 : ℕ) : ℤ) *
        splitCost G buying rental e + 1 := rfl

/-- Local bounds keep this module below GraphOracle in the dependency graph. -/
theorem splitCapacity_bounds_for_perturbation {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (grid : ∀ v, OnGrid M (x v)) (cap : ∀ v, x v ≤ 2)
    (e : SplitArc G) : 0 ≤ splitCapacity G M x e ∧ splitCapacity G M x e ≤ 2 * M := by
  rcases e with ⟨v, b⟩ | d
  · cases b
    · have cast := openingUnits_cast hM x grid v
      have real_bound : (openingUnits M x v : ℝ) ≤ 2 * (M : ℝ) := by
        rw [cast]
        nlinarith [cap v, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      change 0 ≤ (openingUnits M x v : ℤ) ∧ (openingUnits M x v : ℤ) ≤ 2 * M
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast real_bound⟩
    · change 0 ≤ 2 * (M : ℤ) ∧ 2 * (M : ℤ) ≤ 2 * (M : ℤ)
      exact ⟨by positivity, le_rfl⟩
  · change 0 ≤ 2 * (M : ℤ) ∧ 2 * (M : ℤ) ≤ 2 * (M : ℤ)
    exact ⟨by positivity, le_rfl⟩

omit [Fintype V] in
theorem splitCost_nonnegative_for_perturbation (buying rental : V → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) (e : SplitArc G) :
    0 ≤ splitCost G buying rental e := by
  rcases e with ⟨v, b⟩ | d
  · cases b <;> simp only [splitCost, Bool.false_eq_true, ite_false, ite_true, add_zero]
    · exact ha v
    · exact add_nonneg (ha v) (hb v)
  · exact le_rfl

theorem splitNetwork_perturbed_integral_optimum {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v))
    (cap : ∀ v, x v ≤ 2) (buying rental : V → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) (path : G.Path s t) :
    ∃ g : SplitArc G → ℤ,
      (perturbedSplitNetwork G M x buying rental s t).Optimal (fun e => (g e : ℝ)) ∧
      (splitNetwork G M x buying rental s t).Optimal (fun e => (g e : ℝ)) ∧
      (splitNetwork G M x buying rental s t).SupportAcyclic (fun e => (g e : ℝ)) := by
  apply (splitNetwork G M x buying rental s t).exists_integral_perturbed_optimum (2 * M)
  · intro e
    rfl
  · intro e
    simpa only [splitNetwork, Nat.cast_mul, Nat.cast_ofNat] using
      (splitCapacity_bounds_for_perturbation G hM x grid cap e).2
  · exact splitCost_nonnegative_for_perturbation G buying rental hb ha
  · exact ⟨liftedFlow G M x (UnitFlow.dirac path),
      liftedFlow_feasible G hM x hx grid buying rental _⟩

/-- The existing extraction is applied to this particular integral flow;
the transport domination conclusion is retained as well as node domination. -/
theorem perturbed_projected_grid_paths {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (buying rental : V → ℤ) (g : SplitArc G → ℤ)
    (feasible : (splitNetwork G M x buying rental s t).Feasible (fun e => (g e : ℝ))) :
    ∃ f : UnitFlow (G.Path s t), (∀ p, OnGrid M (f.mass p)) ∧
      (Finset.univ.filter fun p => f.mass p ≠ 0).card ≤ Fintype.card G.Dart + 1 ∧
      (∀ u v, f.transport G u v ≤ (projectedTransport G M g u v : ℝ)) ∧
      (∀ v, f.nodeLoad G v ≤ (projectedNode G M g v : ℝ)) := by
  have denominator : ∀ u v,
      BuyAtBulk.Computation.FlowDecomposition.HasDenominator M (projectedTransport G M g u v) := by
    intro u v
    simp only [projectedTransport, extendDart]
    split_ifs
    · have hd := Rat.den_dvd (g (.inr ⟨(u, v), by assumption⟩)) (M : ℤ)
      simpa only [Rat.divInt_eq_div, Int.cast_natCast, Int.natCast_dvd_natCast] using hd
    · simp [BuyAtBulk.Computation.FlowDecomposition.HasDenominator]
  exact grid_unitPathFlow_of_transport G M hM (projectedTransport G M g) (projectedNode G M g)
    (projectedTransport_nonneg G x buying rental g feasible)
    (fun u v huv => extendDart_nonedge G _ u v huv) denominator
    (projected_incoming G hM x buying rental g feasible)
    (projected_outgoing G hM x buying rental g feasible)

/-- Rebalancing the parallel resource segments cannot create a new positive
endpoint pair, and extracted transit flow stays within the original support. -/
theorem liftedFlow_positiveArc_of_projection {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v))
    (buying rental : V → ℤ) (g : SplitArc G → ℤ) (f : UnitFlow (G.Path s t))
    (arcs : ∀ u v, f.transport G u v ≤ (projectedTransport G M g u v : ℝ))
    (nodes : ∀ v, f.nodeLoad G v ≤ (projectedNode G M g v : ℝ))
    (u v : SplitVertex V)
    (edge : (splitNetwork G M x buying rental s t).PositiveArc (liftedFlow G M x f) u v) :
    (splitNetwork G M x buying rental s t).PositiveArc (fun e => (g e : ℝ)) u v := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨e, tail, head, positive⟩ := edge
  rw [← tail, ← head]
  rcases e with ⟨w, b⟩ | d
  · have left_nonneg := (liftedFlow_bounds G hM x hx grid f (.inl (w, false))).1
    have right_nonneg := (liftedFlow_bounds G hM x hx grid f (.inl (w, true))).1
    have node_eq := liftedFlow_node G M x f w
    have load_positive : 0 < f.nodeLoad G w := by
      cases b <;> nlinarith
    have projected_positive := lt_of_lt_of_le load_positive (nodes w)
    simp only [projectedNode, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
      Rat.cast_natCast] at projected_positive
    have sum_positive := (lt_div_iff₀ hm).mp projected_positive
    simp only [zero_mul] at sum_positive
    by_cases left_positive : 0 < (g (.inl (w, false)) : ℝ)
    · exact ⟨.inl (w, false), rfl, rfl, left_positive⟩
    · have right_positive : 0 < (g (.inl (w, true)) : ℝ) := by linarith
      exact ⟨.inl (w, true), rfl, rfl, right_positive⟩
  · have transport_positive : 0 < f.transport G d.fst d.snd := by
      change 0 < (M : ℝ) * f.transport G d.fst d.snd at positive
      nlinarith
    have bound := arcs d.fst d.snd
    simp only [projectedTransport, extendDart_apply, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_natCast] at bound
    have projected_positive := lt_of_lt_of_le transport_positive bound
    have flow_positive := (lt_div_iff₀ hm).mp projected_positive
    simp only [zero_mul] at flow_positive
    exact ⟨.inr d, rfl, rfl, flow_positive⟩

/-- The witnesses retain the perturbed optimum from which the paths were
actually extracted, and certify the relift used by the residual reduction. -/
structure PerturbedPathSolution (M : ℕ) (x : V → ℝ) (buying rental : V → ℤ) (s t : V) where
  integral : SplitArc G → ℤ
  perturbedOptimal : (perturbedSplitNetwork G M x buying rental s t).Optimal
    (fun e => (integral e : ℝ))
  originalOptimal : (splitNetwork G M x buying rental s t).Optimal (fun e => (integral e : ℝ))
  originalAcyclic : (splitNetwork G M x buying rental s t).SupportAcyclic (fun e => (integral e : ℝ))
  paths : UnitFlow (G.Path s t)
  onGrid : ∀ p, OnGrid M (paths.mass p)
  sparse : (Finset.univ.filter fun p => paths.mass p ≠ 0).card ≤ Fintype.card G.Dart + 1
  transport_le : ∀ u v, paths.transport G u v ≤ (projectedTransport G M integral u v : ℝ)
  node_le : ∀ v, paths.nodeLoad G v ≤ (projectedNode G M integral v : ℝ)
  liftOptimal : (splitNetwork G M x buying rental s t).Optimal (liftedFlow G M x paths)
  liftAcyclic : (splitNetwork G M x buying rental s t).SupportAcyclic (liftedFlow G M x paths)

theorem exists_perturbed_path_solution {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v))
    (cap : ∀ v, x v ≤ 2) (buying rental : V → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) (path : G.Path s t) :
    Nonempty (PerturbedPathSolution G M x buying rental s t) := by
  obtain ⟨g, perturbed, optimal, acyclic⟩ :=
    splitNetwork_perturbed_integral_optimum G hM x hx grid cap buying rental hb ha path
  obtain ⟨f, ongrid, sparse, arcs, nodes⟩ :=
    perturbed_projected_grid_paths G hM x buying rental g optimal.1
  have liftOptimal : (splitNetwork G M x buying rental s t).Optimal (liftedFlow G M x f) := by
    refine ⟨liftedFlow_feasible G hM x hx grid buying rental f, ?_⟩
    intro other feasible
    have projected := projected_cost_le G hM x grid buying rental hb ha g optimal.1 f nodes
    have hm : (0 : ℝ) < M := by exact_mod_cast hM
    have scaled := (le_div_iff₀ hm).mp projected
    rw [splitNetwork_objective, liftedFlow_objective]
    have best := optimal.2 other feasible
    rw [splitNetwork_objective] at best
    exact (by nlinarith [scaled] : (M : ℝ) * graphExcessCost G buying rental x f ≤
      splitObjective G buying rental (fun e => (g e : ℝ))).trans best
  have liftAcyclic := acyclic.mono
    (liftedFlow_positiveArc_of_projection G hM x hx grid buying rental g f arcs nodes)
  exact ⟨⟨g, perturbed, optimal, acyclic, f, ongrid, sparse, arcs, nodes, liftOptimal, liftAcyclic⟩⟩

theorem perturbedSplitNetwork_input_magnitudes {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (grid : ∀ v, OnGrid M (x v)) (cap : ∀ v, x v ≤ 2)
    (buying rental : V → ℤ) (B : ℕ)
    (hb : ∀ v, (buying v).natAbs ≤ B) (ha : ∀ v, (rental v).natAbs ≤ B) :
    (∀ e, (perturbedSplitNetwork G M x buying rental s t).lower e = 0 ∧
      0 ≤ (perturbedSplitNetwork G M x buying rental s t).upper e ∧
      ((perturbedSplitNetwork G M x buying rental s t).upper e).natAbs ≤ 2 * M ∧
      ((perturbedSplitNetwork G M x buying rental s t).cost e).natAbs ≤
        (2 * M * Fintype.card (SplitArc G) + 1) * (2 * B) + 1) ∧
    ∀ v, ((perturbedSplitNetwork G M x buying rental s t).demand v).natAbs ≤ M := by
  constructor
  · intro e
    have capacity := splitCapacity_bounds_for_perturbation G hM x grid cap e
    refine ⟨rfl, capacity.1, ?_, ?_⟩
    · change (splitCapacity G M x e).natAbs ≤ 2 * M
      have bound : ((splitCapacity G M x e).natAbs : ℤ) ≤ (2 * M : ℕ) := by
        rw [Int.natAbs_of_nonneg capacity.1]
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using capacity.2
      exact_mod_cast bound
    · exact (splitNetwork G M x buying rental s t).perturbed_cost_natAbs_le (2 * M) (2 * B)
        (splitCost_natAbs_le G buying rental B hb ha) e
  · intro v
    change (splitDemand M s t v).natAbs ≤ M
    by_cases hs : v = (s, false) <;> by_cases ht : v = (t, true) <;>
      simp [splitDemand, hs, ht]

theorem perturbedSplitNetwork_cost_bits (M : ℕ) (x : V → ℝ)
    (buying rental : V → ℤ) (B : ℕ)
    (hb : ∀ v, (buying v).natAbs ≤ B) (ha : ∀ v, (rental v).natAbs ≤ B) (e : SplitArc G) :
    MinCostFlow.intBits ((perturbedSplitNetwork G M x buying rental s t).cost e) ≤
      Nat.log 2 ((2 * M * Fintype.card (SplitArc G) + 1) * (2 * B) + 1) + 2 :=
  (splitNetwork G M x buying rental s t).perturbed_cost_bits_le (2 * M) (2 * B)
    (splitCost_natAbs_le G buying rental B hb ha) e

end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.exists_perturbed_path_solution
#print axioms BuyAtBulkTight.Solver.Sequential.perturbedSplitNetwork_input_magnitudes
