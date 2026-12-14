import BuyAtBulkTight.Solver.ResidualPotentialRecoveryLabels
import BuyAtBulkTight.Solver.SequentialSplitNetwork
import BuyAtBulkTight.External.MinCostFlow.Scaling.SolverAdapter
import BuyAtBulkTight.External.MinCostFlow.Scaling.ShortestRoutingDemands
import BuyAtBulkTight.External.MinCostFlow.Scaling.ShortestRoutingPotential

set_option autoImplicit false

/-!
# Recovering residual potentials from one auxiliary integral optimum

The auxiliary network adds a source, sends one unit to every old vertex, and
gives each active arc capacity `n + 1`. A finite integer traversal of an
optimal flow's positive support computes all labels. Its output satisfies the
original forward and reverse residual inequalities.

The shortest-routing graph, starting flow, and elementary size/balance proofs
are imported from Mahdi JafariRaviz's MinCostFlowAlmostLinear, commit
ed429e34c6c83449d922cad76e1cb47f26d7c4bf, Apache-2.0, original modules
`MinCostFlow/Scaling/ShortestRoutingModel.lean`, `ShortestRoutingDemands.lean`,
and `ShortestRoutingPotential.lean`. The preserved license is
`BuyAtBulkTight/External/MinCostFlow/LICENSE`.

The general-network bridge and witness packaging are new project code. The
closed theorem obtains its auxiliary optimum from the existing proved
integral-optimum theorem; no solver oracle is a premise. This is a mathematical
reduction and traversal-correctness theorem, not a machine running-time claim.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ResidualRecovery

open MinCostFlow.Scaling MinCostFlow.Scaling.Circulation

/-- Project-local telescoping helper, independent of the upstream epsilon
optimality development.  Upstream routing and traversal definitions are
imported without copies. -/
theorem potential_le_cost {I : Circulation} {a b : Fin I.n}
    (p : I.DirectedWalk a b) (y : Fin I.n → ℤ)
    (hy : ∀ e, 0 < I.capacity e → y (I.tail e) - y (I.head e) ≤ I.cost e) :
    y a - y b ≤ p.cost := by
  induction p with
  | nil => simp [DirectedWalk.cost]
  | cons e he p ih =>
    have hedge := hy e he
    change y (I.tail e) - y _ ≤ I.cost e + p.cost
    omega

end BuyAtBulkTight.Solver.ResidualRecovery

namespace MinCostFlow.Scaling.Circulation

/-- Unit demands imply genuine reachability in the positive-flow support. -/
theorem rooted_routing_positive_reachable (I : Circulation) (root : Fin I.n)
    (f : Fin I.m → ℝ) (hnon : ∀ e, 0 ≤ f e)
    (hb : ∀ v, I.balance f v = (I.n : ℝ) * (if v = root then 1 else 0) - 1) :
    ∀ v, Nonempty ((I.positiveSupport f).DirectedWalk root v) := by
  classical
  let S : Finset (Fin I.n) := Finset.univ.filter
    (fun v => Nonempty ((I.positiveSupport f).DirectedWalk root v))
  have hmem (v : Fin I.n) : v ∈ S ↔
      Nonempty ((I.positiveSupport f).DirectedWalk root v) := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hroot : root ∈ S :=
    (hmem root).mpr ⟨DirectedWalk.nil (I := I.positiveSupport f) root⟩
  have hclosed : ∀ e, I.tail e ∈ S → 0 < f e → I.head e ∈ S := by
    intro e he hp
    obtain ⟨p⟩ := (hmem _).mp he
    have hactive : 0 < (I.positiveSupport f).capacity e := by
      change 0 < if 0 < f e then 1 else 0
      rw [ite_eq_left hp]
      decide
    exact (hmem _).mpr ⟨p.append
      (DirectedWalk.cons (I := I.positiveSupport f) e hactive
        (DirectedWalk.nil (I := I.positiveSupport f) (I.head e)))⟩
  intro v
  exact (hmem v).mp (I.all_mem_of_rooted_routing root f hnon hb S hroot hclosed v)

/-- Correctness refers to the labels computed by the concrete finite
traversal, with no independently chosen output potential. -/
structure LabelsRecovered (I : Circulation) (root : Fin I.n) (flow : Fin I.m → ℤ) : Prop where
  reachable : ∀ v, Nonempty ((I.positiveSupport (fun e => (flow e : ℝ))).DirectedWalk root v)
  visited : ∀ v, (I.propagateLabels flow root).1.seen v = true
  tight : ∀ e, 0 < flow e →
    (I.propagateLabels flow root).1.labels (I.head e) =
      (I.propagateLabels flow root).1.labels (I.tail e) - I.cost e
  edge_le : ∀ e, 0 < I.capacity e →
    (I.propagateLabels flow root).1.labels (I.tail e) -
      (I.propagateLabels flow root).1.labels (I.head e) ≤ I.cost e
  root_zero : (I.propagateLabels flow root).1.labels root = 0
  shortest : ∀ v, ∃ p : I.DirectedWalk root v,
    p.vertices.Nodup ∧ p.cost = -(I.propagateLabels flow root).1.labels v ∧
      ∀ q : I.DirectedWalk root v, p.cost ≤ q.cost

theorem labelsRecovered_of_optimal (I : Circulation) (root : Fin I.n)
    (hclosed : ∀ v : Fin I.n, ∀ p : I.DirectedWalk v v, 0 ≤ p.cost)
    (hreach : ∀ v, Nonempty (I.DirectedWalk root v))
    (hcap : ∀ e, I.capacity e = 0 ∨ I.n ≤ I.capacity e)
    (flow : Fin I.m → ℤ)
    (hflow : ∀ e, 0 ≤ (flow e : ℝ) ∧ (flow e : ℝ) ≤ I.capacity e)
    (hbalance : ∀ v, I.balance (fun e => (flow e : ℝ)) v =
      (I.n : ℝ) * (if v = root then 1 else 0) - 1)
    (hopt : ∀ f : Fin I.m → ℝ,
      (∀ v, I.balance f v = (I.n : ℝ) * (if v = root then 1 else 0) - 1) →
      (∀ e, 0 ≤ f e ∧ f e ≤ I.capacity e) →
      I.objective (fun e => (flow e : ℝ)) ≤ I.objective f) :
    I.LabelsRecovered root flow := by
  classical
  obtain ⟨d, hd, htri, hpaths⟩ := I.exists_rooted_distances root hclosed hreach
  choose paths hnodup hcost using hpaths
  have hbounds := I.rootedPathsFlow_bounds root paths hnodup hcap
  have hbal := I.rootedPathsFlow_balance root paths
  have htight := I.rooted_routing_tight root d hd htri paths hcost
    (fun e => (flow e : ℝ)) hbalance hflow
    (hopt (I.rootedPathsFlow root paths) hbal hbounds)
  have hseen := I.propagateLabels_all_seen flow root (fun e => (hflow e).1) hbalance
  have hlabels : ∀ v, (I.propagateLabels flow root).1.labels v = -d v := by
    intro v
    apply I.propagateLabels_accuracy flow root (fun v => -d v) (by rw [hd, neg_zero])
      (fun e he => htight e (Int.cast_pos.mpr he)) v (hseen v)
  refine ⟨I.rooted_routing_positive_reachable root _ (fun e => (hflow e).1) hbalance,
    hseen, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [hlabels, hlabels]
    exact htight e (Int.cast_pos.mpr he)
  · intro e he
    rw [hlabels, hlabels]
    have hh := htri e he
    omega
  · rw [hlabels, hd, neg_zero]
  · intro v
    refine ⟨paths v, hnodup v, ?_, ?_⟩
    · rw [hlabels, neg_neg]
      exact hcost v
    · intro q
      have lower := BuyAtBulkTight.Solver.ResidualRecovery.potential_le_cost q (fun w => -d w) (by
        intro e he
        have hh := htri e he
        omega)
      rw [hd, neg_zero, zero_sub, neg_neg] at lower
      rw [hcost v]
      exact lower

/-- The super-source graph as an actual finite network with nonzero demands. -/
def shortestRoutingNetwork (I : Circulation) :
    BuyAtBulkTight.Solver.FiniteNetwork (Fin (I.n + 1)) (Fin (I.m + I.n)) where
  tail := I.shortestRoutingGraph.tail
  head := I.shortestRoutingGraph.head
  lower := fun _ => 0
  upper := fun e => I.shortestRoutingGraph.capacity e
  cost := I.shortestRoutingGraph.cost
  demand := fun w => ((I.n + 1 : ℕ) : ℤ) * (if w = Fin.last I.n then 1 else 0) - 1

theorem shortestRoutingNetwork_balance (I : Circulation) (f : Fin (I.m + I.n) → ℝ)
    (w : Fin (I.n + 1)) :
    I.shortestRoutingNetwork.balance f w = I.shortestRoutingGraph.balance f w := by
  classical
  unfold BuyAtBulkTight.Solver.FiniteNetwork.balance balance
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : w = I.shortestRoutingGraph.tail e <;>
    by_cases hh : w = I.shortestRoutingGraph.head e <;>
    simp [shortestRoutingNetwork, incidence, ht, hh]

@[simp] theorem shortestRoutingNetwork_source_demand (I : Circulation) :
    I.shortestRoutingNetwork.demand (Fin.last I.n) = (I.n : ℤ) := by
  simp [shortestRoutingNetwork]

@[simp] theorem shortestRoutingNetwork_vertex_demand (I : Circulation) (v : Fin I.n) :
    I.shortestRoutingNetwork.demand v.castSucc = -1 := by
  simp [shortestRoutingNetwork]

theorem shortestRoutingNetwork_feasible_iff (I : Circulation) (f : Fin (I.m + I.n) → ℝ) :
    I.shortestRoutingNetwork.Feasible f ↔
      (∀ w, I.shortestRoutingGraph.balance f w =
        (I.shortestRoutingGraph.n : ℝ) * (if w = Fin.last I.n then 1 else 0) - 1) ∧
      ∀ e, 0 ≤ f e ∧ f e ≤ I.shortestRoutingGraph.capacity e := by
  unfold BuyAtBulkTight.Solver.FiniteNetwork.Feasible
  simp_rw [shortestRoutingNetwork_balance]
  simp only [shortestRoutingNetwork, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ite, Int.cast_zero, Int.cast_one]

theorem shortestRoutingNetwork_start_feasible (I : Circulation) :
    I.shortestRoutingNetwork.Feasible (fun e => (I.shortestRoutingStart e : ℝ)) :=
  (I.shortestRoutingNetwork_feasible_iff _).mpr
    ⟨I.shortestRoutingStart_balance, I.shortestRoutingStart_bounds⟩

theorem shortestRoutingNetwork_exists_integral_optimum (I : Circulation) :
    ∃ flow : Fin (I.m + I.n) → ℤ,
      I.shortestRoutingNetwork.Optimal (fun e => (flow e : ℝ)) :=
  I.shortestRoutingNetwork.exists_integral_optimum
    ⟨_, I.shortestRoutingNetwork_start_feasible⟩

/-- Any integral optimum of this specific auxiliary network suffices. -/
theorem shortestRoutingNetwork_labels (I : Circulation)
    (hclosed : ∀ v : Fin I.n, ∀ p : I.DirectedWalk v v, 0 ≤ p.cost)
    (flow : Fin (I.m + I.n) → ℤ)
    (optimal : I.shortestRoutingNetwork.Optimal (fun e => (flow e : ℝ))) :
    I.shortestRoutingGraph.LabelsRecovered (Fin.last I.n) flow := by
  have hf := (I.shortestRoutingNetwork_feasible_iff _).mp optimal.1
  apply I.shortestRoutingGraph.labelsRecovered_of_optimal (Fin.last I.n)
    (I.shortestRoutingGraph_closed_nonneg hclosed) I.shortestRoutingGraph_reachable
    I.shortestRoutingGraph_active_capacity flow hf.2 hf.1
  intro f hb hbounds
  exact optimal.2 f ((I.shortestRoutingNetwork_feasible_iff f).mpr ⟨hb, hbounds⟩)

theorem shortestRouting_old_potential (I : Circulation) (flow : Fin (I.m + I.n) → ℤ)
    (labels : I.shortestRoutingGraph.LabelsRecovered (Fin.last I.n) flow)
    (e : Fin I.m) (active : 0 < I.capacity e) :
    (I.shortestRoutingGraph.propagateLabels flow (Fin.last I.n)).1.labels (I.tail e).castSucc -
      (I.shortestRoutingGraph.propagateLabels flow (Fin.last I.n)).1.labels (I.head e).castSucc ≤
        I.cost e := by
  have ha : 0 < I.shortestRoutingGraph.capacity (Fin.castAdd I.n e) := by
    simp only [Fin.addCases_left, ite_eq_left active]
    exact Nat.zero_lt_succ _
  simpa only [shortestRoutingGraph, Fin.addCases_left] using
    labels.edge_le (Fin.castAdd I.n e) ha

end MinCostFlow.Scaling.Circulation

namespace BuyAtBulkTight.Solver.FiniteNetwork

open MinCostFlow MinCostFlow.Scaling

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A)

abbrev recoveryResidual (f : A → ℝ) : Circulation :=
  MCF.activeResidual N.toInstance N.toInstance_valid (N.encodeFlow f)

abbrev recoveryGraph (f : A → ℝ) : Circulation :=
  (N.recoveryResidual f).shortestRoutingGraph

abbrev recoveryNetwork (f : A → ℝ) := (N.recoveryResidual f).shortestRoutingNetwork

/-- The potential is the actual traversal output at the original vertex. -/
def recoveredPotential (f : A → ℝ) (routing : Fin (N.recoveryGraph f).m → ℤ) (v : V) : ℤ :=
  ((N.recoveryGraph f).propagateLabels routing (Fin.last N.toInstance.n)).1.labels
    (N.vertexEquiv v).castSucc

/-- A single auxiliary integral optimum together with the correctness of the
labels recovered from its own positive-flow support. -/
structure PotentialRecovery (f : A → ℝ) where
  routing : Fin (N.recoveryGraph f).m → ℤ
  optimal : (N.recoveryNetwork f).Optimal (fun e => (routing e : ℝ))
  labels : (N.recoveryGraph f).LabelsRecovered (Fin.last N.toInstance.n) routing
  forward : ∀ a, f a < (N.upper a : ℝ) →
    N.recoveredPotential f routing (N.tail a) -
      N.recoveredPotential f routing (N.head a) ≤ N.cost a
  reverse : ∀ a, (N.lower a : ℝ) < f a →
    N.cost a ≤ N.recoveredPotential f routing (N.tail a) -
      N.recoveredPotential f routing (N.head a)

@[simp] theorem shiftedGraph_tail_arcEquiv (a : A) :
    (FlowReduction.shiftedGraph N.toInstance N.toInstance_valid).tail (N.arcEquiv a) =
      N.vertexEquiv (N.tail a) := by
  apply Fin.ext
  change (N.toInstance.edge (N.arcEquiv a)).tail = (N.vertexEquiv (N.tail a)).val
  rw [N.edge_arcEquiv]
  rfl

@[simp] theorem shiftedGraph_head_arcEquiv (a : A) :
    (FlowReduction.shiftedGraph N.toInstance N.toInstance_valid).head (N.arcEquiv a) =
      N.vertexEquiv (N.head a) := by
  apply Fin.ext
  change (N.toInstance.edge (N.arcEquiv a)).head = (N.vertexEquiv (N.head a)).val
  rw [N.edge_arcEquiv]
  rfl

@[simp] theorem recoveryResidual_tail_forward (f : A → ℝ) (a : A) :
    (N.recoveryResidual f).tail (Fin.castAdd N.toInstance.m (N.arcEquiv a)) =
      N.vertexEquiv (N.tail a) := by
  simpa only [recoveryResidual, MCF.activeResidual, Fin.addCases_left] using
    N.shiftedGraph_tail_arcEquiv a

@[simp] theorem recoveryResidual_head_forward (f : A → ℝ) (a : A) :
    (N.recoveryResidual f).head (Fin.castAdd N.toInstance.m (N.arcEquiv a)) =
      N.vertexEquiv (N.head a) := by
  simpa only [recoveryResidual, MCF.activeResidual, Fin.addCases_left] using
    N.shiftedGraph_head_arcEquiv a

@[simp] theorem recoveryResidual_tail_reverse (f : A → ℝ) (a : A) :
    (N.recoveryResidual f).tail (Fin.natAdd N.toInstance.m (N.arcEquiv a)) =
      N.vertexEquiv (N.head a) := by
  simpa only [recoveryResidual, MCF.activeResidual, Fin.addCases_right] using
    N.shiftedGraph_head_arcEquiv a

@[simp] theorem recoveryResidual_head_reverse (f : A → ℝ) (a : A) :
    (N.recoveryResidual f).head (Fin.natAdd N.toInstance.m (N.arcEquiv a)) =
      N.vertexEquiv (N.tail a) := by
  simpa only [recoveryResidual, MCF.activeResidual, Fin.addCases_right] using
    N.shiftedGraph_tail_arcEquiv a

@[simp] theorem recoveryResidual_cost_forward (f : A → ℝ) (a : A) :
    (N.recoveryResidual f).cost (Fin.castAdd N.toInstance.m (N.arcEquiv a)) = N.cost a := by
  simp only [Fin.addCases_left, edge_arcEquiv, edgeData]

@[simp] theorem recoveryResidual_cost_reverse (f : A → ℝ) (a : A) :
    (N.recoveryResidual f).cost (Fin.natAdd N.toInstance.m (N.arcEquiv a)) = -N.cost a := by
  simp only [Fin.addCases_right, edge_arcEquiv, edgeData]

/-- One concrete auxiliary min-cost-flow optimum recovers the residual
potential of any given real optimum. No additional oracle is assumed. -/
theorem exists_potential_recovery (f : A → ℝ) (hf : N.Optimal f) :
    Nonempty (N.PotentialRecovery f) := by
  classical
  let R := N.recoveryResidual f
  have zero := MCF.activeResidual_zero_optimal N.toInstance N.toInstance_valid
    (N.encodeFlow f) ((N.encoded_optimal_iff f).mpr hf)
  have closed : ∀ v : Fin R.n, ∀ p : R.DirectedWalk v v, 0 ≤ p.cost :=
    fun _ p => p.cost_nonneg_of_zero_optimal zero
  obtain ⟨routing, optimal⟩ := R.shortestRoutingNetwork_exists_integral_optimum
  have labels := R.shortestRoutingNetwork_labels closed routing optimal
  have residual := R.shortestRouting_old_potential routing labels
  refine ⟨⟨routing, optimal, labels, ?_, ?_⟩⟩
  · intro a active
    have encoded : N.encodeFlow f (N.arcEquiv a) <
        (N.toInstance.edge (N.arcEquiv a)).upper := by
      simpa only [encodeFlow_arcEquiv, edge_arcEquiv, edgeData] using active
    have hr := residual (Fin.castAdd N.toInstance.m (N.arcEquiv a)) (by
      simp only [R, Fin.addCases_left,
        ite_eq_left encoded, Nat.zero_lt_one])
    change ((N.recoveryGraph f).propagateLabels routing (Fin.last N.toInstance.n)).1.labels
      ((N.recoveryResidual f).tail (Fin.castAdd N.toInstance.m (N.arcEquiv a))).castSucc -
        ((N.recoveryGraph f).propagateLabels routing (Fin.last N.toInstance.n)).1.labels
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
      simp only [R, Fin.addCases_right,
        ite_eq_left encoded, Nat.zero_lt_one])
    change ((N.recoveryGraph f).propagateLabels routing (Fin.last N.toInstance.n)).1.labels
      ((N.recoveryResidual f).tail (Fin.natAdd N.toInstance.m (N.arcEquiv a))).castSucc -
        ((N.recoveryGraph f).propagateLabels routing (Fin.last N.toInstance.n)).1.labels
          ((N.recoveryResidual f).head (Fin.natAdd N.toInstance.m (N.arcEquiv a))).castSucc ≤
            (N.recoveryResidual f).cost (Fin.natAdd N.toInstance.m (N.arcEquiv a)) at hr
    rw [recoveryResidual_tail_reverse, recoveryResidual_head_reverse,
      recoveryResidual_cost_reverse] at hr
    have bound : N.recoveredPotential f routing (N.head a) -
        N.recoveredPotential f routing (N.tail a) ≤ -N.cost a := by
      exact hr
    omega

/-- Both integral optima are provided from an actual feasible starting flow;
the second one belongs to the explicit super-source network above. -/
theorem exists_integral_optimum_with_potential_recovery
    (seed : ∃ f : A → ℝ, N.Feasible f) :
    ∃ f : A → ℤ, N.Optimal (fun a => (f a : ℝ)) ∧
      Nonempty (N.PotentialRecovery (fun a => (f a : ℝ))) := by
  obtain ⟨f, optimal⟩ := N.exists_integral_optimum seed
  exact ⟨f, optimal, N.exists_potential_recovery _ optimal⟩

/-- Exact size and capacity bounds for the auxiliary network. -/
theorem recoveryGraph_bounds (f : A → ℝ) :
    (N.recoveryGraph f).n = Fintype.card V + 1 ∧
    (N.recoveryGraph f).m = 2 * Fintype.card A + Fintype.card V ∧
    ∀ e, (N.recoveryGraph f).capacity e ≤ Fintype.card V + 1 := by
  refine ⟨rfl, ?_, (N.recoveryResidual f).shortestRoutingGraph_capacities⟩
  change N.toInstance.m + N.toInstance.m + N.toInstance.n = _
  rw [N.toInstance_m, N.toInstance_n]
  omega

end BuyAtBulkTight.Solver.FiniteNetwork

namespace BuyAtBulkTight.Solver.Sequential

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance recoverySplitDecEq : DecidableEq V := Classical.decEq _
local instance recoverySplitDecRel : DecidableRel G.Adj := Classical.decRel _

/-- Specialization to the actual one-request split network. Feasibility is
constructed from the displayed path, so neither optimum is a premise. -/
theorem splitNetwork_exists_potential_recovery {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v))
    (buying rental : V → ℤ) (path : G.Path s t) :
    ∃ f : SplitArc G → ℤ,
      (splitNetwork G M x buying rental s t).Optimal (fun a => (f a : ℝ)) ∧
      Nonempty ((splitNetwork G M x buying rental s t).PotentialRecovery
        (fun a => (f a : ℝ))) := by
  obtain ⟨f, optimal⟩ := splitNetwork_integral_optimum G hM x hx grid buying rental path
  exact ⟨f, optimal, (splitNetwork G M x buying rental s t).exists_potential_recovery _ optimal⟩

end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.FiniteNetwork.exists_potential_recovery
#print axioms BuyAtBulkTight.Solver.Sequential.splitNetwork_exists_potential_recovery
