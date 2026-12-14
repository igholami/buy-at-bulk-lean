import BuyAtBulkTight.Solver.ResidualPotentialRecovery

set_option autoImplicit false

/-!
# Integer magnitudes in the auxiliary potential-recovery network

These bounds concern the explicit auxiliary network and the labels of its
actual finite traversal. A simple shortest path has at most the original
number of vertices in arcs, so costs bounded by `C` give labels bounded by
`n*C`. Unvisited labels remain zero, so the same bound holds at every vertex
after any traversal prefix.

The partial-run accuracy proof below applies the invariants proved in
`MinCostFlow/Scaling/LabelAccuracy.lean`, Mahdi JafariRaviz's
MinCostFlowAlmostLinear, commit ed429e34c6c83449d922cad76e1cb47f26d7c4bf,
Apache-2.0; its initial-state proof follows that module's
`propagateLabels_accuracy`. The preserved license is
`BuyAtBulkTight/External/MinCostFlow/LICENSE`.

These are arithmetic bounds and correctness statements. No machine running
time or word-RAM implementation is asserted.
-/

noncomputable section

namespace MinCostFlow.Scaling.Circulation

namespace LabelState

/-- A label write also marks its vertex visited, so one traversal step
preserves zero labels at unvisited vertices. -/
theorem step_unvisited_labels_zero {I : Circulation} (s : LabelState I)
    (hzero : ∀ v, s.seen v = false → s.labels v = 0) :
    ∀ v, s.step.1.seen v = false → s.step.1.labels v = 0 := by
  classical
  cases hp : s.pending with
  | nil => simpa only [step, hp] using hzero
  | cons e rest =>
    simp only [step, hp]
    split
    · exact hzero
    · dsimp only
      intro v hv
      by_cases he : v = I.head e
      · subst v
        simp only [Function.update_self, Bool.true_eq_false] at hv
      · simp only [Function.update_of_ne he] at hv ⊢
        exact hzero v hv

/-- Every finite traversal preserves zero labels at unvisited vertices. -/
theorem run_unvisited_labels_zero {I : Circulation} (fuel : ℕ) (s : LabelState I)
    (hzero : ∀ v, s.seen v = false → s.labels v = 0) :
    ∀ v, (run fuel s).1.seen v = false → (run fuel s).1.labels v = 0 := by
  induction fuel generalizing s with
  | zero => exact hzero
  | succ fuel ih =>
    rw [run]
    split
    · exact hzero
    · exact ih s.step.1 (s.step_unvisited_labels_zero hzero)

end LabelState

/-- Starting from the actual all-zero initialization, an unvisited vertex
still has label zero after any traversal prefix, for every supplied flow. -/
theorem partial_run_unvisited_label_eq_zero (I : Circulation)
    (flow : Fin I.m → ℤ) (root : Fin I.n) (fuel : ℕ) (v : Fin I.n)
    (unvisited : (LabelState.run fuel (I.initialLabelState flow root)).1.seen v = false) :
    (LabelState.run fuel (I.initialLabelState flow root)).1.labels v = 0 := by
  exact LabelState.run_unvisited_labels_zero fuel (I.initialLabelState flow root)
    (fun _ _ => rfl) v unvisited

theorem DirectedWalk.cost_natAbs_le {I : Circulation} {a b : Fin I.n}
    (p : I.DirectedWalk a b) (C : ℕ) (hc : I.CostsBounded C) :
    p.cost.natAbs ≤ p.length * C := by
  induction p with
  | nil => simp [DirectedWalk.cost, DirectedWalk.length]
  | cons e he p ih =>
    simp only [DirectedWalk.cost, DirectedWalk.length, Nat.add_mul, Nat.one_mul]
    have hsum := Int.natAbs_add_le (I.cost e) p.cost
    have hedge := hc e
    omega

/-- Every returned label is the negative cost of a simple shortest path. -/
theorem LabelsRecovered.label_natAbs_le {I : Circulation} {root : Fin I.n}
    {flow : Fin I.m → ℤ} (labels : I.LabelsRecovered root flow)
    (C : ℕ) (hc : I.CostsBounded C) (v : Fin I.n) :
    ((I.propagateLabels flow root).1.labels v).natAbs ≤ (I.n - 1) * C := by
  obtain ⟨p, simple, cost, _⟩ := labels.shortest v
  have bound := p.cost_natAbs_le C hc
  rw [cost, Int.natAbs_neg] at bound
  have length := p.length_lt_vertices_of_nodup simple
  exact bound.trans (Nat.mul_le_mul_right C (by omega))

/-- A visited label after any prefix is already equal to its final value. -/
theorem LabelsRecovered.partial_run_accuracy {I : Circulation} {root : Fin I.n}
    {flow : Fin I.m → ℤ} (labels : I.LabelsRecovered root flow) (fuel : ℕ) :
    ∀ v, (LabelState.run fuel (I.initialLabelState flow root)).1.seen v = true →
      (LabelState.run fuel (I.initialLabelState flow root)).1.labels v =
        (I.propagateLabels flow root).1.labels v := by
  apply LabelState.run_labels fuel (I.initialLabelState flow root) flow
    (fun v => (I.propagateLabels flow root).1.labels v) labels.tight
  · intro v hv
    change decide (v = root) = true at hv
    have he : v = root := of_decide_eq_true hv
    subst v
    exact labels.root_zero.symm
  · intro e he
    change e ∈ I.buildAdjacency flow root at he
    have hh := (I.buildAdjacency_mem flow e root).mp he
    constructor
    · change decide (I.tail e = root) = true
      exact decide_eq_true hh.2.symm
    · exact hh.1
  · intro v e he
    change e ∈ Function.update (I.buildAdjacency flow) root [] v at he
    by_cases hv : v = root
    · subst v
      simp only [Function.update_self, List.not_mem_nil] at he
    · rw [Function.update_of_ne hv] at he
      have hh := (I.buildAdjacency_mem flow e v).mp he
      exact ⟨hh.2.symm, hh.1⟩

theorem LabelsRecovered.partial_run_label_natAbs_le {I : Circulation} {root : Fin I.n}
    {flow : Fin I.m → ℤ} (labels : I.LabelsRecovered root flow)
    (C : ℕ) (hc : I.CostsBounded C) (fuel : ℕ) (v : Fin I.n)
    (visited : (LabelState.run fuel (I.initialLabelState flow root)).1.seen v = true) :
    ((LabelState.run fuel (I.initialLabelState flow root)).1.labels v).natAbs ≤
      (I.n - 1) * C := by
  rw [labels.partial_run_accuracy fuel v visited]
  exact labels.label_natAbs_le C hc v

/-- Every stored label is bounded after every traversal prefix: visited
labels already have their final values, and unvisited labels remain zero. -/
theorem LabelsRecovered.all_partial_run_label_natAbs_le {I : Circulation} {root : Fin I.n}
    {flow : Fin I.m → ℤ} (labels : I.LabelsRecovered root flow)
    (C : ℕ) (hc : I.CostsBounded C) (fuel : ℕ) (v : Fin I.n) :
    ((LabelState.run fuel (I.initialLabelState flow root)).1.labels v).natAbs ≤
      (I.n - 1) * C := by
  cases visited : (LabelState.run fuel (I.initialLabelState flow root)).1.seen v with
  | false =>
    rw [I.partial_run_unvisited_label_eq_zero flow root fuel v visited]
    exact Nat.zero_le _
  | true => exact labels.partial_run_label_natAbs_le C hc fuel v visited

theorem shortestRoutingNetwork_demand_natAbs_le (I : Circulation) (v : Fin (I.n + 1)) :
    (I.shortestRoutingNetwork.demand v).natAbs ≤ I.n + 1 := by
  refine Fin.lastCases ?_ (fun v => ?_) v
  · simp only [shortestRoutingNetwork_source_demand, Int.natAbs_natCast]
    omega
  · simp only [shortestRoutingNetwork_vertex_demand, Int.natAbs_neg, Int.natAbs_one]
    omega

end MinCostFlow.Scaling.Circulation

namespace BuyAtBulkTight.Solver.FiniteNetwork

open MinCostFlow MinCostFlow.Scaling

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A)

theorem recoveryResidual_costsBounded (f : A → ℝ) (C : ℕ)
    (hc : ∀ a, (N.cost a).natAbs ≤ C) : (N.recoveryResidual f).CostsBounded C := by
  intro e
  refine Fin.addCases (fun e => ?_) (fun e => ?_) e
  · obtain ⟨a, rfl⟩ := N.arcEquiv.surjective e
    rw [N.recoveryResidual_cost_forward]
    exact hc a
  · obtain ⟨a, rfl⟩ := N.arcEquiv.surjective e
    rw [N.recoveryResidual_cost_reverse, Int.natAbs_neg]
    exact hc a

theorem recoveryGraph_costsBounded (f : A → ℝ) (C : ℕ)
    (hc : ∀ a, (N.cost a).natAbs ≤ C) : (N.recoveryGraph f).CostsBounded C :=
  (N.recoveryResidual f).shortestRoutingGraph_costsBounded C
    (N.recoveryResidual_costsBounded f C hc)

/-- All integer arc data and demands of the actual second MCF input. -/
theorem recoveryNetwork_input_magnitudes (f : A → ℝ) (C : ℕ)
    (hc : ∀ a, (N.cost a).natAbs ≤ C) :
    (∀ e, (N.recoveryNetwork f).lower e = 0 ∧
      0 ≤ (N.recoveryNetwork f).upper e ∧
      ((N.recoveryNetwork f).upper e).natAbs ≤ Fintype.card V + 1 ∧
      ((N.recoveryNetwork f).cost e).natAbs ≤ C) ∧
    ∀ v, ((N.recoveryNetwork f).demand v).natAbs ≤ Fintype.card V + 1 := by
  constructor
  · intro e
    refine ⟨rfl, Int.natCast_nonneg _, ?_, N.recoveryGraph_costsBounded f C hc e⟩
    change (((N.recoveryGraph f).capacity e : ℤ)).natAbs ≤ Fintype.card V + 1
    rw [Int.natAbs_natCast]
    exact (N.recoveryGraph_bounds f).2.2 e
  · exact (N.recoveryResidual f).shortestRoutingNetwork_demand_natAbs_le

theorem PotentialRecovery.recoveredPotential_natAbs_le {N : FiniteNetwork V A}
    {f : A → ℝ} (recovery : N.PotentialRecovery f) (C : ℕ)
    (hc : ∀ a, (N.cost a).natAbs ≤ C) (v : V) :
    (N.recoveredPotential f recovery.routing v).natAbs ≤ Fintype.card V * C := by
  have bound := recovery.labels.label_natAbs_le C (N.recoveryGraph_costsBounded f C hc)
    (N.vertexEquiv v).castSucc
  simpa only [recoveredPotential, recoveryGraph, Circulation.shortestRoutingGraph,
    recoveryResidual, MCF.activeResidual, toInstance_n, Nat.add_sub_cancel] using bound

theorem PotentialRecovery.recoveredPotential_abs_le {N : FiniteNetwork V A}
    {f : A → ℝ} (recovery : N.PotentialRecovery f) (C : ℕ)
    (hc : ∀ a, (N.cost a).natAbs ≤ C) (v : V) :
    |N.recoveredPotential f recovery.routing v| ≤ (Fintype.card V : ℤ) * C := by
  have bound : ((N.recoveredPotential f recovery.routing v).natAbs : ℤ) ≤
      ((Fintype.card V * C : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (recovery.recoveredPotential_natAbs_le C hc v)
  simpa only [Int.natCast_natAbs, Nat.cast_mul] using bound

/-- Assigned labels remain bounded at every traversal prefix, including
prefixes that stop before all vertices have been visited. -/
theorem PotentialRecovery.partial_run_label_natAbs_le {N : FiniteNetwork V A}
    {f : A → ℝ} (recovery : N.PotentialRecovery f) (C : ℕ)
    (hc : ∀ a, (N.cost a).natAbs ≤ C) (fuel : ℕ)
    (v : Fin (N.recoveryGraph f).n)
    (visited : (Circulation.LabelState.run fuel
      ((N.recoveryGraph f).initialLabelState recovery.routing (Fin.last N.toInstance.n))).1.seen v = true) :
    ((Circulation.LabelState.run fuel
      ((N.recoveryGraph f).initialLabelState recovery.routing (Fin.last N.toInstance.n))).1.labels v).natAbs ≤
      Fintype.card V * C := by
  have bound := recovery.labels.partial_run_label_natAbs_le C
    (N.recoveryGraph_costsBounded f C hc) fuel v visited
  simpa only [recoveryGraph, Circulation.shortestRoutingGraph, recoveryResidual,
    MCF.activeResidual, toInstance_n, Nat.add_sub_cancel] using bound

/-- Every stored label in the actual recovery traversal is bounded after
every prefix, whether or not its vertex has already been visited. -/
theorem PotentialRecovery.all_partial_run_label_natAbs_le {N : FiniteNetwork V A}
    {f : A → ℝ} (recovery : N.PotentialRecovery f) (C : ℕ)
    (hc : ∀ a, (N.cost a).natAbs ≤ C) (fuel : ℕ)
    (v : Fin (N.recoveryGraph f).n) :
    ((Circulation.LabelState.run fuel
      ((N.recoveryGraph f).initialLabelState recovery.routing (Fin.last N.toInstance.n))).1.labels v).natAbs ≤
      Fintype.card V * C := by
  have bound := recovery.labels.all_partial_run_label_natAbs_le C
    (N.recoveryGraph_costsBounded f C hc) fuel v
  simpa only [recoveryGraph, Circulation.shortestRoutingGraph, recoveryResidual,
    MCF.activeResidual, toInstance_n, Nat.add_sub_cancel] using bound

end BuyAtBulkTight.Solver.FiniteNetwork

namespace BuyAtBulkTight.Solver.Sequential

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance magnitudeDecEq : DecidableEq V := Classical.decEq _
local instance magnitudeDecRel : DecidableRel G.Adj := Classical.decRel _

omit [Fintype V] in
/-- The bound also permits signed costs; nonnegative input prices in `[0,B]`
are a special case. -/
theorem splitCost_natAbs_le (buying rental : V → ℤ) (B : ℕ)
    (hb : ∀ v, (buying v).natAbs ≤ B) (ha : ∀ v, (rental v).natAbs ≤ B)
    (e : SplitArc G) : (splitCost G buying rental e).natAbs ≤ 2 * B := by
  rcases e with ⟨v, b⟩ | d
  · cases b
    · simp only [splitCost, Bool.false_eq_true, ite_false, add_zero]
      exact (ha v).trans (by omega)
    · simp only [splitCost, ite_true]
      have bound := Int.natAbs_add_le (rental v) (buying v)
      have buying_bound := hb v
      have rental_bound := ha v
      omega
  · simp only [splitCost, Int.natAbs_zero]
    exact Nat.zero_le _

/-- For a split network, the second MCF instance has `2|V|+1` vertices,
`6|V|+2|Dart|` arc slots, capacities/demands bounded by `2|V|+1`, and
costs bounded by `2B`. These bounds are independent of the grid denominator. -/
theorem splitNetwork_recovery_input_magnitudes (M : ℕ) (x : V → ℝ)
    (buying rental : V → ℤ) (B : ℕ)
    (hb : ∀ v, (buying v).natAbs ≤ B) (ha : ∀ v, (rental v).natAbs ≤ B)
    (f : SplitArc G → ℝ) :
    let N := splitNetwork G M x buying rental s t
    (N.recoveryGraph f).n = 2 * Fintype.card V + 1 ∧
    (N.recoveryGraph f).m = 6 * Fintype.card V + 2 * Fintype.card G.Dart ∧
    (∀ e, (N.recoveryNetwork f).lower e = 0 ∧
      0 ≤ (N.recoveryNetwork f).upper e ∧
      ((N.recoveryNetwork f).upper e).natAbs ≤ 2 * Fintype.card V + 1 ∧
      ((N.recoveryNetwork f).cost e).natAbs ≤ 2 * B) ∧
    ∀ v, ((N.recoveryNetwork f).demand v).natAbs ≤ 2 * Fintype.card V + 1 := by
  let N := splitNetwork G M x buying rental s t
  have hv : Fintype.card (SplitVertex V) = 2 * Fintype.card V := by
    simp [SplitVertex, Nat.mul_comm]
  have he : Fintype.card (SplitArc G) = 2 * Fintype.card V + Fintype.card G.Dart := by
    simp [SplitArc, Nat.mul_comm]
  have size := N.recoveryGraph_bounds f
  have inputs := N.recoveryNetwork_input_magnitudes f (2 * B)
    (splitCost_natAbs_le G buying rental B hb ha)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hv] using size.1
  · calc
      _ = 2 * Fintype.card (SplitArc G) + Fintype.card (SplitVertex V) := size.2.1
      _ = _ := by rw [hv, he]; omega
  · simpa only [hv] using inputs

theorem splitNetwork_recoveredPotential_natAbs_le (M : ℕ) (x : V → ℝ)
    (buying rental : V → ℤ) (B : ℕ)
    (hb : ∀ v, (buying v).natAbs ≤ B) (ha : ∀ v, (rental v).natAbs ≤ B)
    (f : SplitArc G → ℝ)
    (recovery : (splitNetwork G M x buying rental s t).PotentialRecovery f)
    (v : SplitVertex V) :
    ((splitNetwork G M x buying rental s t).recoveredPotential f recovery.routing v).natAbs ≤
      4 * Fintype.card V * B := by
  have bound := recovery.recoveredPotential_natAbs_le (2 * B)
    (splitCost_natAbs_le G buying rental B hb ha) v
  have hv : Fintype.card (SplitVertex V) = 2 * Fintype.card V := by
    simp [SplitVertex, Nat.mul_comm]
  rw [hv] at bound
  convert bound using 1
  ring

/-- A path supplies both MCF optima, and the potential extracted from the
second one has magnitude at most `4|V|B`. No solver is a premise. -/
theorem splitNetwork_exists_bounded_potential_recovery {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v))
    (buying rental : V → ℤ) (B : ℕ)
    (hb : ∀ v, (buying v).natAbs ≤ B) (ha : ∀ v, (rental v).natAbs ≤ B)
    (path : G.Path s t) :
    ∃ f : SplitArc G → ℤ,
      (splitNetwork G M x buying rental s t).Optimal (fun a => (f a : ℝ)) ∧
      ∃ recovery : (splitNetwork G M x buying rental s t).PotentialRecovery (fun a => (f a : ℝ)),
        ∀ v, ((splitNetwork G M x buying rental s t).recoveredPotential
          (fun a => (f a : ℝ)) recovery.routing v).natAbs ≤ 4 * Fintype.card V * B := by
  obtain ⟨f, optimal, ⟨recovery⟩⟩ :=
    splitNetwork_exists_potential_recovery G hM x hx grid buying rental path
  exact ⟨f, optimal, recovery,
    splitNetwork_recoveredPotential_natAbs_le G M x buying rental B hb ha _ recovery⟩

end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.FiniteNetwork.PotentialRecovery.partial_run_label_natAbs_le
#print axioms MinCostFlow.Scaling.Circulation.LabelsRecovered.all_partial_run_label_natAbs_le
#print axioms BuyAtBulkTight.Solver.FiniteNetwork.PotentialRecovery.all_partial_run_label_natAbs_le
#print axioms BuyAtBulkTight.Solver.Sequential.splitNetwork_exists_bounded_potential_recovery
