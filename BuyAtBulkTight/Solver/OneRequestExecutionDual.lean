import BuyAtBulkTight.Solver.OneRequestExecutionRaw

set_option autoImplicit false

/-!
# Prices recovered on the original compact first-flow result

Residual inequalities are applied to the raw integral arc flow, not to an
executed path extraction or canonical relift.  Exact semantic throughputs
from `OneRequestExecutionRaw` justify the simple-path distance calculation.
The parallel resource arcs may split their common throughput differently
when their original costs tie; the scalar argument handles that case.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.Sequential.OneRequestExecution

open scoped BigOperators

variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance rawDualDecEq : DecidableEq V := Classical.decEq _
local instance rawDualDecRel : DecidableRel G.Adj := Classical.decRel _

variable {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
  (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ)
  (hb : ∀ v, 0 ≤ buying v) (g : SplitArc G → ℤ)
  (feasible : (splitNetwork G M x buying rental s t).Feasible (fun a => (g a : ℝ)))
  (f : UnitFlow (G.Path s t))
  (nodes : ∀ v, (M : ℝ) * f.nodeLoad G v =
    (g (.inl (v, false)) : ℝ) + (g (.inl (v, true)) : ℝ))
  (arcs : ∀ d : G.Dart, (M : ℝ) * f.transport G d.fst d.snd = (g (.inr d) : ℝ))
  (bound : ∀ a, (g a : ℝ) ≤ M)
  (y : SplitVertex V → ℤ)
  (forward : ∀ a, (g a : ℝ) < (splitCapacity G M x a : ℝ) →
    y (splitTail G a) - y (splitHead G a) ≤ splitCost G buying rental a)
  (reverse : ∀ a, (0 : ℝ) < g a →
    splitCost G buying rental a ≤ y (splitTail G a) - y (splitHead G a))

include hM hx grid hb feasible nodes bound forward reverse in
theorem raw_resource_identities (v : V) :
    0 ≤ splitPrice rental y v ∧ splitPrice rental y v ≤ (buying v : ℝ) ∧
      ((rental v : ℝ) + splitPrice rental y v) * f.nodeLoad G v =
        splitDifference y v * f.nodeLoad G v ∧
      splitPrice rental y v * (f.nodeLoad G v - x v) =
        (buying v : ℝ) * max (f.nodeLoad G v - x v) 0 := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have low_nonneg : (0 : ℝ) ≤ g (.inl (v, false)) := by
    simpa only [splitNetwork, Int.cast_zero] using (feasible.2 (.inl (v, false))).1
  have high_nonneg : (0 : ℝ) ≤ g (.inl (v, true)) := by
    simpa only [splitNetwork, Int.cast_zero] using (feasible.2 (.inl (v, true))).1
  have low_cap : (g (.inl (v, false)) : ℝ) ≤ (M : ℝ) * x v := by
    have capacity := (feasible.2 (.inl (v, false))).2
    change (g (.inl (v, false)) : ℝ) ≤ (openingUnits M x v : ℝ) at capacity
    rwa [openingUnits_cast hM x grid v] at capacity
  have node_eq := nodes v
  have penalty_nonneg : (0 : ℝ) ≤ buying v := by exact_mod_cast hb v
  apply excess_price_identities (hx v) (f.nodeLoad_nonneg G v) penalty_nonneg
  · intro unused
    have smaller : f.nodeLoad G v < x v :=
      (min_lt_iff.mp unused).resolve_left (lt_irrefl _)
    have active : (g (.inl (v, false)) : ℝ) <
        (splitCapacity G M x (.inl (v, false)) : ℝ) := by
      change (g (.inl (v, false)) : ℝ) < (openingUnits M x v : ℝ)
      rw [openingUnits_cast hM x grid v]
      have scaled := mul_lt_mul_of_pos_left smaller hm
      linarith
    have price := forward (.inl (v, false)) active
    simp only [splitTail, splitHead, splitCost, Bool.false_eq_true, ite_false, add_zero] at price
    unfold splitDifference
    exact_mod_cast price
  · intro used
    have load_positive := lt_of_lt_of_le used (min_le_right (x v) (f.nodeLoad G v))
    have total_positive : (0 : ℝ) <
        (g (.inl (v, false)) : ℝ) + (g (.inl (v, true)) : ℝ) := by
      rw [← node_eq]
      exact mul_pos hm load_positive
    by_cases low_positive : (0 : ℝ) < g (.inl (v, false))
    · have price := reverse (.inl (v, false)) low_positive
      simp only [splitTail, splitHead, splitCost, Bool.false_eq_true, ite_false, add_zero] at price
      unfold splitDifference
      exact_mod_cast price
    · have high_positive : (0 : ℝ) < g (.inl (v, true)) := by linarith
      have price := reverse (.inl (v, true)) high_positive
      simp only [splitTail, splitHead, splitCost, ite_true] at price
      have casted : (rental v : ℝ) + (buying v : ℝ) ≤ splitDifference y v := by
        unfold splitDifference
        exact_mod_cast price
      linarith
  · have active : (g (.inl (v, true)) : ℝ) <
        (splitCapacity G M x (.inl (v, true)) : ℝ) := by
      change (g (.inl (v, true)) : ℝ) < ((2 * (M : ℤ) : ℤ) : ℝ)
      push_cast
      linarith [bound (.inl (v, true))]
    have price := forward (.inl (v, true)) active
    simp only [splitTail, splitHead, splitCost, ite_true] at price
    unfold splitDifference
    exact_mod_cast price
  · intro excess_positive
    have difference_positive : 0 < f.nodeLoad G v - x v :=
      (lt_max_iff.mp excess_positive).resolve_right (lt_irrefl _)
    have high_positive : (0 : ℝ) < g (.inl (v, true)) := by
      have scaled := mul_pos hm difference_positive
      nlinarith
    have price := reverse (.inl (v, true)) high_positive
    simp only [splitTail, splitHead, splitCost, ite_true] at price
    unfold splitDifference
    exact_mod_cast price

include hM bound forward in
theorem raw_transit_bound (u v : V) (adjacent : G.Adj u v) :
    (y (u, true) : ℝ) - (y (v, false) : ℝ) ≤ 0 := by
  let d : G.Dart := ⟨(u, v), adjacent⟩
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have active : (g (.inr d) : ℝ) < (splitCapacity G M x (.inr d) : ℝ) := by
    change (g (.inr d) : ℝ) < ((2 * (M : ℤ) : ℤ) : ℝ)
    push_cast
    linarith [bound (.inr d)]
  have price := forward (.inr d) active
  simp only [splitTail, splitHead, splitCost, d] at price
  exact_mod_cast price

include hM arcs bound forward reverse in
theorem raw_transit_tight (u v : V) :
    ((y (u, true) : ℝ) - (y (v, false) : ℝ)) * f.transport G u v = 0 := by
  by_cases adjacent : G.Adj u v
  · by_cases zero : f.transport G u v = 0
    · simp [zero]
    · have positive := lt_of_le_of_ne (f.transport_nonneg G u v) (Ne.symm zero)
      have hm : (0 : ℝ) < M := by exact_mod_cast hM
      let d : G.Dart := ⟨(u, v), adjacent⟩
      have raw_positive : (0 : ℝ) < g (.inr d) := by
        rw [← arcs d]
        exact mul_pos hm positive
      have lower := reverse (.inr d) raw_positive
      simp only [splitTail, splitHead, splitCost, d] at lower
      have lower_real : (0 : ℝ) ≤ (y (u, true) : ℝ) - (y (v, false) : ℝ) := by
        exact_mod_cast lower
      have upper := raw_transit_bound G hM x buying rental g bound y forward u v adjacent
      rw [le_antisymm upper lower_real, zero_mul]
  · rw [f.transport_nonedge G u v adjacent, mul_zero]

include hM hx grid hb feasible nodes arcs bound forward reverse in
/-- The original compact first result and potentials recovered on that same
result satisfy the exact one-request identity. -/
theorem graph_excess_of_raw_potential [Nonempty (G.Path s t)] :
    (∀ v, 0 ≤ splitPrice rental y v ∧ splitPrice rental y v ≤ (buying v : ℝ)) ∧
      graphExcessCost G buying rental x f =
        graphDistance G s t (fun v => (rental v : ℝ) + splitPrice rental y v) -
          ∑ v, splitPrice rental y v * x v := by
  let price := splitPrice rental y
  have ids := raw_resource_identities G hM x hx grid buying rental hb g feasible
    f nodes bound y forward reverse
  have tight := raw_transit_tight G hM x buying rental g f arcs bound y forward reverse
  have pairing := f.potential_pairing_of_tight_transport G
    (fun v => (y (v, false) : ℝ)) (fun v => (y (v, true) : ℝ)) tight
  have mean : (∑ v, ((rental v : ℝ) + price v) * f.nodeLoad G v) =
      (y (s, false) : ℝ) - (y (t, true) : ℝ) := by
    calc
      _ = ∑ v, splitDifference y v * f.nodeLoad G v :=
        Finset.sum_congr rfl (fun v _ => (ids v).2.2.1)
      _ = _ := pairing
  have distance_eq : graphDistance G s t (fun v => (rental v : ℝ) + price v) =
      (y (s, false) : ℝ) - (y (t, true) : ℝ) := by
    apply le_antisymm
    · exact (graphDistance_le_flow G s t _ f).trans_eq mean
    · apply Finset.le_inf'
      intro path _
      apply path_potential_lower G (fun v => (y (v, false) : ℝ))
        (fun v => (y (v, true) : ℝ))
      · intro v
        have lower := le_max_left (splitDifference y v - (rental v : ℝ)) 0
        change splitDifference y v ≤
          (rental v : ℝ) + max (splitDifference y v - (rental v : ℝ)) 0
        linarith
      · exact raw_transit_bound G hM x buying rental g bound y forward
  refine ⟨fun v => ⟨(ids v).1, (ids v).2.1⟩, ?_⟩
  calc
    _ = ∑ v, (((rental v : ℝ) + price v) * f.nodeLoad G v - price v * x v) := by
      apply Finset.sum_congr rfl
      intro v _
      have identity := (ids v).2.2.2
      change splitPrice rental y v * (f.nodeLoad G v - x v) = _ at identity
      change (rental v : ℝ) * f.nodeLoad G v +
        (buying v : ℝ) * max (f.nodeLoad G v - x v) 0 = _
      dsimp only [price]
      nlinarith
    _ = _ := by rw [Finset.sum_sub_distrib, mean, distance_eq]

end BuyAtBulkTight.Solver.Sequential.OneRequestExecution

#print axioms BuyAtBulkTight.Solver.Sequential.OneRequestExecution.graph_excess_of_raw_potential
