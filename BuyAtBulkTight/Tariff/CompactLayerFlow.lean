import BuyAtBulkTight.Tariff.CompactCloneFlow
import BuyAtBulkTight.Tariff.RationalCopyProportions
import BuyAtBulkTight.Tariff.LayerMarginals
import BuyAtBulkTight.Rounding.NodeLPBridge

/-! The sorted-throughput cloning construction on a compact rational flow.
Every clone transport coordinate is computed directly from one original
transport coordinate and two rational proportions. No assignment to an
entire path is part of the representation. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Tariff.CompactLayers
open BuyAtBulk BuyAtBulkTight.Rounding
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {V T : Type} [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
  {h : ℕ} {G : SimpleGraph (V ⊕ T)}
  (f : CompactFlow.Solution G h)

abbrev Fiber := LayerCloning.Fiber (V := V) (T := T) h

local instance : DecidableEq (Sigma (Fiber (V := V) (T := T) (h := h))) := Classical.decEq _
local instance : DecidableRel (cloneGraph G (Fiber (h := h))).Adj := Classical.decRel _

def throughput (v : V) (i : Fin h) : ℚ := f.node i (.inl v)

theorem throughput_nonnegative (v : V) (i : Fin h) : 0 ≤ throughput f v i :=
  f.node_nonneg i (.inl v)

theorem throughput_bounded (v : V) (i : Fin h) : throughput f v i ≤ 1 :=
  (f.capacity i (.inl v)).trans (f.opening_bounds (.inl v)).2

def layers (v : V) : ThroughputLayers h :=
  rationalLayers (throughput f v) f.demand (throughput_nonnegative f v)
    (throughput_bounded f v) f.demand_pos

def proportions (i : Fin h) : ∀ x : V ⊕ T, Fiber (h := h) x → ℚ
  | .inl v => RationalCopies.proportion (throughput f v) i
  | .inr _ => fun _ => 1

def opening : Sigma (Fiber (V := V) (T := T) (h := h)) → ℚ
  | ⟨.inl v, j⟩ => RationalCopies.width (throughput f v) j
  | ⟨.inr _, _⟩ => 1

theorem proportions_nonnegative (i : Fin h) (x : V ⊕ T) (j : Fiber (h := h) x) :
    0 ≤ proportions f i x j := by
  cases x with
  | inl v =>
      exact RationalCopies.proportion_nonnegative (throughput f v) f.demand
        (throughput_nonnegative f v) (throughput_bounded f v) f.demand_pos i j
  | inr t => exact zero_le_one

theorem proportions_total (i : Fin h) (x : V ⊕ T) :
    (∑ j, proportions f i x j) = 1 := by
  cases x with
  | inl v =>
      exact RationalCopies.proportion_total (throughput f v) f.demand
        (throughput_nonnegative f v) (throughput_bounded f v) f.demand_pos i
  | inr t => change (∑ _j : PUnit, (1 : ℚ)) = 1; simp

theorem opening_bounds (a : Sigma (Fiber (V := V) (T := T) (h := h))) :
    0 ≤ opening f a ∧ opening f a ≤ 1 := by
  rcases a with ⟨v | t, j⟩
  · exact RationalCopies.width_bounds (throughput f v) f.demand
      (throughput_nonnegative f v) (throughput_bounded f v) f.demand_pos j
  · exact ⟨zero_le_one, le_rfl⟩

theorem copy_capacity (i : Fin h) (a : Sigma (Fiber (V := V) (T := T) (h := h))) :
    proportions f i a.1 a.2 * f.node i a.1 ≤ opening f a := by
  rcases a with ⟨v | t, j⟩
  · exact RationalCopies.proportion_capacity (throughput f v) f.demand
      (throughput_nonnegative f v) (throughput_bounded f v) f.demand_pos i j
  · simpa only [proportions, opening, one_mul] using
      (f.capacity i (.inr t)).trans (f.opening_bounds (.inr t)).2

variable (private_source : ∀ i, ∃ t, f.source i = Sum.inr t)
  (private_target : ∀ i, ∃ t, f.target i = Sum.inr t)

include private_source in
theorem source_singleton (i : Fin h) : Subsingleton (Fiber (h := h) (f.source i)) := by
  obtain ⟨t, equal⟩ := private_source i
  rw [equal]
  exact inferInstanceAs (Subsingleton PUnit)

include private_target in
theorem target_singleton (i : Fin h) : Subsingleton (Fiber (h := h) (f.target i)) := by
  obtain ⟨t, equal⟩ := private_target i
  rw [equal]
  exact inferInstanceAs (Subsingleton PUnit)

/-- The actual compact clone flow, independent of all tariffs. -/
def solution : CompactFlow.Solution (cloneGraph G (Fiber (h := h))) h :=
  CompactCloning.solution f LayerCloning.anchor (proportions f) (proportions_total f)
    (proportions_nonnegative f) (opening f) (opening_bounds f) (copy_capacity f)
    (source_singleton f private_source) (target_singleton f private_target)

theorem solution_opening (v : V) (j : ThroughputLayers.Copy h) :
    ((solution f private_source private_target).opening ⟨.inl v, j⟩ : ℝ) =
      (layers f v).copyWidth j :=
  RationalCopies.width_cast (throughput f v) f.demand
    (throughput_nonnegative f v) (throughput_bounded f v) f.demand_pos j

theorem solution_node (i : Fin h) (v : V) (j : ThroughputLayers.Copy h) :
    (solution f private_source private_target).node i ⟨.inl v, j⟩ =
      RationalCopies.usage (throughput f v) i j :=
  RationalCopies.proportion_usage (throughput f v) f.demand
    (throughput_nonnegative f v) (throughput_bounded f v) f.demand_pos i j

theorem solution_copy_load (v : V) (j : ThroughputLayers.Copy h) :
    (∑ i, (f.demand i : ℝ) *
      ((solution f private_source private_target).node i ⟨.inl v, j⟩ : ℝ)) =
      (layers f v).copyWidth j * (layers f v).copyLoad j :=
  RationalCopies.weighted_copy_load (throughput f v) f.demand
    (throughput_nonnegative f v) (throughput_bounded f v) f.demand_pos j

/-- Passing to simple paths discards only nonnegative circulation and hence
retains the needed upper bound on each weighted clone load. -/
theorem path_copy_load_le (v : V) (j : ThroughputLayers.Copy h) :
    (∑ i, (f.demand i : ℝ) *
      ((∑ p, if Sigma.mk (.inl v) j ∈ p.val.support then
        (solution f private_source private_target).pathFlow i p else 0 : ℚ) : ℝ)) ≤
      (layers f v).copyWidth j * (layers f v).copyLoad j := by
  rw [← solution_copy_load f private_source private_target v j]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left
  · exact Rat.cast_le.mpr ((solution f private_source private_target).pathFlow_nodes_le i ⟨.inl v,j⟩)
  · exact Rat.cast_nonneg.mpr (f.demand_pos i).le

theorem vertex_count : Fintype.card (Sigma (Fiber (V := V) (T := T) (h := h))) =
    Fintype.card V * (h + 1) + Fintype.card T := LayerCloning.fiber_card

theorem coordinate_count :
    Fintype.card (CompactFlow.VariableIndex (Sigma (Fiber (V := V) (T := T) (h := h))) h) =
      (Fintype.card V * (h + 1) + Fintype.card T) + h *
        ((Fintype.card V * (h + 1) + Fintype.card T) +
          (Fintype.card V * (h + 1) + Fintype.card T) ^ 2) := by
  rw [CompactFlow.variable_count, vertex_count]

theorem path_support_bound :
    (∑ i, (CompactFlow.pathSupport ((solution f private_source private_target).pathFlow i)).card) ≤
      h * ((Fintype.card V * (h + 1) + Fintype.card T) ^ 2 + 1) := by
  simpa only [vertex_count] using
    (solution f private_source private_target).total_pathFlow_support_bound

end BuyAtBulkTight.Tariff.CompactLayers

#print axioms BuyAtBulkTight.Tariff.CompactLayers.solution_copy_load
#print axioms BuyAtBulkTight.Tariff.CompactLayers.path_copy_load_le
