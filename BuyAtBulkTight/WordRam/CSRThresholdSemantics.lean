import BuyAtBulkTight.WordRam.CSRMemory
import BuyAtBulkTight.WordRam.ThresholdGraph

/-! The guarded cost array of the concrete memory graph and the abstract
unit-cost threshold graph agree on every actual arc.  This avoids claiming
that their irrelevant out-of-range cost functions are equal. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open MinCostFlow.LowStretch

theorem csrGraph_index_bound (vertices : ℕ) (keys : List ℕ) (u k : ℕ)
    (high : k < (csrGraph vertices keys).hi u) : k < keys.length := by
  by_cases sourceBound : u < vertices
  · exact high.trans_le (csrGraph_intervals vertices keys u sourceBound).2
  · simp only [csrGraph, sourceBound, ite_false, Nat.not_lt_zero] at high

theorem maskedCSRGraph_arc_iff (vertexKeys dartKeys : List ℕ) (threshold u v cost : ℕ) :
    (maskedCSRGraph vertexKeys dartKeys threshold).Arc u v cost ↔
      (thresholdGraph (csrGraph vertexKeys.length dartKeys) (fun v => vertexKeys.getD v 0) threshold).Arc u v cost := by
  constructor
  · rintro ⟨k, low, high, head, value, allowed⟩
    have bound := csrGraph_index_bound vertexKeys.length dartKeys u k high
    refine ⟨k, low, high, head, ?_, allowed⟩
    change 1 = cost
    change (if k < dartKeys.length then 1 else 0) = cost at value
    simpa only [bound, ite_true] using value
  · rintro ⟨k, low, high, head, value, allowed⟩
    have bound := csrGraph_index_bound vertexKeys.length dartKeys u k high
    refine ⟨k, low, high, head, ?_, allowed⟩
    change (if k < dartKeys.length then 1 else 0) = cost
    change 1 = cost at value
    simpa only [bound, ite_true] using value

theorem maskedCSRGraph_reach_iff (vertexKeys dartKeys : List ℕ) (threshold source target cost : ℕ) :
    (maskedCSRGraph vertexKeys dartKeys threshold).Reach source target cost ↔
      (thresholdGraph (csrGraph vertexKeys.length dartKeys) (fun v => vertexKeys.getD v 0) threshold).Reach
        source target cost := by
  constructor
  · intro walk
    induction walk with
    | refl => exact AG.Reach.refl
    | step _ arc ih => exact AG.Reach.step ih ((maskedCSRGraph_arc_iff _ _ _ _ _ _).mp arc)
  · intro walk
    induction walk with
    | refl => exact AG.Reach.refl
    | step _ arc ih => exact AG.Reach.step ih ((maskedCSRGraph_arc_iff _ _ _ _ _ _).mpr arc)

theorem UnitCSRAt.thresholdReach_iff {memory : ℕ → ℕ} {base threshold : ℕ} {vertexKeys dartKeys : List ℕ}
    (arrays : UnitCSRAt memory base vertexKeys dartKeys threshold) (source target : ℕ)
    (sourceBound : source < vertexKeys.length) (targetBound : target < vertexKeys.length)
    (sourceFree : vertexKeys.getD source 0 = 0) (targetFree : vertexKeys.getD target 0 = 0) :
    (∃ cost, ((unitCSRLayout base vertexKeys.length dartKeys.length).g memory).Reach source target cost ∧
      cost < vertexKeys.length + 1) ↔
      thresholdReach (csrGraph vertexKeys.length dartKeys) (fun v => vertexKeys.getD v 0)
        vertexKeys.length source target threshold := by
  rw [arrays.graph_eq]
  have first : (thresholdGraph (csrGraph vertexKeys.length dartKeys)
      (fun v => vertexKeys.getD v 0) threshold).ok source :=
    ⟨sourceBound, by change vertexKeys.getD source 0 ≤ threshold; rw [sourceFree]; omega⟩
  have last : (thresholdGraph (csrGraph vertexKeys.length dartKeys)
      (fun v => vertexKeys.getD v 0) threshold).ok target :=
    ⟨targetBound, by change vertexKeys.getD target 0 ≤ threshold; rw [targetFree]; omega⟩
  unfold thresholdReach
  constructor
  · rintro ⟨cost, walk, bound⟩
    exact ⟨first, last, cost, (maskedCSRGraph_reach_iff _ _ _ _ _ _).mp walk, bound⟩
  · rintro ⟨_, _, cost, walk, bound⟩
    exact ⟨cost, (maskedCSRGraph_reach_iff _ _ _ _ _ _).mpr walk, bound⟩

#print axioms maskedCSRGraph_reach_iff
#print axioms UnitCSRAt.thresholdReach_iff

end BuyAtBulkTight.WordRam
