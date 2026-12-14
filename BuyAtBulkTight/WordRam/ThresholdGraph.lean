import BuyAtBulkTight.WordRam.DijkstraHopCost
import Mathlib.Data.Finset.Basic

/-! The actual unit-cost graph used for a bottleneck threshold test.  The
threshold changes only allowed vertices.  Its first successful positive
integer threshold is proved to equal a stored vertex key. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open MinCostFlow.LowStretch

def thresholdGraph (graph : AG) (keys : ℕ → ℕ) (threshold : ℕ) : AG where
  lo := graph.lo
  hi := graph.hi
  hd := graph.hd
  cs := fun _ => 1
  ok := fun v => graph.ok v ∧ keys v ≤ threshold

theorem thresholdGraph_arc_mono (graph : AG) (keys : ℕ → ℕ) {first second u v cost : ℕ}
    (order : first ≤ second) (arc : (thresholdGraph graph keys first).Arc u v cost) :
    (thresholdGraph graph keys second).Arc u v cost := by
  obtain ⟨k, low, high, head, value, allowed, threshold⟩ := arc
  exact ⟨k, low, high, head, value, allowed, threshold.trans order⟩

theorem thresholdGraph_reach_mono (graph : AG) (keys : ℕ → ℕ) {first second source target cost : ℕ}
    (order : first ≤ second) (walk : (thresholdGraph graph keys first).Reach source target cost) :
    (thresholdGraph graph keys second).Reach source target cost := by
  induction walk with
  | refl => exact AG.Reach.refl
  | step _ arc ih => exact AG.Reach.step ih (thresholdGraph_arc_mono graph keys order arc)

def thresholdReach (graph : AG) (keys : ℕ → ℕ) (vertices source target threshold : ℕ) : Prop :=
  (thresholdGraph graph keys threshold).ok source ∧
    (thresholdGraph graph keys threshold).ok target ∧
    ∃ cost, (thresholdGraph graph keys threshold).Reach source target cost ∧ cost < vertices + 1

theorem thresholdReach_mono (graph : AG) (keys : ℕ → ℕ) (vertices source target : ℕ)
    {first second : ℕ} (order : first ≤ second)
    (reachable : thresholdReach graph keys vertices source target first) :
    thresholdReach graph keys vertices source target second := by
  obtain ⟨⟨sourceAllowed, sourceKey⟩, ⟨targetAllowed, targetKey⟩, cost, walk, bound⟩ := reachable
  exact ⟨⟨sourceAllowed, sourceKey.trans order⟩, ⟨targetAllowed, targetKey.trans order⟩,
    cost, thresholdGraph_reach_mono graph keys order walk, bound⟩

theorem thresholdGraph_eq_of_flags (graph : AG) (keys : ℕ → ℕ) (first second : ℕ)
    (flags : ∀ v, graph.ok v → (keys v ≤ first ↔ keys v ≤ second)) :
    thresholdGraph graph keys first = thresholdGraph graph keys second := by
  unfold thresholdGraph
  congr 1
  funext v
  exact propext (and_congr_right (flags v))

theorem thresholdReach_eq_of_flags (graph : AG) (keys : ℕ → ℕ)
    (vertices source target first second : ℕ)
    (flags : ∀ v, graph.ok v → (keys v ≤ first ↔ keys v ≤ second)) :
    thresholdReach graph keys vertices source target first ↔
      thresholdReach graph keys vertices source target second := by
  unfold thresholdReach
  rw [thresholdGraph_eq_of_flags graph keys first second flags]

/-- A stable threshold predicate cannot first become true between two
successive stored keys.  The proof uses the preceding integer, not a
supplied minimizing path or a supplied optimum. -/
theorem minimum_threshold_is_key (keys : Finset ℕ) (predicate : ℕ → Prop)
    (stable : ∀ first second, (∀ key ∈ keys, key ≤ first ↔ key ≤ second) →
      (predicate first ↔ predicate second))
    (minimum : ℕ) (positive : 0 < minimum) (trueAt : predicate minimum)
    (minimal : ∀ smaller < minimum, ¬ predicate smaller) : minimum ∈ keys := by
  by_contra absent
  have equalFlags : ∀ key ∈ keys, key ≤ minimum ↔ key ≤ minimum - 1 := by
    intro key member
    have different : key ≠ minimum := by intro equal; exact absent (equal ▸ member)
    omega
  exact minimal (minimum - 1) (by omega) ((stable minimum (minimum - 1) equalFlags).mp trueAt)

theorem thresholdReach_minimum_is_key (graph : AG) (keys : ℕ → ℕ)
    (vertices source target : ℕ) (stored : Finset ℕ)
    (inventory : ∀ v, graph.ok v → keys v ∈ stored)
    (minimum : ℕ) (positive : 0 < minimum)
    (trueAt : thresholdReach graph keys vertices source target minimum)
    (minimal : ∀ smaller < minimum, ¬ thresholdReach graph keys vertices source target smaller) :
    minimum ∈ stored := by
  apply minimum_threshold_is_key stored (thresholdReach graph keys vertices source target)
    (minimum := minimum) (positive := positive) (trueAt := trueAt) (minimal := minimal)
  intro first second flags
  exact thresholdReach_eq_of_flags graph keys vertices source target first second
    (fun v allowed => flags (keys v) (inventory v allowed))

#print axioms thresholdReach_mono
#print axioms thresholdReach_minimum_is_key

end BuyAtBulkTight.WordRam
