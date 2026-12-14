import BuyAtBulkTight.External.MinCostFlow.LowStretch.DijAbs
import Mathlib.Tactic.Ring

/-! Positive hop perturbations preserve the minimum original integer cost.
Zero original costs are allowed.  The factor exceeds the number of arcs in a
simple comparison path, so one unit of original cost dominates every hop tie.
The graph bridge below relates the actual transformed arc costs to walks. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam.HopPerturbation
open MinCostFlow.LowStretch

def cost (vertices original : ℕ) : ℕ := (vertices + 1) * original + 1

theorem cost_positive (vertices original : ℕ) : 0 < cost vertices original := by
  unfold cost
  omega

theorem cost_mono (vertices : ℕ) {first second : ℕ} (order : first ≤ second) :
    cost vertices first ≤ cost vertices second :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ order) _

theorem sum_cost (vertices : ℕ) (original : List ℕ) :
    (original.map (cost vertices)).sum = (vertices + 1) * original.sum + original.length := by
  induction original with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, cost]; ring

/-- No bound on the chosen walk's length is needed for this implication. -/
theorem original_le_of_perturbed_le (vertices first second firstHops secondHops : ℕ)
    (shortComparison : secondHops ≤ vertices)
    (order : (vertices + 1) * first + firstHops ≤ (vertices + 1) * second + secondHops) :
    first ≤ second := by
  by_contra contrary
  have step : second + 1 ≤ first := by omega
  have scaled := Nat.mul_le_mul_left (vertices + 1) step
  rw [Nat.mul_add, Nat.mul_one] at scaled
  omega

theorem perturbed_lt_of_original_lt (vertices first second firstHops secondHops : ℕ)
    (shortFirst : firstHops ≤ vertices) (order : first < second) :
    (vertices + 1) * first + firstHops < (vertices + 1) * second + secondHops := by
  have scaled := Nat.mul_le_mul_left (vertices + 1) order
  rw [Nat.mul_succ] at scaled
  omega

theorem perturbed_le_iff (vertices first second firstHops secondHops : ℕ)
    (shortFirst : firstHops ≤ vertices) (shortSecond : secondHops ≤ vertices) :
    (vertices + 1) * first + firstHops ≤ (vertices + 1) * second + secondHops ↔
      first < second ∨ (first = second ∧ firstHops ≤ secondHops) := by
  constructor
  · intro order
    have original := original_le_of_perturbed_le vertices first second firstHops secondHops shortSecond order
    rcases lt_or_eq_of_le original with strict | equal
    · exact Or.inl strict
    · exact Or.inr ⟨equal, by subst second; omega⟩
  · rintro (strict | ⟨rfl, hops⟩)
    · exact (perturbed_lt_of_original_lt vertices first second firstHops secondHops shortFirst strict).le
    · omega

theorem list_minimum_preserves_original (vertices : ℕ) (chosen comparison : List ℕ)
    (shortComparison : comparison.length ≤ vertices)
    (minimum : (chosen.map (cost vertices)).sum ≤ (comparison.map (cost vertices)).sum) :
    chosen.sum ≤ comparison.sum := by
  rw [sum_cost, sum_cost] at minimum
  exact original_le_of_perturbed_le vertices chosen.sum comparison.sum chosen.length comparison.length
    shortComparison minimum

def infinity (vertices maximumCost : ℕ) : ℕ := vertices * cost vertices maximumCost + 1

theorem path_below_infinity (vertices maximumCost : ℕ) (original : List ℕ)
    (short : original.length ≤ vertices) (bounded : ∀ a ∈ original, a ≤ maximumCost) :
    (original.map (cost vertices)).sum < infinity vertices maximumCost := by
  have sumBound : (original.map (cost vertices)).sum ≤ original.length * cost vertices maximumCost := by
    induction original with
    | nil => simp
    | cons a rest ih =>
      have first := cost_mono vertices (bounded a (by simp))
      have tail := ih (by simp only [List.length_cons] at short; omega)
        (fun b member => bounded b (by simp [member]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      calc
        _ ≤ cost vertices maximumCost + rest.length * cost vertices maximumCost := Nat.add_le_add first tail
        _ = _ := by ring
  have bound := sumBound.trans (Nat.mul_le_mul_right _ short)
  unfold infinity
  omega

theorem cost_lt_pow (vertices maximumCost b : ℕ)
    (vertexBound : vertices + 1 < 2 ^ b) (costBound : maximumCost + 1 < 2 ^ b) :
    cost vertices maximumCost < 2 ^ (2 * b) := by
  have upper : cost vertices maximumCost ≤ (vertices + 1) * (maximumCost + 1) := by
    unfold cost
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have strict := Nat.mul_lt_mul_of_lt_of_le vertexBound costBound.le (Nat.two_pow_pos b)
  apply upper.trans_lt strict |>.trans_eq
  rw [← pow_add]
  congr 1
  omega

theorem infinity_lt_pow (vertices maximumCost b : ℕ)
    (vertexBound : vertices + 1 < 2 ^ b) (costBound : maximumCost + 1 < 2 ^ b) :
    infinity vertices maximumCost < 2 ^ (3 * b) := by
  have small := cost_lt_pow vertices maximumCost b vertexBound costBound
  have positive := cost_positive vertices maximumCost
  have upper : infinity vertices maximumCost ≤ (vertices + 1) * cost vertices maximumCost := by
    unfold infinity
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have strict := Nat.mul_lt_mul_of_lt_of_le vertexBound small.le (Nat.two_pow_pos (2 * b))
  apply upper.trans_lt strict |>.trans_eq
  rw [← pow_add]
  congr 1
  omega

def graph (vertices : ℕ) (original : AG) : AG where
  lo := original.lo
  hi := original.hi
  hd := original.hd
  cs := fun k => cost vertices (original.cs k)
  ok := original.ok

inductive WalkCost (g : AG) (source : ℕ) : ℕ → ℕ → ℕ → Prop
  | refl : WalkCost g source source 0 0
  | step {u v total hops arcCost : ℕ} : WalkCost g source u total hops → g.Arc u v arcCost →
      WalkCost g source v (total + arcCost) (hops + 1)

theorem WalkCost.original_reach {g : AG} {source target total hops : ℕ}
    (walk : WalkCost g source target total hops) : g.Reach source target total := by
  induction walk with
  | refl => exact AG.Reach.refl
  | step _ arc ih => exact AG.Reach.step ih arc

theorem WalkCost.perturbed_reach {g : AG} {source target total hops : ℕ}
    (walk : WalkCost g source target total hops) (vertices : ℕ) :
    (graph vertices g).Reach source target ((vertices + 1) * total + hops) := by
  induction walk with
  | refl => simpa using (AG.Reach.refl (g := graph vertices g) (s := source))
  | @step u v total hops arcCost walk arc ih =>
    obtain ⟨k, low, high, head, value, allowed⟩ := arc
    have arc' : (graph vertices g).Arc u v (cost vertices arcCost) :=
      ⟨k, low, high, head, by simp only [graph, value], allowed⟩
    have result := AG.Reach.step ih arc'
    convert result using 1
    unfold cost
    ring

theorem perturbed_reach_original {g : AG} {vertices source target total : ℕ}
    (walk : (graph vertices g).Reach source target total) :
    ∃ original hops, WalkCost g source target original hops ∧ total = (vertices + 1) * original + hops := by
  induction walk with
  | refl => exact ⟨0, 0, WalkCost.refl, by simp⟩
  | @step u v total arcCost walk arc ih =>
    obtain ⟨original, hops, history, value⟩ := ih
    obtain ⟨k, low, high, head, arcValue, allowed⟩ := arc
    refine ⟨original + g.cs k, hops + 1, WalkCost.step history ⟨k, low, high, head, rfl, allowed⟩, ?_⟩
    change cost vertices (g.cs k) = arcCost at arcValue
    rw [← arcValue, value]
    unfold cost
    ring

#print axioms original_le_of_perturbed_le
#print axioms perturbed_le_iff
#print axioms perturbed_reach_original

end BuyAtBulkTight.WordRam.HopPerturbation
