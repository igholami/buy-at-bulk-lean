import BuyAtBulkTight.Spanner.OrdinaryStops
import BuyAtBulkTight.Spanner.BottleneckMetric

set_option autoImplicit false

/-!
# Finite affordable plans extracted from actual tree paths

Stops are constructed by induction on remaining path length. Ordinary
activities increase strictly, all stops belong to the given path, and every
shortcut from an earlier origin is affordable at the current activity.
-/

namespace BuyAtBulkTight.Spanner
open SimpleGraph
variable {V C : Type*} {G : SimpleGraph V}

structure TreeStopPlan (hG : G.IsTree) (price : V → ℝ) (cluster : V → C)
    (activity : C → ℝ) (ordinary : C → Prop) {s t : V} (q : G.Walk s t) where
  steps : ℕ
  positive : 0 < steps
  position : ℕ → V
  first : position 0 = s
  exit : position steps = t ∨ ¬ ordinary (cluster (position steps))
  ordinary_stop : ∀ i < steps, ordinary (cluster (position i))
  increasing : ∀ i j, i < j → j < steps →
    activity (cluster (position i)) < activity (cluster (position j))
  next_high : ∀ i, i+1 < steps → activity (cluster (position i)) < price (position (i+1))
  exit_high : position steps = t ∨
    activity (cluster (position (steps-1))) < price (position steps)
  affordable : ∀ i < steps,
    walkBottleneck price (uniqueTreePath hG (position i) (position (i+1))) ≤
      activity (cluster (position i))
  supported : ∀ i ≤ steps, position i ∈ q.support

namespace TreeStopPlan
variable {hG : G.IsTree} {price : V → ℝ} {cluster : V → C}
  {activity : C → ℝ} {ordinary : C → Prop} {s t : V} {q : G.Walk s t}

def oneStep (z : V) (hs : ordinary (cluster s)) (hz : z ∈ q.support)
    (hexit : z = t ∨ ¬ ordinary (cluster z))
    (hhigh : z = t ∨ activity (cluster s) < price z)
    (hcheap : walkBottleneck price (uniqueTreePath hG s z) ≤ activity (cluster s)) :
    TreeStopPlan hG price cluster activity ordinary q where
  steps := 1
  positive := by omega
  position := fun i => if i = 0 then s else z
  first := by simp
  exit := by simpa using hexit
  ordinary_stop := by
    intro i hi
    have he : i = 0 := by omega
    subst i
    simpa using hs
  increasing := by intro i j hij hj; omega
  next_high := by intro i hi; omega
  exit_high := by simpa using hhigh
  affordable := by
    intro i hi
    have he : i = 0 := by omega
    subst i
    simpa using hcheap
  supported := by
    intro i hi
    by_cases h : i = 0
    · simp [h]
    · simpa [h] using hz

def prependPosition (s : V) (tail : ℕ → V) : ℕ → V
  | 0 => s
  | i+1 => tail i

def prepend {z : V} (pre : G.Walk s z) (post : G.Walk z t)
    (hsplit : q = pre.append post) (hs : ordinary (cluster s))
    (hinc : activity (cluster s) < activity (cluster z))
    (hprice : activity (cluster s) < price z)
    (hcheap : walkBottleneck price pre ≤ activity (cluster s))
    (tail : TreeStopPlan hG price cluster activity ordinary post) :
    TreeStopPlan hG price cluster activity ordinary q where
  steps := tail.steps+1
  positive := by omega
  position := prependPosition s tail.position
  first := rfl
  exit := by simpa only [prependPosition] using tail.exit
  ordinary_stop := by
    intro i hi
    cases i with
    | zero => exact hs
    | succ i => exact tail.ordinary_stop i (by omega)
  increasing := by
    intro i j hij hj
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        change activity (cluster s) < activity (cluster (tail.position j))
        cases j with
        | zero => simpa only [tail.first] using hinc
        | succ j =>
          have hh := tail.increasing 0 (j+1) (by omega) (by omega)
          rw [tail.first] at hh
          exact hinc.trans hh
      | succ i => exact tail.increasing i j (by omega) (by omega)
  next_high := by
    intro i hi
    cases i with
    | zero => simpa only [prependPosition, tail.first] using hprice
    | succ i => exact tail.next_high i (by omega)
  exit_high := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt tail.positive)
    simpa only [hk, Nat.succ_sub_one, prependPosition] using tail.exit_high
  affordable := by
    intro i hi
    cases i with
    | zero =>
      change walkBottleneck price (uniqueTreePath hG s (tail.position 0)) ≤ _
      rw [tail.first]
      exact (uniqueTreePath_bottleneck_le hG price pre).trans hcheap
    | succ i => exact tail.affordable i (by omega)
  supported := by
    intro i hi
    cases i with
    | zero => exact q.start_mem_support
    | succ i =>
      change tail.position i ∈ q.support
      rw [hsplit, Walk.mem_support_append_iff]
      exact Or.inr (tail.supported i (by omega))

theorem spoke (plan : TreeStopPlan hG price cluster activity ordinary q)
    (i j : ℕ) (hij : i ≤ j) (hj : j < plan.steps) :
    walkBottleneck price (uniqueTreePath hG (plan.position i) (plan.position (j+1))) ≤
      activity (cluster (plan.position j)) := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i
    exact plan.affordable 0 hj
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      exact plan.affordable (j+1) hj
    · have hi : i ≤ j := by omega
      have hprev := ih hi (by omega)
      have hact := plan.increasing j (j+1) (by omega) hj
      exact (treeBottleneck_triangle hG price (plan.position i)
        (plan.position (j+1)) (plan.position (j+1+1))).trans
        (max_le (hprev.trans hact.le) (plan.affordable (j+1) hj))

end TreeStopPlan

theorem treeStopPlan_exists (hG : G.IsTree) (price : V → ℝ) (cluster : V → C)
    (activity : C → ℝ) (ordinary : C → Prop)
    (hactivity : ∀ c, 0 ≤ activity c)
    (hlow : ∀ v, ordinary (cluster v) → price v ≤ activity (cluster v))
    {s t : V} (q : G.Walk s t) (hq : q.IsPath) (hs : ordinary (cluster s)) :
    Nonempty (TreeStopPlan hG price cluster activity ordinary q) := by
  generalize hn : q.length = n
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    obtain hcheap | ⟨z,pre,post,hsplit,hpre,hz,hdiff,hnt,hshort,hp,hpost,hinc⟩ :=
      ordinary_step_or_exit price cluster activity ordinary hactivity hlow q hq hs
    · exact ⟨TreeStopPlan.oneStep t hs q.end_mem_support (Or.inl rfl) (Or.inl rfl)
        ((uniqueTreePath_bottleneck_le hG price q).trans hcheap)⟩
    · by_cases hzord : ordinary (cluster z)
      · have hnshort : post.length < n := by omega
        obtain ⟨tail⟩ := ih post.length hnshort post hpost hzord rfl
        exact ⟨TreeStopPlan.prepend pre post hsplit hs (hinc hzord) hz hpre tail⟩
      · have hmem : z ∈ q.support := by
          rw [hsplit, Walk.mem_support_append_iff]
          exact Or.inl pre.end_mem_support
        exact ⟨TreeStopPlan.oneStep z hs hmem (Or.inr hzord) (Or.inr hz)
          ((uniqueTreePath_bottleneck_le hG price pre).trans hpre)⟩

end BuyAtBulkTight.Spanner
