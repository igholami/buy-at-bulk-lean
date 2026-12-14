import BuyAtBulkTight.Flow.CutSufficiency

set_option autoImplicit false

/-!
Positive parts of a skew-symmetric unit flow decompose into actual simple
paths. Summing the two oriented traversals of an undirected edge respects
its single capacity, so this construction incurs no factor of two.
-/

noncomputable section
namespace BuyAtBulkTight.Flow
open BuyAtBulk.CompactFlow SimpleGraph
open scoped BigOperators

variable {V : Type} [Fintype V]
local instance flowPathDecEq : DecidableEq V := Classical.decEq _
local instance flowPathDecRel (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

namespace BoundedFlow
variable {capacity : V → V → ℚ} {source target : V}

def positive (f : BoundedFlow capacity source target) (u v : V) : ℚ := max (f.amount u v) 0

theorem positive_nonnegative (f : BoundedFlow capacity source target) (u v : V) :
    0 ≤ f.positive u v := le_max_right _ _

theorem positive_difference (f : BoundedFlow capacity source target) (u v : V) :
    f.positive u v-f.positive v u = f.amount u v := by
  unfold positive
  rw [f.antisymm v u]
  by_cases nonnegative : 0 ≤ f.amount u v
  · rw [max_eq_left nonnegative,max_eq_right (by linarith)]
    ring
  · have nonpositive := le_of_not_ge nonnegative
    rw [max_eq_right nonpositive,max_eq_left (by linarith)]
    ring

theorem positive_pair_le (f : BoundedFlow capacity source target)
    (symmetric : ∀ u v, capacity u v = capacity v u) (u v : V) :
    f.positive u v+f.positive v u ≤ capacity u v := by
  unfold positive
  rw [f.antisymm v u]
  by_cases nonnegative : 0 ≤ f.amount u v
  · rw [max_eq_left nonnegative,max_eq_right (by linarith),add_zero]
    exact f.capacity_bound u v
  · have nonpositive := le_of_not_ge nonnegative
    rw [max_eq_right nonpositive,max_eq_left (by linarith),zero_add]
    have bound := f.capacity_bound v u
    rw [f.antisymm v u,← symmetric u v] at bound
    exact bound

theorem positive_balance (f : BoundedFlow capacity source target) (v : V) :
    (∑ u, f.positive v u)-(∑ u, f.positive u v) = f.value*imbalance source target v := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [f.positive_difference]
  exact f.balance v

theorem positive_nonedge (f : BoundedFlow capacity source target) (G : SimpleGraph V)
    (nonedge : ∀ u v, ¬ G.Adj u v → capacity u v = 0)
    (u v : V) (missing : ¬ G.Adj u v) : f.positive u v = 0 := by
  simp only [positive,f.amount_nonedge G nonedge u v missing,max_self]

end BoundedFlow

theorem traversals_of_mem_edge (G : SimpleGraph V) {source target : V}
    (p : G.Path source target) (u v : V) (member : s(u,v) ∈ p.val.edges) :
    1 ≤ transportVisits p.val u v+transportVisits p.val v u := by
  obtain ⟨dart,visited,equal⟩ := List.mem_map.mp member
  have one := path_transportVisits_dart p dart
  simp only [visited,ite_true] at one
  have equal' : s(dart.fst,dart.snd) = s(u,v) := equal
  rcases Sym2.eq_iff.mp equal' with ⟨first,second⟩ | ⟨first,second⟩
  · rw [first,second] at one
    rw [one]
    linarith [transportVisits_nonneg p.val v u]
  · rw [first,second] at one
    rw [one]
    linarith [transportVisits_nonneg p.val u v]

structure PathFlow (G : SimpleGraph V) (capacity : V → V → ℚ) (source target : V) where
  weight : G.Path source target → ℚ
  nonnegative : ∀ p, 0 ≤ weight p
  unit : ∑ p, weight p = 1
  capacity_bound : ∀ u v,
    (∑ p, if s(u,v) ∈ p.val.edges then weight p else 0) ≤ capacity u v

theorem pathFlow_of_unit_flow (G : SimpleGraph V) (capacity : V → V → ℚ) (source target : V)
    (symmetric : ∀ u v, capacity u v = capacity v u)
    (nonedge : ∀ u v, ¬ G.Adj u v → capacity u v = 0)
    (f : BoundedFlow capacity source target) (unit : f.value = 1) :
    Nonempty (PathFlow G capacity source target) := by
  classical
  obtain ⟨weight,nonnegative,mass,arcs,_⟩ := decompose_transport (G := G) f.positive source target 1
    (by norm_num) f.positive_nonnegative (f.positive_nonedge G nonedge)
    (fun v => by simpa only [unit,one_mul,imbalance] using f.positive_balance v)
  refine ⟨⟨weight,nonnegative,mass,?_⟩⟩
  intro u v
  calc
    (∑ p, if s(u,v) ∈ p.val.edges then weight p else 0) ≤
        ∑ p, weight p*(transportVisits p.val u v+transportVisits p.val v u) := by
      apply Finset.sum_le_sum
      intro p _
      split_ifs with member
      · have bound := mul_le_mul_of_nonneg_left (traversals_of_mem_edge G p u v member) (nonnegative p)
        simpa only [mul_one] using bound
      · exact mul_nonneg (nonnegative p)
          (add_nonneg (transportVisits_nonneg p.val u v) (transportVisits_nonneg p.val v u))
    _ = (∑ p,weight p*transportVisits p.val u v)+(∑ p,weight p*transportVisits p.val v u) := by
      simp only [mul_add,Finset.sum_add_distrib]
    _ ≤ f.positive u v+f.positive v u := add_le_add (arcs u v) (arcs v u)
    _ ≤ capacity u v := f.positive_pair_le symmetric u v

/-- Every eligible unit-cut system admits an actual unit simple-path flow. -/
theorem pathFlow_of_cuts (G : SimpleGraph V) (capacity : V → V → ℚ) (source target : V)
    (nonnegative : ∀ u v, 0 ≤ capacity u v) (upper : ∀ u v, capacity u v ≤ 1)
    (symmetric : ∀ u v, capacity u v = capacity v u)
    (nonedge : ∀ u v, ¬ G.Adj u v → capacity u v = 0)
    (cuts : ∀ S : Finset V, source ∈ S → target ∉ S → 1 ≤ cutCapacity capacity S) :
    Nonempty (PathFlow G capacity source target) := by
  obtain ⟨f,unit⟩ := unit_flow_of_cuts G capacity source target nonnegative upper nonedge cuts
  exact pathFlow_of_unit_flow G capacity source target symmetric nonedge f unit

namespace PathFlow
variable {G : SimpleGraph V} {capacity : V → V → ℚ} {source target : V}

theorem weight_le_capacity (f : PathFlow G capacity source target)
    (p : G.Path source target) (u v : V) (member : s(u,v) ∈ p.val.edges) :
    f.weight p ≤ capacity u v := by
  classical
  have single := Finset.single_le_sum (s := Finset.univ)
    (f := fun q : G.Path source target => if s(u,v) ∈ q.val.edges then f.weight q else 0)
    (fun q _ => by split_ifs; exact f.nonnegative q; exact le_rfl) (Finset.mem_univ p)
  have bound := single.trans (f.capacity_bound u v)
  simpa only [if_pos member] using bound

end PathFlow

#print axioms pathFlow_of_cuts

end BuyAtBulkTight.Flow
