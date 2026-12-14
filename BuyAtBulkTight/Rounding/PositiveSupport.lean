import BuyAtBulkTight.Rounding.OutputModel
import BuyAtBulkTight.Rounding.RetainedInstance

/-! Restricting the input graph to edges of positive-flow input paths.
This restriction is made before rounding, so every later walk choice
has the required source support by its type. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open SimpleGraph BuyAtBulkTight.Packing
open scoped BigOperators
variable {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : I → Type}

namespace FinitePathLP
variable (lp : FinitePathLP G I P)

def positiveEdges : Set (Sym2 V) :=
  {e | ∃ i p, p ∈ lp.paths i ∧ 0 < lp.flow i p ∧ e ∈ (lp.path i p).val.edges}

def positiveVertices : Set V :=
  {v | ∃ i p, p ∈ lp.paths i ∧ 0 < lp.flow i p ∧ v ∈ (lp.path i p).val.support}

def positiveGraph : SimpleGraph V := SimpleGraph.fromEdgeSet lp.positiveEdges

theorem positiveGraph_le : lp.positiveGraph ≤ G := by
  intro v w hvw
  obtain ⟨i, p, _, _, hp⟩ := hvw.1
  exact (lp.path i p).val.edges_subset_edgeSet hp

theorem positiveGraph_edges (e : Sym2 V) :
    e ∈ lp.positiveGraph.edgeSet ↔ e ∈ lp.positiveEdges := by
  rw [positiveGraph, SimpleGraph.edgeSet_fromEdgeSet]
  constructor
  · exact fun he => he.1
  · intro he
    refine ⟨he, ?_⟩
    obtain ⟨i, p, _, _, hp⟩ := he
    exact G.not_isDiag_of_mem_edgeSet ((lp.path i p).val.edges_subset_edgeSet hp)

theorem positiveGraph_walk_vertices (i : I)
    (w : lp.positiveGraph.Walk (lp.source i) (lp.target i)) :
    ∀ v ∈ w.support, v ∈ lp.positiveVertices := by
  intro v hv
  rcases Walk.mem_support_iff_exists_mem_edges.mp hv with hv | ⟨e, he, hve⟩
  · subst v
    let ret := chooseRetention lp (1 / 2) (by norm_num) (by norm_num) i
    exact ⟨i, ret.chosen, (Finset.mem_filter.mp ret.chosen_mem).1,
      ret.flow_pos ret.chosen_mem, (lp.path i ret.chosen).val.end_mem_support⟩
  · obtain ⟨j, p, hp, hflow, hep⟩ := (lp.positiveGraph_edges e).mp (w.edges_subset_edgeSet he)
    exact ⟨j, p, hp, hflow, Walk.mem_support_of_mem_edges hep hve⟩

def positivePaths (i : I) : Finset (P i) := (lp.paths i).filter (fun p => 0 < lp.flow i p)

def transferPositivePath (i : I) (p : P i) (hp : p ∈ lp.positivePaths i) :
    lp.positiveGraph.Path (lp.source i) (lp.target i) := by
  let contain := fun e (he : e ∈ (lp.path i p).val.edges) =>
    (lp.positiveGraph_edges e).mpr
      ⟨i, p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, he⟩
  exact ⟨(lp.path i p).val.transfer lp.positiveGraph contain,
    (lp.path i p).property.transfer contain⟩

@[simp] theorem transferPositivePath_support (i : I) (p : P i) (hp : p ∈ lp.positivePaths i) :
    (lp.transferPositivePath i p hp).val.support = (lp.path i p).val.support := by
  exact Walk.support_transfer _ _

def positivePath (i : I) (p : P i) : lp.positiveGraph.Path (lp.source i) (lp.target i) := by
  classical
  exact if hp : p ∈ lp.positivePaths i then lp.transferPositivePath i p hp else
    let ret := chooseRetention lp (1 / 2) (by norm_num) (by norm_num) i
    lp.transferPositivePath i ret.chosen (by
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp ret.chosen_mem).1, ret.flow_pos ret.chosen_mem⟩)

theorem positivePath_support (i : I) (p : P i) (hp : p ∈ lp.positivePaths i) :
    (lp.positivePath i p).val.support = (lp.path i p).val.support := by
  rw [positivePath, dite_eq_left hp]
  exact lp.transferPositivePath_support i p hp

theorem positive_sum (i : I) (value : P i → ℝ) :
    (∑ p ∈ lp.positivePaths i, lp.flow i p * value p) =
      ∑ p ∈ lp.paths i, lp.flow i p * value p := by
  classical
  unfold positivePaths
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : 0 < lp.flow i p
  · simp [hp]
  · have hz : lp.flow i p = 0 := le_antisymm (le_of_not_gt hp) (lp.flow_nonneg i p)
    simp [hp, hz]

def restrictPositive : FinitePathLP lp.positiveGraph I P where
  source := lp.source
  target := lp.target
  paths := lp.positivePaths
  path := lp.positivePath
  flow := lp.flow
  buying := lp.buying
  length := lp.length
  opening := lp.opening
  buying_nonneg := lp.buying_nonneg
  length_nonneg := lp.length_nonneg
  opening_nonneg := lp.opening_nonneg
  opening_le_one := lp.opening_le_one
  flow_nonneg := lp.flow_nonneg
  unit i := by simpa using (lp.positive_sum i (fun _ => 1)).trans (by simpa using lp.unit i)
  capacity i v := by
    have hsame : resourceLoad (lp.positivePaths i) (lp.flow i)
        (fun p => (lp.positivePath i p).val.support.toFinset) v =
        resourceLoad (lp.positivePaths i) (lp.flow i)
          (fun p => (lp.path i p).val.support.toFinset) v := by
      unfold resourceLoad
      apply Finset.sum_congr rfl
      intro p hp
      dsimp only
      simp only [lp.positivePath_support i p hp]
    rw [hsame]
    exact (resourceLoad_mono (Finset.filter_subset _ _) (lp.flow i)
      (fun p => (lp.path i p).val.support.toFinset) (lp.flow_nonneg i) v).trans (lp.capacity i v)
  source_buying := lp.source_buying
  source_length := lp.source_length
  target_buying := lp.target_buying
  target_length := lp.target_length

@[simp] theorem restrictPositive_buyingBudget : lp.restrictPositive.buyingBudget = lp.buyingBudget := rfl

@[simp] theorem restrictPositive_fractionalLength (i : I) :
    lp.restrictPositive.fractionalLength i = lp.fractionalLength i := by
  change (∑ p ∈ lp.positivePaths i, lp.flow i p * walkCost lp.length (lp.positivePath i p).val) = _
  calc
    _ = ∑ p ∈ lp.positivePaths i, lp.flow i p * lp.pathLength i p := by
      apply Finset.sum_congr rfl
      intro p hp
      unfold pathLength walkCost
      simp only [lp.positivePath_support i p hp]
    _ = _ := lp.positive_sum i (lp.pathLength i)

end FinitePathLP
end BuyAtBulkTight.Rounding
