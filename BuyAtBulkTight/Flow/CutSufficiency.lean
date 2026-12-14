import BuyAtBulkTight.Flow.Maximizer

set_option autoImplicit false

/-!
Unit cut-capacity inequalities imply an actual rational unit flow.
A rational maximizer exists by the encoded finite LP. A residual path
would augment it; otherwise the residual-reachable vertices give a
saturated cut. The path update and rational bottleneck use the upstream
proved path-traversal identities and do not assume a max-flow oracle.
-/

noncomputable section
namespace BuyAtBulkTight.Flow
open BuyAtBulk.CompactFlow SimpleGraph
open scoped BigOperators

variable {V : Type} [Fintype V]
local instance flowCutDecEq : DecidableEq V := Classical.decEq _

def cutCapacity (capacity : V → V → ℚ) (S : Finset V) : ℚ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, capacity u v

namespace BoundedFlow
variable {capacity : V → V → ℚ} {source target : V}

theorem internal_sum_zero (f : BoundedFlow capacity source target) (S : Finset V) :
    (∑ u ∈ S, ∑ v ∈ S, f.amount u v) = 0 := by
  have opposite : (∑ u ∈ S, ∑ v ∈ S, f.amount u v) =
      -(∑ u ∈ S, ∑ v ∈ S, f.amount u v) := by
    calc
      _ = ∑ u ∈ S, ∑ v ∈ S, f.amount v u := Finset.sum_comm
      _ = ∑ u ∈ S, ∑ v ∈ S, -f.amount u v := by
        apply Finset.sum_congr rfl
        intro u _
        exact Finset.sum_congr rfl (fun v _ => f.antisymm v u)
      _ = _ := by simp only [Finset.sum_neg_distrib]
  linarith

theorem value_eq_cut_flow (f : BoundedFlow capacity source target) (S : Finset V)
    (source_in : source ∈ S) (target_out : target ∉ S) :
    f.value = ∑ u ∈ S, ∑ v ∈ Sᶜ, f.amount u v := by
  have balance_sum : (∑ u ∈ S, ∑ v, f.amount u v) = f.value := by
    simp_rw [f.balance]
    rw [← Finset.mul_sum]
    simp only [imbalance,Finset.sum_sub_distrib]
    simp [source_in,target_out]
  have split : (∑ u ∈ S, ∑ v, f.amount u v) =
      (∑ u ∈ S, ∑ v ∈ S, f.amount u v) + (∑ u ∈ S, ∑ v ∈ Sᶜ, f.amount u v) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    exact (Finset.sum_add_sum_compl S (fun v => f.amount u v)).symm
  rw [f.internal_sum_zero,zero_add,balance_sum] at split
  exact split

def ResidualReach (f : BoundedFlow capacity source target) (G : SimpleGraph V) (v : V) : Prop :=
  ∃ p : G.Walk source v, PositiveWalk f.residual p

theorem residualReach_source (f : BoundedFlow capacity source target) (G : SimpleGraph V) :
    f.ResidualReach G source := ⟨.nil,by simp [PositiveWalk]⟩

theorem residualReach_step (f : BoundedFlow capacity source target) (G : SimpleGraph V)
    (nonedge : ∀ u v, ¬ G.Adj u v → capacity u v = 0)
    (u v : V) (reached : f.ResidualReach G u) (positive : 0 < f.residual u v) :
    f.ResidualReach G v := by
  obtain ⟨p,hp⟩ := reached
  have adjacent : G.Adj u v := by
    by_contra missing
    exact (ne_of_gt positive) (f.residual_nonedge G nonedge u v missing)
  refine ⟨p.append adjacent.toWalk,?_⟩
  intro d member
  simp only [Walk.darts_append,Walk.darts_cons,Walk.darts_nil,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with old | rfl
  · exact hp d old
  · exact positive

theorem residualReach_path (f : BoundedFlow capacity source target) (G : SimpleGraph V)
    (reached : f.ResidualReach G target) :
    ∃ p : G.Path source target, PositiveWalk f.residual p.val := by
  classical
  obtain ⟨walk,positive⟩ := reached
  exact ⟨walk.toPath,fun d member => positive d (walk.darts_toPath_subset_darts member)⟩

def augment (f : BoundedFlow capacity source target) (G : SimpleGraph V)
    (p : G.Path source target) (delta : ℚ) (positive : 0 ≤ delta)
    (remaining : delta ≤ 1-f.value)
    (available : ∀ u v, 0 ≤ f.residual u v-delta*transportVisits p.val u v) :
    BoundedFlow capacity source target where
  amount u v := f.amount u v+delta*transportVisits p.val u v-delta*transportVisits p.val v u
  value := f.value+delta
  antisymm u v := by rw [f.antisymm u v]; ring
  capacity_bound u v := by
    have bound := available u v
    have reverse_nonnegative := mul_nonneg positive (transportVisits_nonneg p.val v u)
    dsimp only [residual] at bound
    linarith
  balance v := by
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,f.balance]
    have visits : (∑ u, transportVisits p.val v u) - (∑ u, transportVisits p.val u v) =
        imbalance source target v := by
      have incoming := visits_incoming p.val v
      have outgoing := visits_outgoing p.val v
      unfold imbalance
      linarith
    calc
      _ = f.value*imbalance source target v +
          delta*((∑ u,transportVisits p.val v u)-(∑ u,transportVisits p.val u v)) := by ring
      _ = _ := by rw [visits]; ring
  value_nonnegative := add_nonneg f.value_nonnegative positive
  value_le_one := by linarith

theorem exists_strict_augmentation (f : BoundedFlow capacity source target) (G : SimpleGraph V)
    (nonedge : ∀ u v, ¬ G.Adj u v → capacity u v = 0)
    (less : f.value < 1) (reached : f.ResidualReach G target) :
    ∃ g : BoundedFlow capacity source target, f.value < g.value := by
  obtain ⟨p,positive⟩ := f.residualReach_path G reached
  obtain ⟨delta,hdelta,remaining,available,_⟩ := path_bottleneck p f.residual positive
    f.residual_nonnegative (f.residual_nonedge G nonedge) (1-f.value) (by linarith)
  refine ⟨f.augment G p delta hdelta.le remaining available,?_⟩
  change f.value < f.value+delta
  linarith

theorem saturated_cut_of_not_reachable (f : BoundedFlow capacity source target) (G : SimpleGraph V)
    (nonedge : ∀ u v, ¬ G.Adj u v → capacity u v = 0)
    (unreached : ¬ f.ResidualReach G target) :
    ∃ S : Finset V, source ∈ S ∧ target ∉ S ∧ f.value = cutCapacity capacity S := by
  classical
  let S := Finset.univ.filter (f.ResidualReach G)
  have source_in : source ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.residualReach_source G⟩
  have target_out : target ∉ S := by simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and] using unreached
  refine ⟨S,source_in,target_out,(f.value_eq_cut_flow S source_in target_out).trans ?_⟩
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  have not_positive : ¬ 0 < f.residual u v := by
    intro positive
    have reached := f.residualReach_step G nonedge u v (Finset.mem_filter.mp hu).2 positive
    exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,reached⟩)
  have upper := le_of_not_gt not_positive
  have lower := f.capacity_bound u v
  dsimp only [residual] at upper
  linarith

end BoundedFlow

/-- The sufficient cut condition produces a rational unit flow. -/
theorem unit_flow_of_cuts (G : SimpleGraph V) (capacity : V → V → ℚ) (source target : V)
    (nonnegative : ∀ u v, 0 ≤ capacity u v) (upper : ∀ u v, capacity u v ≤ 1)
    (nonedge : ∀ u v, ¬ G.Adj u v → capacity u v = 0)
    (cuts : ∀ S : Finset V, source ∈ S → target ∉ S → 1 ≤ cutCapacity capacity S) :
    ∃ f : BoundedFlow capacity source target, f.value = 1 := by
  obtain ⟨f,maximum⟩ := exists_maximal_flow capacity source target nonnegative upper
  refine ⟨f,?_⟩
  by_contra different
  have less : f.value < 1 := lt_of_le_of_ne f.value_le_one different
  by_cases reached : f.ResidualReach G target
  · obtain ⟨g,larger⟩ := f.exists_strict_augmentation G nonedge less reached
    exact (not_lt_of_ge (maximum g)) larger
  · obtain ⟨S,source_in,target_out,equal⟩ := f.saturated_cut_of_not_reachable G nonedge reached
    have bound := cuts S source_in target_out
    rw [← equal] at bound
    exact (not_lt_of_ge bound) less

#print axioms unit_flow_of_cuts

end BuyAtBulkTight.Flow
