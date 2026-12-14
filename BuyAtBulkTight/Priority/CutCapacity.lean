import BuyAtBulkTight.Priority.ForestCuts
import BuyAtBulkTight.Flow.PathFlow

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Exact transport between original edge resources and eligible graph capacities. -/

noncomputable section
namespace BuyAtBulkTight.Priority
open BuyAtBulk SimpleGraph
open scoped BigOperators

local instance cutCapacityDecEq (D : GraphData) : DecidableEq D.Vertex := Classical.decEq _

def eligibleCapacity (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) (d : ℕ) (u v : D.Vertex) : ℚ := by
  classical
  exact ∑ a, if D.location a = Sum.inr s(u,v) ∧ release a ≤ d then opening a else 0

theorem eligibleCapacity_resource (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) (d : ℕ) (u v : D.Vertex) (a : Fin D.resourceCount)
    (location : D.location a = Sum.inr s(u,v)) :
    eligibleCapacity D release opening d u v = if release a ≤ d then opening a else 0 := by
  classical
  unfold eligibleCapacity
  rw [Finset.sum_eq_single a]
  · simp only [location,true_and]
  · intro b _ different
    have missing : D.location b ≠ Sum.inr s(u,v) := by
      intro equal
      exact different (D.location_injective (equal.trans location.symm))
    simp only [missing,false_and,ite_false]
  · simp

theorem eligibleCapacity_missing (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) (d : ℕ) (u v : D.Vertex)
    (missing : ¬ ∃ a, D.location a = Sum.inr s(u,v)) :
    eligibleCapacity D release opening d u v = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro a _
  have no : D.location a ≠ Sum.inr s(u,v) := fun h => missing ⟨a,h⟩
  simp only [no,false_and,ite_false]

theorem eligibleCapacity_nonnegative (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) (nonnegative : ∀ a, 0 ≤ opening a)
    (d : ℕ) (u v : D.Vertex) : 0 ≤ eligibleCapacity D release opening d u v := by
  classical
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact nonnegative a
  · exact le_rfl

theorem eligibleCapacity_le_one (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) (upper : ∀ a, opening a ≤ 1)
    (d : ℕ) (u v : D.Vertex) : eligibleCapacity D release opening d u v ≤ 1 := by
  classical
  by_cases exists_resource : ∃ a, D.location a = Sum.inr s(u,v)
  · obtain ⟨a,location⟩ := exists_resource
    rw [eligibleCapacity_resource D release opening d u v a location]
    split_ifs
    · exact upper a
    · norm_num
  · rw [eligibleCapacity_missing D release opening d u v exists_resource]
    norm_num

theorem eligibleCapacity_symmetric (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) (d : ℕ) (u v : D.Vertex) :
    eligibleCapacity D release opening d u v = eligibleCapacity D release opening d v u := by
  unfold eligibleCapacity
  rw [Sym2.eq_swap (a := u) (b := v)]

theorem eligibleCapacity_nonedge (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) (d : ℕ) (u v : D.Vertex) (missing : ¬ D.graph.Adj u v) :
    eligibleCapacity D release opening d u v = 0 := by
  apply eligibleCapacity_missing
  rintro ⟨a,location⟩
  have valid := D.location_valid a
  rw [location] at valid
  exact missing valid

private theorem cut_pair_unique {V : Type*} (S : Set V) {u v x y : V}
    (u_in : u ∈ S) (v_out : v ∉ S) (x_in : x ∈ S) (y_out : y ∉ S)
    (same : s(u,v) = s(x,y)) : u = x ∧ v = y := by
  rcases Sym2.eq_iff.mp same with direct | ⟨rfl,rfl⟩
  · exact direct
  · exact False.elim (v_out x_in)

private theorem one_resource_cut_sum (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) (d : ℕ) (S : Finset D.Vertex) (a : Fin D.resourceCount) :
    (∑ u ∈ S, ∑ v ∈ Sᶜ,
      if D.location a = Sum.inr s(u,v) ∧ release a ≤ d then opening a else 0) =
      if a ∈ Forest.cutResources D release d (S : Set D.Vertex) then opening a else 0 := by
  classical
  by_cases member : a ∈ Forest.cutResources D release d (S : Set D.Vertex)
  · rw [if_pos member]
    simp only [Forest.cutResources,Finset.mem_filter,Finset.mem_univ,true_and] at member
    obtain ⟨released,u,v,u_in,v_out,location⟩ := member
    have only : ∀ x ∈ S, ∀ y ∈ Sᶜ, D.location a = Sum.inr s(x,y) → x = u ∧ y = v := by
      intro x x_in y y_out equal
      exact cut_pair_unique (S : Set D.Vertex) x_in (Finset.mem_compl.mp y_out) u_in v_out
        (Sum.inr.inj (equal.symm.trans location))
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp only [location,true_and,released,ite_true]
      · intro y y_out different
        have no : D.location a ≠ Sum.inr s(u,y) := fun h => different
          (only u u_in y y_out h).2
        simp only [no,false_and,ite_false]
      · intro absent
        exact False.elim (absent (Finset.mem_compl.mpr v_out))
    · intro x x_in different
      apply Finset.sum_eq_zero
      intro y y_out
      have no : D.location a ≠ Sum.inr s(x,y) := fun h => different
        (only x x_in y y_out h).1
      simp only [no,false_and,ite_false]
    · exact fun absent => False.elim (absent u_in)
  · rw [if_neg member]
    apply Finset.sum_eq_zero
    intro u u_in
    apply Finset.sum_eq_zero
    intro v v_out
    have no : ¬ (D.location a = Sum.inr s(u,v) ∧ release a ≤ d) := by
      rintro ⟨location,released⟩
      apply member
      simp only [Forest.cutResources,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨released,u,v,u_in,Finset.mem_compl.mp v_out,location⟩
    simp only [no,ite_false]

/-- No factor of two occurs: every undirected crossing resource has
exactly one orientation from S to its complement. -/
theorem eligibleCapacity_cut (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) (d : ℕ) (S : Finset D.Vertex) :
    Flow.cutCapacity (eligibleCapacity D release opening d) S =
      ∑ a ∈ Forest.cutResources D release d (S : Set D.Vertex), opening a := by
  classical
  unfold Flow.cutCapacity eligibleCapacity
  calc
    _ = ∑ u ∈ S, ∑ a, ∑ v ∈ Sᶜ,
        if D.location a = Sum.inr s(u,v) ∧ release a ≤ d then opening a else 0 :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ a, ∑ u ∈ S, ∑ v ∈ Sᶜ,
        if D.location a = Sum.inr s(u,v) ∧ release a ≤ d then opening a else 0 := Finset.sum_comm
    _ = ∑ a, if a ∈ Forest.cutResources D release d (S : Set D.Vertex) then opening a else 0 :=
      Finset.sum_congr rfl (fun a _ => one_resource_cut_sum D release opening d S a)
    _ = _ := by simp

theorem commodity_path_flow_of_cuts (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (opening : Fin D.resourceCount → ℚ)
    (cuts : EdgeCutFeasible D release deadline opening) (i : Fin D.requestCount) :
    Nonempty (Flow.PathFlow D.graph (eligibleCapacity D release opening (deadline i))
      (D.source i) (D.target i)) := by
  apply Flow.pathFlow_of_cuts D.graph _ (D.source i) (D.target i)
  · exact eligibleCapacity_nonnegative D release opening (fun a => (cuts.1 a).1) (deadline i)
  · exact eligibleCapacity_le_one D release opening (fun a => (cuts.1 a).2) (deadline i)
  · exact eligibleCapacity_symmetric D release opening (deadline i)
  · exact eligibleCapacity_nonedge D release opening (deadline i)
  · intro S source_in target_out
    rw [eligibleCapacity_cut]
    exact cuts.2 i (S : Set D.Vertex) source_in target_out

#print axioms commodity_path_flow_of_cuts

end BuyAtBulkTight.Priority
