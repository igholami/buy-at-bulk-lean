import BuyAtBulkTight.Priority.ForestTheorems

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
The path-to-cut direction of the priority edge LP equivalence. This is
proved for the original graph, with all graph edges represented by
resources. The converse requires an actual capacitated max-flow theorem
and conversion of its rational flow into the complete simple-path LP;
no converse or max-flow premise is postulated here.
-/

noncomputable section
namespace BuyAtBulkTight.Priority.Forest
open BuyAtBulk SimpleGraph
open scoped BigOperators

def cutResources (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (d : ℕ) (S : Set D.Vertex) : Finset (Fin D.resourceCount) := by
  classical
  exact Finset.univ.filter fun a => release a ≤ d ∧
    ∃ u v, u ∈ S ∧ v ∉ S ∧ D.location a = Sum.inr s(u,v)

theorem path_crosses_eligible_cut (D : GraphData)
    (represented : ∀ e ∈ D.graph.edgeSet, ∃ a, D.location a = Sum.inr e)
    (release : Fin D.resourceCount → ℕ) (deadline : Fin D.requestCount → ℕ)
    (i : Fin D.requestCount) (p : Fin D.toInstance.pathCount)
    (allowed : D.toInstance.allowed i p = true)
    (eligible : Eligible D release deadline i p)
    (S : Set D.Vertex) (source : D.source i ∈ S) (target : D.target i ∉ S) :
    ∃ a ∈ cutResources D release (deadline i) S, a ∈ D.toInstance.uses p := by
  classical
  have same : (D.decode p).1 = i := by
    simpa only [GraphData.toInstance,decide_eq_true_eq] using allowed
  let q := taggedPathAt D (D.decode p) i same
  obtain ⟨dart,member,left,right⟩ := q.val.exists_boundary_dart S source target
  have edge : dart.edge ∈ q.val.edges := List.mem_map.mpr ⟨dart,member,rfl⟩
  obtain ⟨a,location⟩ := represented dart.edge (q.val.edges_subset_edgeSet edge)
  have used : a ∈ D.toInstance.uses p := by
    change a ∈ D.pathResources (D.decode p)
    apply resource_of_edge D (D.decode p) a dart.edge
      (taggedPathAt_edges D (D.decode p) i same ▸ edge)
    simp only [Touches,location]
  refine ⟨a,?_,used⟩
  simp only [cutResources,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨eligible a used,dart.fst,dart.snd,left,right,location⟩

/-- Every eligible unit path flow satisfies every eligible edge-cut
constraint, with the same opening variables and objective coefficients. -/
theorem fractional_eligible_cut (D : GraphData)
    (represented : ∀ e ∈ D.graph.edgeSet, ∃ a, D.location a = Sum.inr e)
    (release : Fin D.resourceCount → ℕ) (deadline : Fin D.requestCount → ℕ)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (eligible : FractionalEligible D release deadline f)
    (i : Fin D.requestCount) (S : Set D.Vertex)
    (source : D.source i ∈ S) (target : D.target i ∉ S) :
    1 ≤ ∑ a ∈ cutResources D release (deadline i) S, f.opening a := by
  classical
  let C := cutResources D release (deadline i) S
  calc
    1 = ∑ p, f.flow i p := (hf.2.2.2.1 i).symm
    _ ≤ ∑ p, ∑ a ∈ C, if a ∈ D.toInstance.uses p then f.flow i p else 0 := by
      apply Finset.sum_le_sum
      intro p _
      by_cases positive : 0 < f.flow i p
      · have allowed : D.toInstance.allowed i p = true := by
          cases value : D.toInstance.allowed i p with
          | false => exact False.elim ((ne_of_gt positive) (hf.2.2.1 i p value))
          | true => rfl
        obtain ⟨a,member,used⟩ := path_crosses_eligible_cut D represented release deadline
          i p allowed (eligible i p positive) S source target
        have member' : a ∈ C := member
        have nonnegative : ∀ b ∈ C,
            (0:ℚ) ≤ if b ∈ D.toInstance.uses p then f.flow i p else 0 := by
          intro b _
          split_ifs
          · exact le_of_lt positive
          · exact le_rfl
        have bound := Finset.single_le_sum (s := C)
          (f := fun b => if b ∈ D.toInstance.uses p then f.flow i p else 0)
          nonnegative member'
        simpa only [if_pos used] using bound
      · have zero : f.flow i p = 0 := le_antisymm (le_of_not_gt positive) (hf.2.1 i p)
        simp only [zero,ite_self,Finset.sum_const_zero,le_refl]
    _ = ∑ a ∈ C, D.toInstance.resourceFlow f i a := by
      unfold Instance.resourceFlow
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun a _ => hf.2.2.2.2 i a)

end BuyAtBulkTight.Priority.Forest

namespace BuyAtBulkTight.Priority
open BuyAtBulk
open scoped BigOperators

def EdgeCutFeasible (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (opening : Fin D.resourceCount → ℚ) : Prop :=
  (∀ a, 0 ≤ opening a ∧ opening a ≤ 1) ∧
  ∀ i (S : Set D.Vertex), D.source i ∈ S → D.target i ∉ S →
    1 ≤ ∑ a ∈ Forest.cutResources D release (deadline i) S, opening a

theorem path_lp_implies_edge_cut_lp (D : GraphData)
    (represented : ∀ e ∈ D.graph.edgeSet, ∃ a, D.location a = Sum.inr e)
    (release : Fin D.resourceCount → ℕ) (deadline : Fin D.requestCount → ℕ)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)
    (eligible : FractionalEligible D release deadline f) :
    EdgeCutFeasible D release deadline f.opening :=
  ⟨hf.1,Forest.fractional_eligible_cut D represented release deadline f hf eligible⟩

#print axioms path_lp_implies_edge_cut_lp

end BuyAtBulkTight.Priority
