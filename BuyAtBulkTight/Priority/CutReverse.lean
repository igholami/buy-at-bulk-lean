import BuyAtBulkTight.Priority.CutCapacity
import BuyAtBulk.Model.FiniteFlowTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
Eligible edge-cut variables produce the complete original simple-path LP.
Each commodity is constructed by rational maximum flow and decomposition;
its typed paths are pushed into the original graph's tagged path index.
Opening variables are preserved exactly. No path-flow existence premise
or external max-flow axiom is used.
-/

noncomputable section
namespace BuyAtBulkTight.Priority
open BuyAtBulk SimpleGraph
open scoped BigOperators

local instance cutReverseDecEq (D : GraphData) : DecidableEq D.Vertex := Classical.decEq _
local instance cutReverseDecRel (D : GraphData) : DecidableRel D.graph.Adj := Classical.decRel _

private theorem positive_source_of_push {P Q : Type} [Fintype P] [Fintype Q]
    (map : P → Q) (flow : P → ℚ) (q : Q) (positive : 0 < FiniteFlow.push map flow q) :
    ∃ p, map p = q ∧ 0 < flow p := by
  classical
  by_contra absent
  have nonpositive : ∀ p : P, (if map p = q then flow p else 0) ≤ 0 := by
    intro p
    by_cases same : map p = q
    · rw [if_pos same]
      exact le_of_not_gt (fun h => absent ⟨p,same,h⟩)
    · rw [if_neg same]
  have bound : FiniteFlow.push map flow q ≤ 0 := Finset.sum_nonpos (fun p _ => nonpositive p)
  exact (not_lt_of_ge bound) positive

def commodityFlow (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (opening : Fin D.resourceCount → ℚ)
    (cuts : EdgeCutFeasible D release deadline opening) (i : Fin D.requestCount) :
    Flow.PathFlow D.graph (eligibleCapacity D release opening (deadline i)) (D.source i) (D.target i) :=
  Classical.choice (commodity_path_flow_of_cuts D release deadline opening cuts i)

def cutPathSolution (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (opening : Fin D.resourceCount → ℚ)
    (cuts : EdgeCutFeasible D release deadline opening) : D.toInstance.FractionalSolution where
  opening := opening
  flow i := FiniteFlow.push (D.encode i) (commodityFlow D release deadline opening cuts i).weight

theorem cutPathSolution_weighted (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (opening : Fin D.resourceCount → ℚ)
    (cuts : EdgeCutFeasible D release deadline opening) (i : Fin D.requestCount)
    (weight : Fin D.toInstance.pathCount → ℚ) :
    (∑ p, weight p*(cutPathSolution D release deadline opening cuts).flow i p) =
      ∑ p : D.graph.Path (D.source i) (D.target i),
        weight (D.encode i p)*(commodityFlow D release deadline opening cuts i).weight p :=
  FiniteFlow.weighted_push _ _ _

theorem cutPathSolution_nonnegative (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (opening : Fin D.resourceCount → ℚ)
    (cuts : EdgeCutFeasible D release deadline opening) (i : Fin D.requestCount)
    (p : Fin D.toInstance.pathCount) : 0 ≤ (cutPathSolution D release deadline opening cuts).flow i p := by
  classical
  apply Finset.sum_nonneg
  intro q _
  split_ifs
  · exact (commodityFlow D release deadline opening cuts i).nonnegative q
  · exact le_rfl

theorem cutPathSolution_unit (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (opening : Fin D.resourceCount → ℚ)
    (cuts : EdgeCutFeasible D release deadline opening) (i : Fin D.requestCount) :
    (∑ p, (cutPathSolution D release deadline opening cuts).flow i p) = 1 := by
  have equal := cutPathSolution_weighted D release deadline opening cuts i (fun _ => 1)
  simp only [one_mul] at equal
  exact equal.trans (commodityFlow D release deadline opening cuts i).unit

theorem cutPathSolution_forbidden (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (opening : Fin D.resourceCount → ℚ)
    (cuts : EdgeCutFeasible D release deadline opening) (i : Fin D.requestCount)
    (p : Fin D.toInstance.pathCount) (forbidden : D.toInstance.allowed i p = false) :
    (cutPathSolution D release deadline opening cuts).flow i p = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro q _
  by_cases same : D.encode i q = p
  · rw [← same,D.allowed_encode] at forbidden
    cases forbidden
  · simp only [same,ite_false]

theorem cutPathSolution_resourceFlow (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (opening : Fin D.resourceCount → ℚ)
    (cuts : EdgeCutFeasible D release deadline opening) (i : Fin D.requestCount)
    (a : Fin D.resourceCount) :
    D.toInstance.resourceFlow (cutPathSolution D release deadline opening cuts) i a =
      ∑ p : D.graph.Path (D.source i) (D.target i),
        if a ∈ D.pathResources ⟨i,p⟩ then (commodityFlow D release deadline opening cuts i).weight p else 0 := by
  classical
  have equal := cutPathSolution_weighted D release deadline opening cuts i
    (fun p => if a ∈ D.toInstance.uses p then 1 else 0)
  simpa only [Instance.resourceFlow,ite_mul,one_mul,zero_mul,GraphData.uses_encode,
    GraphData.decode_encode] using equal

theorem cutPathSolution_capacity (D : GraphData)
    (edge_only : ∀ a, ∃ e, D.location a = Sum.inr e)
    (release : Fin D.resourceCount → ℕ) (deadline : Fin D.requestCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) (cuts : EdgeCutFeasible D release deadline opening)
    (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    D.toInstance.resourceFlow (cutPathSolution D release deadline opening cuts) i a ≤ opening a := by
  classical
  obtain ⟨e,location⟩ := edge_only a
  refine Sym2.inductionOn e (fun u v location => ?_) location
  rw [cutPathSolution_resourceFlow]
  calc
    _ ≤ eligibleCapacity D release opening (deadline i) u v := by
      simpa only [GraphData.pathResources,Finset.mem_filter,Finset.mem_univ,true_and,location]
        using (commodityFlow D release deadline opening cuts i).capacity_bound u v
    _ = (if release a ≤ deadline i then opening a else 0) :=
      eligibleCapacity_resource D release opening (deadline i) u v a location
    _ ≤ opening a := by
      split_ifs
      · exact le_rfl
      · exact (cuts.1 a).1

theorem cutPathSolution_feasible (D : GraphData)
    (edge_only : ∀ a, ∃ e, D.location a = Sum.inr e)
    (release : Fin D.resourceCount → ℕ) (deadline : Fin D.requestCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) (cuts : EdgeCutFeasible D release deadline opening) :
    D.toInstance.Feasible (cutPathSolution D release deadline opening cuts) :=
  ⟨cuts.1,cutPathSolution_nonnegative D release deadline opening cuts,
    cutPathSolution_forbidden D release deadline opening cuts,
    cutPathSolution_unit D release deadline opening cuts,
    cutPathSolution_capacity D edge_only release deadline opening cuts⟩

theorem commodityFlow_eligible (D : GraphData)
    (edge_only : ∀ a, ∃ e, D.location a = Sum.inr e)
    (release : Fin D.resourceCount → ℕ) (deadline : Fin D.requestCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) (cuts : EdgeCutFeasible D release deadline opening)
    (i : Fin D.requestCount) (p : D.graph.Path (D.source i) (D.target i))
    (positive : 0 < (commodityFlow D release deadline opening cuts i).weight p) :
    Eligible D release deadline i (D.encode i p) := by
  classical
  intro a member
  rw [D.uses_encode] at member
  obtain ⟨e,location⟩ := edge_only a
  refine Sym2.inductionOn e (fun u v location => ?_) location
  have edge : s(u,v) ∈ p.val.edges := by
    simpa only [GraphData.pathResources,Finset.mem_filter,Finset.mem_univ,true_and,location] using member
  have capacity_positive := positive.trans_le
    ((commodityFlow D release deadline opening cuts i).weight_le_capacity p u v edge)
  rw [eligibleCapacity_resource D release opening (deadline i) u v a location] at capacity_positive
  by_contra late
  rw [if_neg late] at capacity_positive
  exact (lt_irrefl 0) capacity_positive

theorem cutPathSolution_eligible (D : GraphData)
    (edge_only : ∀ a, ∃ e, D.location a = Sum.inr e)
    (release : Fin D.resourceCount → ℕ) (deadline : Fin D.requestCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) (cuts : EdgeCutFeasible D release deadline opening) :
    FractionalEligible D release deadline (cutPathSolution D release deadline opening cuts) := by
  classical
  intro i p positive
  obtain ⟨q,same,positive_term⟩ := positive_source_of_push (D.encode i)
    (commodityFlow D release deadline opening cuts i).weight p positive
  rw [← same]
  exact commodityFlow_eligible D edge_only release deadline opening cuts i q positive_term

/-- Exact reverse direction for the original eligible edge path LP. -/
theorem edge_cut_lp_implies_path_lp (D : GraphData)
    (edge_only : ∀ a, ∃ e, D.location a = Sum.inr e)
    (release : Fin D.resourceCount → ℕ) (deadline : Fin D.requestCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) (cuts : EdgeCutFeasible D release deadline opening) :
    ∃ f : D.toInstance.FractionalSolution, D.toInstance.Feasible f ∧
      f.opening = opening ∧ FractionalEligible D release deadline f :=
  ⟨cutPathSolution D release deadline opening cuts,
    cutPathSolution_feasible D edge_only release deadline opening cuts,rfl,
    cutPathSolution_eligible D edge_only release deadline opening cuts⟩

/-- The two eligible edge-LP formulations have exactly the same opening
vectors, and hence the same buying objective, when every original graph
edge is represented by a resource. -/
theorem edge_cut_lp_iff_path_lp (D : GraphData)
    (edge_only : ∀ a, ∃ e, D.location a = Sum.inr e)
    (represented : ∀ e ∈ D.graph.edgeSet, ∃ a, D.location a = Sum.inr e)
    (release : Fin D.resourceCount → ℕ) (deadline : Fin D.requestCount → ℕ)
    (opening : Fin D.resourceCount → ℚ) :
    EdgeCutFeasible D release deadline opening ↔
      ∃ f : D.toInstance.FractionalSolution, D.toInstance.Feasible f ∧
        f.opening = opening ∧ FractionalEligible D release deadline f := by
  constructor
  · exact edge_cut_lp_implies_path_lp D edge_only release deadline opening
  · rintro ⟨f,feasible,same,eligible⟩
    rw [← same]
    exact path_lp_implies_edge_cut_lp D represented release deadline f feasible eligible

#print axioms edge_cut_lp_implies_path_lp
#print axioms edge_cut_lp_iff_path_lp

end BuyAtBulkTight.Priority
