import BuyAtBulk.Model.GraphInstance
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! The exact weighted Set Cover reduction in the paper. The construction
preserves every integral budget, not merely the special gap family.
The external Dinur--Steurer complexity theorem is not assumed as an axiom
or asserted as a consequence of this purely mathematical reduction. -/
noncomputable section
namespace BuyAtBulkTight.LowerBound.SetCoverReduction
open BuyAtBulk
open scoped BigOperators

inductive Vertex (h r : ℕ) where
  | root
  | setNode (j : Fin r)
  | element (i : Fin h)
  deriving Fintype, DecidableEq

def vertexEquiv (h r : ℕ) : Vertex h r ≃ Option (Fin r ⊕ Fin h) where
  toFun v := match v with
    | .root => none
    | .setNode j => some (.inl j)
    | .element i => some (.inr i)
  invFun v := match v with
    | none => .root
    | some (.inl j) => .setNode j
    | some (.inr i) => .element i
  left_inv v := by cases v <;> rfl
  right_inv v := by cases v with
    | none => rfl
    | some v => cases v <;> rfl

theorem vertex_count (h r : ℕ) : Fintype.card (Vertex h r) = r+h+1 := by
  rw [Fintype.card_congr (vertexEquiv h r)]
  simp

variable {h r : ℕ} (incidence : Fin h → Fin r → Prop)

def Covers (C : Finset (Fin r)) : Prop := ∀ i, ∃ j ∈ C, incidence i j

def graph : SimpleGraph (Vertex h r) where
  Adj u v := match u,v with
    | .root,.setNode _ => True
    | .setNode _,.root => True
    | .setNode j,.element i => incidence i j
    | .element i,.setNode j => incidence i j
    | _,_ => False
  symm := ⟨by intro u v; cases u <;> cases v <;> simp_all⟩
  loopless := ⟨by intro v; cases v <;> simp⟩

def shortPath (i : Fin h) (j : Fin r) (hij : incidence i j) :
    (graph incidence).Path (.element i) .root :=
  ⟨.cons (show (graph incidence).Adj (.element i) (.setNode j) from hij)
    (.cons (show (graph incidence).Adj (.setNode j) .root from trivial) .nil),
    SimpleGraph.Walk.IsPath.mk' (by simp)⟩

theorem walk_hits (i : Fin h) (w : (graph incidence).Walk (.element i) .root) :
    ∃ j, incidence i j ∧ Vertex.setNode j ∈ w.support := by
  cases w with
  | cons step tail =>
    rename_i v
    cases v with
    | root => simp [graph] at step
    | element j => simp [graph] at step
    | setNode j => exact ⟨j,step,by simp⟩

variable (price : Fin r → ℚ) (hp : ∀ j, 0 ≤ price j)

abbrev graphData : GraphData where
  Vertex := Vertex h r
  vertexFintype := inferInstance
  graph := graph incidence
  resourceCount := r
  requestCount := h
  source := fun i => .element i
  target := fun _ => .root
  location := fun j => .inl (.setNode j)
  location_injective := by intro a b he; simpa using he
  location_valid := fun _ => trivial
  buying := price
  length := fun _ => 0
  demand := fun _ => 1
  buying_nonneg := hp
  length_nonneg := fun _ => le_rfl
  demand_pos := fun _ => zero_lt_one

theorem shortPath_resources (i : Fin h) (j : Fin r) (hij : incidence i j) :
    (graphData incidence price hp).pathResources ⟨i,shortPath incidence i j hij⟩ = {j} := by
  classical
  ext a
  simp [GraphData.pathResources,graphData,shortPath]

theorem routing_covers (routing : (graphData incidence price hp).toInstance.IntegralRouting) :
    Covers incidence ((graphData incidence price hp).toInstance.usedResources routing) := by
  classical
  intro i
  let D := graphData incidence price hp
  obtain ⟨w,_,huses⟩ := D.realization.path_sound i (routing.path i) (routing.allowed_path i)
  obtain ⟨j,hij,hmem⟩ := walk_hits incidence i w
  refine ⟨j,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩,hij⟩
  rw [huses]
  simpa [Instance.walkResources,GraphData.realization,D,graphData] using hmem

theorem routing_of_cover (C : Finset (Fin r)) (hC : Covers incidence C) :
    ∃ routing : (graphData incidence price hp).toInstance.IntegralRouting,
      (graphData incidence price hp).toInstance.usedResources routing ⊆ C := by
  classical
  let D := graphData incidence price hp
  choose j hj hinc using hC
  let routing : D.toInstance.IntegralRouting :=
    ⟨fun i => D.encode i (shortPath incidence i (j i) (hinc i)),fun i => D.allowed_encode i _⟩
  refine ⟨routing,?_⟩
  intro a ha
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ha
  have he : D.toInstance.uses (routing.path i) = {j i} :=
    (D.uses_encode i _).trans (shortPath_resources incidence price hp i (j i) (hinc i))
  rw [he] at hi
  exact (Finset.mem_singleton.mp hi) ▸ hj i

theorem rental_zero (routing : (graphData incidence price hp).toInstance.IntegralRouting) :
    (graphData incidence price hp).toInstance.integralRentalCost routing = 0 := by
  simp [Instance.integralRentalCost,Instance.pathLength,graphData]

theorem routing_cost (routing : (graphData incidence price hp).toInstance.IntegralRouting) :
    (graphData incidence price hp).toInstance.integralBuyingCost routing +
      (graphData incidence price hp).toInstance.integralRentalCost routing =
      ∑ j ∈ (graphData incidence price hp).toInstance.usedResources routing, price j := by
  rw [rental_zero,add_zero]
  rfl

/-- Every budget threshold is preserved in both directions. This includes
instances with no cover and arbitrary nonnegative rational set prices. -/
theorem preserves_budget (budget : ℚ) :
    (∃ C : Finset (Fin r), Covers incidence C ∧ (∑ j ∈ C, price j) ≤ budget) ↔
    ∃ routing : (graphData incidence price hp).toInstance.IntegralRouting,
      (graphData incidence price hp).toInstance.integralBuyingCost routing +
        (graphData incidence price hp).toInstance.integralRentalCost routing ≤ budget := by
  constructor
  · rintro ⟨C,hC,hcost⟩
    obtain ⟨routing,hsub⟩ := routing_of_cover incidence price hp C hC
    refine ⟨routing,?_⟩
    rw [routing_cost]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hp j)).trans hcost
  · rintro ⟨routing,hcost⟩
    refine ⟨_,routing_covers incidence price hp routing,?_⟩
    simpa only [routing_cost] using hcost

#print axioms preserves_budget
end BuyAtBulkTight.LowerBound.SetCoverReduction
