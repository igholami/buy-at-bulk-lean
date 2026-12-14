import BuyAtBulkTight.External.MinCostFlow.Scaling.StrongDuality
import BuyAtBulkTight.External.MinCostFlow.Scaling.FlowReduction

set_option autoImplicit false

/-!
Local application bridge, not an upstream source file. An arbitrary real
optimum of the general minimum-cost-flow instance has integral residual
potentials. Positive residual slacks are replaced by capacity one; a common
positive step proves that zero is optimal in that actual residual graph.
-/

noncomputable section
namespace BuyAtBulkTight.MCF
open MinCostFlow MinCostFlow.Scaling
open scoped BigOperators

private theorem common_positive_step {A : Type} [Fintype A] (slack : A → ℝ) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ a, 0 < slack a → delta ≤ slack a := by
  classical
  let rate : A → ℝ := fun a => if 0 < slack a then slack a else 1
  let S : Finset ℝ := insert 1 (Finset.univ.image rate)
  have nonempty : S.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨S.min' nonempty,?_,?_⟩
  · apply (Finset.lt_min'_iff S nonempty).mpr
    intro x member
    rcases Finset.mem_insert.mp member with rfl | member
    · norm_num
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp member
      dsimp only [rate]
      split_ifs with positive
      · exact positive
      · norm_num
  · intro a positive
    have bound := Finset.min'_le S (rate a)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩))
    simpa only [rate,if_pos positive] using bound

/-- Two arcs per original edge. Active forward/reverse arcs have capacity
one, preserving exactly the strict residual-capacity predicates. -/
abbrev activeResidual (I : Instance) (valid : I.IsValid) (f : Fin I.m → ℝ) : Circulation := by
  classical
  exact {
    n := I.n
    m := I.m + I.m
    tail := Fin.addCases (FlowReduction.shiftedGraph I valid).tail
      (FlowReduction.shiftedGraph I valid).head
    head := Fin.addCases (FlowReduction.shiftedGraph I valid).head
      (FlowReduction.shiftedGraph I valid).tail
    capacity := Fin.addCases (fun e => if f e < (I.edge e).upper then 1 else 0)
      (fun e => if ((I.edge e).lower : ℝ) < f e then 1 else 0)
    cost := Fin.addCases (fun e => (I.edge e).cost) (fun e => -(I.edge e).cost) }

def residualProjection (I : Instance) (g : Fin (I.m+I.m) → ℝ) (e : Fin I.m) : ℝ :=
  g (Fin.castAdd I.m e)-g (Fin.natAdd I.m e)

theorem activeResidual_incidence_forward (I : Instance) (valid : I.IsValid)
    (f : Fin I.m → ℝ) (e : Fin I.m) (v : Fin I.n) :
    (activeResidual I valid f).incidence (Fin.castAdd I.m e) v = (I.edge e).b v := by
  simp [Circulation.incidence,activeResidual,FlowReduction.shiftedGraph,Edge.b,Fin.ext_iff]

theorem activeResidual_incidence_reverse (I : Instance) (valid : I.IsValid)
    (f : Fin I.m → ℝ) (e : Fin I.m) (v : Fin I.n) :
    (activeResidual I valid f).incidence (Fin.natAdd I.m e) v = -(I.edge e).b v := by
  simp only [Circulation.incidence,activeResidual,FlowReduction.shiftedGraph,
    Fin.addCases_right,Edge.b,Fin.ext_iff]
  ring

theorem activeResidual_balance (I : Instance) (valid : I.IsValid)
    (f : Fin I.m → ℝ) (g : Fin (I.m+I.m) → ℝ) (v : Fin I.n) :
    (activeResidual I valid f).balance g v =
      ∑ e, (I.edge e).b v*residualProjection I g e := by
  unfold Circulation.balance
  change (∑ e : Fin (I.m+I.m), (activeResidual I valid f).incidence e v*g e) = _
  rw [Fin.sum_univ_add]
  simp only [activeResidual_incidence_forward,activeResidual_incidence_reverse]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold residualProjection
  ring

theorem activeResidual_objective (I : Instance) (valid : I.IsValid)
    (f : Fin I.m → ℝ) (g : Fin (I.m+I.m) → ℝ) :
    (activeResidual I valid f).objective g = I.cost (residualProjection I g) := by
  unfold Circulation.objective Instance.cost
  change (∑ e : Fin (I.m+I.m), ((activeResidual I valid f).cost e : ℝ)*g e) = _
  rw [Fin.sum_univ_add]
  simp only [activeResidual,Fin.addCases_left,Fin.addCases_right,Int.cast_neg]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold residualProjection
  ring

theorem exists_feasible_residual_step (I : Instance) (valid : I.IsValid)
    (f : Fin I.m → ℝ) (feasible : I.IsFeasible f)
    (g : Fin (I.m+I.m) → ℝ) (hg : (activeResidual I valid f).Feasible g) :
    ∃ delta : ℝ, 0 < delta ∧
      I.IsFeasible (fun e => f e+delta*residualProjection I g e) := by
  classical
  let slack : Fin (I.m+I.m) → ℝ := Fin.addCases
    (fun e => (I.edge e).upper-f e) (fun e => f e-(I.edge e).lower)
  obtain ⟨delta,positive,small⟩ := common_positive_step slack
  refine ⟨delta,positive,?_,?_⟩
  · intro v
    have balance := (activeResidual_balance I valid f g v).symm.trans (hg.1 v)
    calc
      _ = (∑ e, (I.edge e).b v*f e)+
          delta*(∑ e, (I.edge e).b v*residualProjection I g e) := by
        simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = I.d v := by rw [balance,mul_zero,add_zero,feasible.1 v]
  · intro e
    have forward := hg.2 (Fin.castAdd I.m e)
    have reverse := hg.2 (Fin.natAdd I.m e)
    simp only [activeResidual,Fin.addCases_left,Fin.addCases_right] at forward reverse
    have forward_one : g (Fin.castAdd I.m e) ≤ 1 := by
      split_ifs at forward with active <;>
        simp only [Nat.cast_one,Nat.cast_zero] at forward <;> linarith
    have reverse_one : g (Fin.natAdd I.m e) ≤ 1 := by
      split_ifs at reverse with active <;>
        simp only [Nat.cast_one,Nat.cast_zero] at reverse <;> linarith
    have forward_nonnegative := mul_nonneg positive.le forward.1
    have reverse_nonnegative := mul_nonneg positive.le reverse.1
    have forward_size := mul_le_mul_of_nonneg_left forward_one positive.le
    have reverse_size := mul_le_mul_of_nonneg_left reverse_one positive.le
    dsimp only [residualProjection]
    constructor
    · by_cases active : ((I.edge e).lower : ℝ) < f e
      · have bound := small (Fin.natAdd I.m e) (show 0 < slack (Fin.natAdd I.m e) by
          simpa only [slack,Fin.addCases_right] using sub_pos.mpr active)
        simp only [slack,Fin.addCases_right] at bound
        nlinarith only [bound,forward_nonnegative,reverse_size]
      · rw [if_neg active] at reverse
        simp only [Nat.cast_zero] at reverse
        have zero := le_antisymm reverse.2 reverse.1
        rw [zero,sub_zero]
        linarith only [(feasible.2 e).1,forward_nonnegative]
    · by_cases active : f e < (I.edge e).upper
      · have bound := small (Fin.castAdd I.m e) (show 0 < slack (Fin.castAdd I.m e) by
          simpa only [slack,Fin.addCases_left] using sub_pos.mpr active)
        simp only [slack,Fin.addCases_left] at bound
        nlinarith only [bound,reverse_nonnegative,forward_size]
      · rw [if_neg active] at forward
        simp only [Nat.cast_zero] at forward
        have zero := le_antisymm forward.2 forward.1
        rw [zero,zero_sub,mul_neg]
        linarith only [(feasible.2 e).2,reverse_nonnegative]

theorem activeResidual_zero_optimal (I : Instance) (valid : I.IsValid)
    (f : Fin I.m → ℝ) (optimal : I.IsMinCostFlow f) :
    (activeResidual I valid f).Optimal (fun _ => 0) := by
  refine ⟨(activeResidual I valid f).zero_feasible,?_⟩
  intro g feasible
  obtain ⟨delta,positive,hstep⟩ := exists_feasible_residual_step I valid f optimal.1 g feasible
  have comparison := optimal.2 _ hstep
  have cost_step : I.cost (fun e => f e+delta*residualProjection I g e) =
      I.cost f+delta*(activeResidual I valid f).objective g := by
    rw [activeResidual_objective]
    simp only [Instance.cost,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [cost_step] at comparison
  have nonnegative : 0 ≤ (activeResidual I valid f).objective g := by
    nlinarith only [comparison,positive]
  simpa only [Circulation.objective,mul_zero,Finset.sum_const_zero] using nonnegative

/-- A real optimum has integer vertex potentials, even if its edge values
are nonintegral. The strict inequalities are the exact original residual
conditions, with no rounding or positive-slack hypothesis. -/
theorem exists_optimal_real_potential_fin (I : Instance) (valid : I.IsValid)
    (f : Fin I.m → ℝ) (optimal : I.IsMinCostFlow f) :
    ∃ y : Fin I.n → ℤ,
      (∀ e, f e < (I.edge e).upper →
        y ((FlowReduction.shiftedGraph I valid).tail e) -
          y ((FlowReduction.shiftedGraph I valid).head e) ≤ (I.edge e).cost) ∧
      (∀ e, ((I.edge e).lower : ℝ) < f e →
        (I.edge e).cost ≤ y ((FlowReduction.shiftedGraph I valid).tail e) -
          y ((FlowReduction.shiftedGraph I valid).head e)) := by
  classical
  have zero_optimal : (activeResidual I valid f).Optimal (fun _ => ((0 : ℤ) : ℝ)) := by
    simpa only [Int.cast_zero] using activeResidual_zero_optimal I valid f optimal
  obtain ⟨y,forward,_⟩ := (activeResidual I valid f).exists_optimal_residual_potential
    (fun _ => 0) zero_optimal
  refine ⟨y,?_,?_⟩
  · intro e active
    have bound := forward (Fin.castAdd I.m e) (by
      simp only [activeResidual,Fin.addCases_left,if_pos active,Nat.cast_one,Int.cast_zero]
      norm_num)
    simp only [Circulation.reducedCost,Circulation.potentialDifference,activeResidual,
      Fin.addCases_left] at bound
    have comparison : (y ((FlowReduction.shiftedGraph I valid).tail e) : ℝ) -
        (y ((FlowReduction.shiftedGraph I valid).head e) : ℝ) ≤ (I.edge e).cost := by
      linarith only [bound]
    exact_mod_cast comparison
  · intro e active
    have bound := forward (Fin.natAdd I.m e) (by
      simp only [activeResidual,Fin.addCases_right,if_pos active,Nat.cast_one,Int.cast_zero]
      norm_num)
    simp only [Circulation.reducedCost,Circulation.potentialDifference,activeResidual,
      Fin.addCases_right,Int.cast_neg] at bound
    have comparison : ((I.edge e).cost : ℝ) ≤
        (y ((FlowReduction.shiftedGraph I valid).tail e) : ℝ) -
        (y ((FlowReduction.shiftedGraph I valid).head e) : ℝ) := by
      linarith only [bound]
    exact_mod_cast comparison

/-- The same potential extended by zero outside the instance vertex set.
Natural-number indexing allows direct evaluation at original edge endpoints. -/
theorem exists_optimal_real_potential (I : Instance) (valid : I.IsValid)
    (f : Fin I.m → ℝ) (optimal : I.IsMinCostFlow f) :
    ∃ y : ℕ → ℤ,
      (∀ e, f e < (I.edge e).upper →
        y (I.edge e).tail-y (I.edge e).head ≤ (I.edge e).cost) ∧
      (∀ e, ((I.edge e).lower : ℝ) < f e →
        (I.edge e).cost ≤ y (I.edge e).tail-y (I.edge e).head) := by
  classical
  obtain ⟨y,forward,reverse⟩ := exists_optimal_real_potential_fin I valid f optimal
  let extend : ℕ → ℤ := fun v => if h : v < I.n then y ⟨v,h⟩ else 0
  have tail (e : Fin I.m) : extend (I.edge e).tail =
      y ((FlowReduction.shiftedGraph I valid).tail e) := by
    have bounded : (I.edge e).tail < I.n := (valid.1 _ (List.getElem_mem e.isLt)).1
    dsimp only [extend]
    rw [dif_pos bounded]
  have head (e : Fin I.m) : extend (I.edge e).head =
      y ((FlowReduction.shiftedGraph I valid).head e) := by
    have bounded : (I.edge e).head < I.n := (valid.1 _ (List.getElem_mem e.isLt)).2
    dsimp only [extend]
    rw [dif_pos bounded]
  refine ⟨extend,?_,?_⟩
  · intro e active
    rw [tail,head]
    exact forward e active
  · intro e active
    rw [tail,head]
    exact reverse e active

#print axioms activeResidual_zero_optimal
#print axioms exists_optimal_real_potential

end BuyAtBulkTight.MCF
