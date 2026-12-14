import BuyAtBulkTight.Solver.SequentialSplitProjection

set_option autoImplicit false

/-! The extracted path flow has a genuinely optimal two-segment lift. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance splitOptDecEq : DecidableEq V := Classical.decEq _
local instance splitOptDecRel : DecidableRel G.Adj := Classical.decRel _

theorem projected_cost_le {M : ℕ} (hM : 0 < M) (x : V → ℝ) (grid : ∀ v, OnGrid M (x v))
    (buying rental : V → ℤ) (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v)
    (g : SplitArc G → ℤ) (feasible : (splitNetwork G M x buying rental s t).Feasible (fun e => (g e : ℝ)))
    (f : UnitFlow (G.Path s t)) (nodes : ∀ v, f.nodeLoad G v ≤ (projectedNode G M g v : ℝ)) :
    graphExcessCost G buying rental x f ≤ splitObjective G buying rental (fun e => (g e : ℝ))/(M : ℝ) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hpoint : ∀ v, (rental v : ℝ)*f.nodeLoad G v + (buying v : ℝ)*max (f.nodeLoad G v-x v) 0 ≤
      (rental v : ℝ)*((g (.inl (v,false)) : ℝ)/M) +
        ((rental v : ℝ)+(buying v : ℝ))*((g (.inl (v,true)) : ℝ)/M) := by
    intro v
    have hlow := (feasible.2 (.inl (v,false))).2
    change (g (.inl (v,false)) : ℝ) ≤ (openingUnits M x v : ℝ) at hlow
    rw [openingUnits_cast hM x grid v] at hlow
    have hhigh : (0 : ℝ) ≤ (g (.inl (v,true)) : ℝ) := by
      simpa only [splitNetwork,Int.cast_zero] using (feasible.2 (.inl (v,true))).1
    have hn := nodes v
    simp only [projectedNode,Rat.cast_div,Rat.cast_add,Rat.cast_intCast,Rat.cast_natCast,add_div] at hn
    exact scalar_excess_le (by exact_mod_cast ha v) (by exact_mod_cast hb v)
      (div_nonneg hhigh hm.le) ((div_le_iff₀ hm).mpr (by nlinarith [hlow])) hn
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpoint v
  apply hs.trans_eq
  rw [splitObjective_eq,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem optimal_grid_path_lift {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) (path : G.Path s t) :
    ∃ f : UnitFlow (G.Path s t), (∀ p, OnGrid M (f.mass p)) ∧
      (Finset.univ.filter fun p => f.mass p ≠ 0).card ≤ Fintype.card G.Dart+1 ∧
      (splitNetwork G M x buying rental s t).Optimal (liftedFlow G M x f) := by
  obtain ⟨g, optimal⟩ := splitNetwork_integral_optimum G hM x hx grid buying rental path
  obtain ⟨f,ongrid,sparse,nodes⟩ := projected_grid_unit_paths G hM x buying rental g optimal.1
  refine ⟨f,ongrid,sparse,liftedFlow_feasible G hM x hx grid buying rental f,?_⟩
  intro other hother
  have hcost := projected_cost_le G hM x grid buying rental hb ha g optimal.1 f nodes
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hscaled := (le_div_iff₀ hm).mp hcost
  rw [splitNetwork_objective,liftedFlow_objective]
  have hbest := optimal.2 other hother
  rw [splitNetwork_objective] at hbest
  exact (by nlinarith [hscaled] : (M : ℝ)*graphExcessCost G buying rental x f ≤
    splitObjective G buying rental (fun e => (g e : ℝ))).trans hbest

theorem optimal_path_lift {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) (path : G.Path s t) :
    ∃ f : UnitFlow (G.Path s t), (∀ p, ∃ q : ℚ, f.mass p = q) ∧
      (splitNetwork G M x buying rental s t).Optimal (liftedFlow G M x f) := by
  obtain ⟨f,ongrid,_,optimal⟩ := optimal_grid_path_lift G hM x hx grid buying rental hb ha path
  refine ⟨f,?_,optimal⟩
  intro p
  obtain ⟨k,equal⟩ := ongrid p
  exact ⟨(k : ℚ)/M,by simpa only [Rat.cast_div,Rat.cast_natCast] using equal⟩

end BuyAtBulkTight.Solver.Sequential
