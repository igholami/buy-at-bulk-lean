import BuyAtBulkTight.Solver.SequentialSplitNetwork
import BuyAtBulkTight.Solver.SequentialGridDecomposition

set_option autoImplicit false

/-! Rational original-graph transport and actual simple-path extraction from
the integral split-network solution. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance splitProjectDecEq : DecidableEq V := Classical.decEq _
local instance splitProjectDecRel : DecidableRel G.Adj := Classical.decRel _

theorem projected_incoming {M : ℕ} (hM : 0 < M) (x : V → ℝ) (buying rental : V → ℤ)
    (g : SplitArc G → ℤ) (feasible : (splitNetwork G M x buying rental s t).Feasible (fun e => (g e : ℝ)))
    (v : V) : projectedNode G M g v = (∑ u, projectedTransport G M g u v) + if s=v then 1 else 0 := by
  have hr := feasible.1 (v,false)
  rw [splitNetwork_balance] at hr
  change splitBalance G (fun e => (g e : ℝ)) (v,false) = (splitDemand M s t (v,false) : ℝ) at hr
  rw [splitBalance_in] at hr
  have hq : (g (.inl (v,false)) : ℚ)+(g (.inl (v,true)) : ℚ)-
      (∑ d : G.Dart, if d.snd=v then (g (.inr d) : ℚ) else 0) = if s=v then M else 0 := by
    by_cases hv : s=v
    · have hh : (g (.inl (v,false)) : ℝ)+(g (.inl (v,true)) : ℝ)-
          (∑ d : G.Dart, if d.snd=v then (g (.inr d) : ℝ) else 0) = M := by
        simpa [splitDemand,hv,eq_comm] using hr
      simp only [hv,ite_true]
      exact_mod_cast hh
    · have hh : (g (.inl (v,false)) : ℝ)+(g (.inl (v,true)) : ℝ)-
          (∑ d : G.Dart, if d.snd=v then (g (.inr d) : ℝ) else 0) = 0 := by
        simpa [splitDemand,hv,eq_comm] using hr
      simp only [hv,ite_false]
      exact_mod_cast hh
  rw [dart_incoming] at hq
  simp only [projectedNode,projectedTransport,extendDart_div,← Finset.sum_div]
  have hm : (M : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM
  by_cases hv : s=v
  all_goals simp only [hv,ite_true,ite_false] at *
  all_goals field_simp [hm]
  all_goals norm_num at hq ⊢
  all_goals linarith

theorem projected_outgoing {M : ℕ} (hM : 0 < M) (x : V → ℝ) (buying rental : V → ℤ)
    (g : SplitArc G → ℤ) (feasible : (splitNetwork G M x buying rental s t).Feasible (fun e => (g e : ℝ)))
    (v : V) : projectedNode G M g v = (∑ u, projectedTransport G M g v u) + if t=v then 1 else 0 := by
  have hr := feasible.1 (v,true)
  rw [splitNetwork_balance] at hr
  change splitBalance G (fun e => (g e : ℝ)) (v,true) = (splitDemand M s t (v,true) : ℝ) at hr
  rw [splitBalance_out] at hr
  have hq : (∑ d : G.Dart, if d.fst=v then (g (.inr d) : ℚ) else 0)-
      (g (.inl (v,false)) : ℚ)-(g (.inl (v,true)) : ℚ) = -(if t=v then (M : ℚ) else 0) := by
    by_cases hv : t=v
    · have hh : (∑ d : G.Dart, if d.fst=v then (g (.inr d) : ℝ) else 0)-
          (g (.inl (v,false)) : ℝ)-(g (.inl (v,true)) : ℝ) = -(M : ℝ) := by
        simpa [splitDemand,hv,eq_comm] using hr
      simp only [hv,ite_true]
      exact_mod_cast hh
    · have hh : (∑ d : G.Dart, if d.fst=v then (g (.inr d) : ℝ) else 0)-
          (g (.inl (v,false)) : ℝ)-(g (.inl (v,true)) : ℝ) = 0 := by
        simpa [splitDemand,hv,eq_comm] using hr
      simp only [hv,ite_false,neg_zero]
      exact_mod_cast hh
  rw [dart_outgoing] at hq
  simp only [projectedNode,projectedTransport,extendDart_div,← Finset.sum_div]
  have hm : (M : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM
  by_cases hv : t=v
  all_goals simp only [hv,ite_true,ite_false] at *
  all_goals field_simp [hm]
  all_goals norm_num at hq ⊢
  all_goals linarith

theorem projected_grid_unit_paths {M : ℕ} (hM : 0 < M) (x : V → ℝ) (buying rental : V → ℤ)
    (g : SplitArc G → ℤ) (feasible : (splitNetwork G M x buying rental s t).Feasible (fun e => (g e : ℝ))) :
    ∃ f : UnitFlow (G.Path s t), (∀ p, OnGrid M (f.mass p)) ∧
      (Finset.univ.filter fun p => f.mass p ≠ 0).card ≤ Fintype.card G.Dart+1 ∧
      (∀ v, f.nodeLoad G v ≤ (projectedNode G M g v : ℝ)) := by
  have denominator : ∀ u v,
      BuyAtBulk.Computation.FlowDecomposition.HasDenominator M (projectedTransport G M g u v) := by
    intro u v
    simp only [projectedTransport,extendDart]
    split_ifs
    · have hd := Rat.den_dvd (g (.inr ⟨(u,v),by assumption⟩)) (M : ℤ)
      simpa only [Rat.divInt_eq_div,Int.cast_natCast,Int.natCast_dvd_natCast] using hd
    · simp [BuyAtBulk.Computation.FlowDecomposition.HasDenominator]
  obtain ⟨f,grid,sparse,_,nodes⟩ := grid_unitPathFlow_of_transport G M hM
    (projectedTransport G M g) (projectedNode G M g)
    (projectedTransport_nonneg G x buying rental g feasible)
    (fun u v huv => extendDart_nonedge G _ u v huv) denominator
    (projected_incoming G hM x buying rental g feasible)
    (projected_outgoing G hM x buying rental g feasible)
  exact ⟨f,grid,sparse,nodes⟩

theorem projected_unit_paths {M : ℕ} (hM : 0 < M) (x : V → ℝ) (buying rental : V → ℤ)
    (g : SplitArc G → ℤ) (feasible : (splitNetwork G M x buying rental s t).Feasible (fun e => (g e : ℝ))) :
    ∃ f : UnitFlow (G.Path s t), (∀ p, ∃ q : ℚ, f.mass p = q) ∧
      (∀ v, f.nodeLoad G v ≤ (projectedNode G M g v : ℝ)) := by
  obtain ⟨f, rational, _, nodes⟩ := unitPathFlow_of_transport G (projectedTransport G M g)
    (projectedNode G M g) (projectedTransport_nonneg G x buying rental g feasible)
    (fun u v huv => extendDart_nonedge G _ u v huv)
    (projected_incoming G hM x buying rental g feasible)
    (projected_outgoing G hM x buying rental g feasible)
  exact ⟨f,rational,nodes⟩

end BuyAtBulkTight.Solver.Sequential
