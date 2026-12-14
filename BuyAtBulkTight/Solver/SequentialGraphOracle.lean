import BuyAtBulkTight.Solver.SequentialSplitDual
import BuyAtBulkTight.Solver.SequentialGraphModel
import BuyAtBulkTight.Solver.ResidualPotentialRecovery

set_option autoImplicit false

/-! The excess-flow oracle is constructed from an actual split min-cost-flow
instance, actual simple paths, and proved residual potentials. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {V : Type} [Fintype V] (G : SimpleGraph V) (s t : V)
local instance graphOracleDecEq : DecidableEq V := Classical.decEq _
local instance graphOracleDecRel (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _
variable [Nonempty (G.Path s t)]

theorem splitPrice_integral (rental : V → ℤ) (y : SplitVertex V → ℤ) (v : V) :
    ∃ z : ℤ, splitPrice rental y v = (z : ℝ) := by
  refine ⟨max (y (v,false)-y (v,true)-rental v) 0,?_⟩
  simp only [splitPrice,splitDifference,excessPrice,Int.cast_max,Int.cast_sub,Int.cast_zero]

/-- Every displayed optimal path lift and its actual residual potential
satisfy the excess identity. The flow and potential remain explicit inputs,
so a data constructor can retain the exact witnesses it computes. -/
theorem graph_excess_of_potential {M : ℕ} (hM : 0 < M)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v))
    (buying rental : V → ℤ) (hb : ∀ v, 0 ≤ buying v)
    (f : UnitFlow (G.Path s t)) (y : SplitVertex V → ℤ)
    (forward : ∀ e, liftedFlow G M x f e < (splitCapacity G M x e : ℝ) →
      y (splitTail G e)-y (splitHead G e) ≤ splitCost G buying rental e)
    (reverse : ∀ e, 0 < liftedFlow G M x f e →
      splitCost G buying rental e ≤ y (splitTail G e)-y (splitHead G e)) :
    (∀ v, 0 ≤ splitPrice rental y v ∧ splitPrice rental y v ≤ (buying v : ℝ)) ∧
      graphExcessCost G buying rental x f =
        graphDistance G s t (fun v => (rental v : ℝ)+splitPrice rental y v) -
          ∑ v, splitPrice rental y v*x v := by
  let price := splitPrice rental y
  have ids := split_resource_identities G hM x hx grid buying rental hb f y forward reverse
  have tight := split_transit_tight G hM x buying rental f y forward reverse
  have pairing := f.potential_pairing_of_tight_transport G
    (fun v => (y (v,false) : ℝ)) (fun v => (y (v,true) : ℝ)) tight
  have mean : (∑ v, ((rental v : ℝ)+price v)*f.nodeLoad G v) =
      (y (s,false) : ℝ)-(y (t,true) : ℝ) := by
    calc
      _ = ∑ v, splitDifference y v*f.nodeLoad G v :=
        Finset.sum_congr rfl (fun v _ => (ids v).2.2.1)
      _ = _ := pairing
  have distance_eq : graphDistance G s t (fun v => (rental v : ℝ)+price v) =
      (y (s,false) : ℝ)-(y (t,true) : ℝ) := by
    apply le_antisymm
    · exact (graphDistance_le_flow G s t _ f).trans_eq mean
    · apply Finset.le_inf'
      intro path _
      apply path_potential_lower G (fun v => (y (v,false) : ℝ)) (fun v => (y (v,true) : ℝ))
      · intro v
        have hm := le_max_left (splitDifference y v-(rental v : ℝ)) 0
        change splitDifference y v ≤ (rental v : ℝ)+max (splitDifference y v-(rental v : ℝ)) 0
        linarith
      · exact split_transit_bound G hM x buying rental f y forward
  refine ⟨fun v => ⟨(ids v).1,(ids v).2.1⟩,?_⟩
  calc
    _ = ∑ v, (((rental v : ℝ)+price v)*f.nodeLoad G v-price v*x v) := by
      apply Finset.sum_congr rfl
      intro v _
      have he := (ids v).2.2.2
      change splitPrice rental y v*(f.nodeLoad G v-x v) = _ at he
      change (rental v : ℝ)*f.nodeLoad G v+(buying v : ℝ)*max (f.nodeLoad G v-x v) 0 = _
      dsimp only [price]
      nlinarith
    _ = _ := by rw [Finset.sum_sub_distrib,mean,distance_eq]

/-- Exact one-request primal--dual identity. Its selected distribution uses
the original `1/M` grid and at most `|G.Dart|+1` supported paths. -/
theorem graph_excess_grid_identity {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    ∃ f : UnitFlow (G.Path s t), ∃ price : V → ℝ,
      (∀ p, OnGrid M (f.mass p)) ∧
      (Finset.univ.filter fun p => f.mass p ≠ 0).card ≤ Fintype.card G.Dart+1 ∧
      (∀ v, ∃ z : ℤ, price v = z) ∧
      (∀ v, 0 ≤ price v ∧ price v ≤ (buying v : ℝ)) ∧
      graphExcessCost G buying rental x f =
        graphDistance G s t (fun v => (rental v : ℝ)+price v) - ∑ v, price v*x v := by
  classical
  obtain ⟨f,ongrid,sparse,optimal⟩ := optimal_grid_path_lift G hM x hx grid buying rental hb ha
    (Classical.choice (inferInstance : Nonempty (G.Path s t)))
  let recovery := Classical.choice ((splitNetwork G M x buying rental s t).exists_potential_recovery
    (liftedFlow G M x f) optimal)
  let y := (splitNetwork G M x buying rental s t).recoveredPotential
    (liftedFlow G M x f) recovery.routing
  have hforward := recovery.forward
  have hreverse := recovery.reverse
  have forward : ∀ e, liftedFlow G M x f e < (splitCapacity G M x e : ℝ) →
      y (splitTail G e)-y (splitHead G e) ≤ splitCost G buying rental e := hforward
  have reverse : ∀ e, 0 < liftedFlow G M x f e →
      splitCost G buying rental e ≤ y (splitTail G e)-y (splitHead G e) := by
    intro e he
    apply hreverse e
    simpa only [splitNetwork,Int.cast_zero] using he
  obtain ⟨box, identity⟩ := graph_excess_of_potential G s t hM x hx grid
    buying rental hb f y forward reverse
  exact ⟨f, splitPrice rental y, ongrid, sparse, splitPrice_integral rental y, box, identity⟩

/-- Rational-mass form of the stronger fixed-grid construction. -/
theorem graph_excess_identity {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (ha : ∀ v, 0 ≤ rental v) :
    ∃ f : UnitFlow (G.Path s t), ∃ price : V → ℝ,
      (∀ p, ∃ q : ℚ, f.mass p = q) ∧ (∀ v, ∃ z : ℤ, price v = z) ∧
      (∀ v, 0 ≤ price v ∧ price v ≤ (buying v : ℝ)) ∧
      graphExcessCost G buying rental x f =
        graphDistance G s t (fun v => (rental v : ℝ)+price v) - ∑ v, price v*x v := by
  obtain ⟨f,price,ongrid,_,integral,box,identity⟩ :=
    graph_excess_grid_identity G s t hM x hx grid buying rental hb ha
  refine ⟨f,price,?_,integral,box,identity⟩
  intro p
  obtain ⟨k,equal⟩ := ongrid p
  exact ⟨(k : ℚ)/M,by simpa only [Rat.cast_div,Rat.cast_natCast] using equal⟩

end BuyAtBulkTight.Solver.Sequential
