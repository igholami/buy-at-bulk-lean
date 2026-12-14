import BuyAtBulkTight.Solver.SequentialSplitOptimum
import BuyAtBulkTight.Solver.SequentialExcessPrices
import BuyAtBulkTight.Solver.SequentialGraphPotential

set_option autoImplicit false

/-! Resource prices obtained from the proved split-network residual potentials. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance splitDualDecEq : DecidableEq V := Classical.decEq _
local instance splitDualDecRel : DecidableRel G.Adj := Classical.decRel _

def splitDifference (y : SplitVertex V → ℤ) (v : V) : ℝ := (y (v,false) : ℝ)-(y (v,true) : ℝ)
def splitPrice (rental : V → ℤ) (y : SplitVertex V → ℤ) (v : V) : ℝ := excessPrice (rental v) (splitDifference y v)

variable {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
  (grid : ∀ v, OnGrid M (x v)) (buying rental : V → ℤ) (hb : ∀ v, 0 ≤ buying v)
  (f : UnitFlow (G.Path s t)) (y : SplitVertex V → ℤ)
  (forward : ∀ e, liftedFlow G M x f e < (splitCapacity G M x e : ℝ) →
    y (splitTail G e)-y (splitHead G e) ≤ splitCost G buying rental e)
  (reverse : ∀ e, 0 < liftedFlow G M x f e →
    splitCost G buying rental e ≤ y (splitTail G e)-y (splitHead G e))

include hM hx grid hb forward reverse in
theorem split_resource_identities (v : V) :
    0 ≤ splitPrice rental y v ∧ splitPrice rental y v ≤ (buying v : ℝ) ∧
      ((rental v : ℝ)+splitPrice rental y v)*f.nodeLoad G v = splitDifference y v*f.nodeLoad G v ∧
      splitPrice rental y v*(f.nodeLoad G v-x v) = (buying v : ℝ)*max (f.nodeLoad G v-x v) 0 := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  apply excess_price_identities (hx v) (f.nodeLoad_nonneg G v) (by exact_mod_cast hb v)
  · intro hmin
    have hc : liftedFlow G M x f (.inl (v,false)) < (splitCapacity G M x (.inl (v,false)) : ℝ) := by
      change (M : ℝ)*min (x v) (f.nodeLoad G v) < (openingUnits M x v : ℝ)
      rw [openingUnits_cast hM x grid v]
      exact mul_lt_mul_of_pos_left hmin hm
    have hp := forward (.inl (v,false)) hc
    simp only [splitTail,splitHead,splitCost,Bool.false_eq_true,ite_false,add_zero] at hp
    unfold splitDifference
    exact_mod_cast hp
  · intro hmin
    have hc : 0 < liftedFlow G M x f (.inl (v,false)) := mul_pos hm hmin
    have hp := reverse (.inl (v,false)) hc
    simp only [splitTail,splitHead,splitCost,Bool.false_eq_true,ite_false,add_zero] at hp
    unfold splitDifference
    exact_mod_cast hp
  · have hc : liftedFlow G M x f (.inl (v,true)) < (splitCapacity G M x (.inl (v,true)) : ℝ) := by
      simpa only [splitCapacity,ite_true,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
        using liftedFlow_second_strict G hM x hx f v
    have hp := forward (.inl (v,true)) hc
    simp only [splitTail,splitHead,splitCost,ite_true] at hp
    unfold splitDifference
    exact_mod_cast hp
  · intro hex
    have hc : 0 < liftedFlow G M x f (.inl (v,true)) := mul_pos hm hex
    have hp := reverse (.inl (v,true)) hc
    simp only [splitTail,splitHead,splitCost,ite_true] at hp
    unfold splitDifference
    exact_mod_cast hp

include hM forward in
theorem split_transit_bound (u v : V) (adjacent : G.Adj u v) :
    (y (u,true) : ℝ)-(y (v,false) : ℝ) ≤ 0 := by
  let d : G.Dart := ⟨(u,v),adjacent⟩
  have hc : liftedFlow G M x f (.inr d) < (splitCapacity G M x (.inr d) : ℝ) := by
    simpa only [splitCapacity,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
      using liftedFlow_transit_strict G hM x f d
  have hp := forward (.inr d) hc
  simp only [splitTail,splitHead,splitCost,d] at hp
  exact_mod_cast hp

include hM forward reverse in
theorem split_transit_tight (u v : V) :
    ((y (u,true) : ℝ)-(y (v,false) : ℝ))*f.transport G u v = 0 := by
  by_cases adjacent : G.Adj u v
  · by_cases hz : f.transport G u v = 0
    · simp [hz]
    · have ht : 0 < f.transport G u v := lt_of_le_of_ne (f.transport_nonneg G u v) (Ne.symm hz)
      have hm : (0 : ℝ) < M := by exact_mod_cast hM
      let d : G.Dart := ⟨(u,v),adjacent⟩
      have hp := reverse (.inr d) (show 0 < liftedFlow G M x f (.inr d) from mul_pos hm ht)
      simp only [splitTail,splitHead,splitCost,d] at hp
      have hpos : (0 : ℝ) ≤ (y (u,true) : ℝ)-(y (v,false) : ℝ) := by exact_mod_cast hp
      have hneg := split_transit_bound G hM x buying rental f y forward u v adjacent
      rw [le_antisymm hneg hpos,zero_mul]
  · rw [f.transport_nonedge G u v adjacent,mul_zero]

end BuyAtBulkTight.Solver.Sequential
