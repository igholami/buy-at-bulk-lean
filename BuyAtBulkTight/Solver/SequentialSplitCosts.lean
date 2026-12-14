import BuyAtBulkTight.Solver.SequentialSplitLifts

set_option autoImplicit false

/-! Exact excess cost and capacity bounds of the actual split-network lift. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance splitCostsDecEq : DecidableEq V := Classical.decEq _
local instance splitCostsDecRel : DecidableRel G.Adj := Classical.decRel _

def splitObjective (buying rental : V → ℤ) (flow : SplitArc G → ℝ) : ℝ :=
  ∑ e, (splitCost G buying rental e : ℝ)*flow e

def graphExcessCost (buying rental : V → ℤ) (x : V → ℝ) (f : UnitFlow (G.Path s t)) : ℝ :=
  ∑ v, ((rental v : ℝ)*f.nodeLoad G v + (buying v : ℝ)*max (f.nodeLoad G v-x v) 0)

theorem splitObjective_eq (buying rental : V → ℤ) (flow : SplitArc G → ℝ) :
    splitObjective G buying rental flow = ∑ v,
      ((rental v : ℝ)*flow (.inl (v,false)) + ((rental v : ℝ)+(buying v : ℝ))*flow (.inl (v,true))) := by
  simp [splitObjective,splitCost,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,Int.cast_add]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem liftedFlow_objective (M : ℕ) (x : V → ℝ) (buying rental : V → ℤ)
    (f : UnitFlow (G.Path s t)) :
    splitObjective G buying rental (liftedFlow G M x f) = (M : ℝ)*graphExcessCost G buying rental x f := by
  rw [splitObjective_eq]
  simp only [graphExcessCost,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have hn := min_add_excess (x v) (f.nodeLoad G v)
  change (rental v : ℝ)*((M : ℝ)*min (x v) (f.nodeLoad G v)) +
    ((rental v : ℝ)+(buying v : ℝ))*((M : ℝ)*max (f.nodeLoad G v-x v) 0) = _
  calc
    _ = (M : ℝ)*((rental v : ℝ)*(min (x v) (f.nodeLoad G v)+max (f.nodeLoad G v-x v) 0) +
      (buying v : ℝ)*max (f.nodeLoad G v-x v) 0) := by ring
    _ = _ := by rw [hn]

theorem liftedFlow_bounds {M : ℕ} (hM : 0 < M) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) (grid : ∀ v, OnGrid M (x v)) (f : UnitFlow (G.Path s t)) (e : SplitArc G) :
    0 ≤ liftedFlow G M x f e ∧ liftedFlow G M x f e ≤ (splitCapacity G M x e : ℝ) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  rcases e with ⟨v,b⟩ | d
  · cases b
    · change 0 ≤ (M : ℝ)*min (x v) (f.nodeLoad G v) ∧
        (M : ℝ)*min (x v) (f.nodeLoad G v) ≤ (openingUnits M x v : ℝ)
      rw [openingUnits_cast hM x grid v]
      exact ⟨mul_nonneg hm.le (le_min (hx v) (f.nodeLoad_nonneg G v)),
        mul_le_mul_of_nonneg_left (min_le_left _ _) hm.le⟩
    · have he : max (f.nodeLoad G v-x v) 0 ≤ 1 :=
        max_le (by linarith [f.nodeLoad_le_one G v,hx v]) (by norm_num)
      change 0 ≤ (M : ℝ)*max (f.nodeLoad G v-x v) 0 ∧
        (M : ℝ)*max (f.nodeLoad G v-x v) 0 ≤ ((2*(M : ℤ) : ℤ) : ℝ)
      push_cast
      exact ⟨mul_nonneg hm.le (le_max_right _ _), (mul_le_mul_of_nonneg_left he hm.le).trans (by nlinarith)⟩
  · change 0 ≤ (M : ℝ)*f.transport G d.fst d.snd ∧
      (M : ℝ)*f.transport G d.fst d.snd ≤ ((2*(M : ℤ) : ℤ) : ℝ)
    push_cast
    exact ⟨mul_nonneg hm.le (f.transport_nonneg G d.fst d.snd),
      (mul_le_mul_of_nonneg_left (f.transport_le_one G d.fst d.snd) hm.le).trans (by nlinarith)⟩

theorem liftedFlow_second_strict {M : ℕ} (hM : 0 < M) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (f : UnitFlow (G.Path s t)) (v : V) : liftedFlow G M x f (.inl (v,true)) < (2 : ℝ)*M := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have he : max (f.nodeLoad G v-x v) 0 ≤ 1 :=
    max_le (by linarith [f.nodeLoad_le_one G v,hx v]) (by norm_num)
  exact (mul_le_mul_of_nonneg_left he hm.le).trans_lt (by nlinarith)

theorem liftedFlow_transit_strict {M : ℕ} (hM : 0 < M) (x : V → ℝ)
    (f : UnitFlow (G.Path s t)) (d : G.Dart) : liftedFlow G M x f (.inr d) < (2 : ℝ)*M := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  exact (mul_le_mul_of_nonneg_left (f.transport_le_one G d.fst d.snd) hm.le).trans_lt (by nlinarith)

theorem scalar_excess_le {a beta x y low high : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ beta)
    (hhigh : 0 ≤ high) (hlow : low ≤ x) (hload : y ≤ low+high) :
    a*y+beta*max (y-x) 0 ≤ a*low+(a+beta)*high := by
  have hy : max (y-x) 0 ≤ high := max_le (by linarith) hhigh
  have ha' := mul_le_mul_of_nonneg_left hload ha
  have hb' := mul_le_mul_of_nonneg_left hy hb
  nlinarith

end BuyAtBulkTight.Solver.Sequential
