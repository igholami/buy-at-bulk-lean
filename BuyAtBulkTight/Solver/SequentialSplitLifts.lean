import BuyAtBulkTight.Solver.SequentialSplitBasics

set_option autoImplicit false

/-! Explicit path-flow lift to the two-segment resource network. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {V : Type} [Fintype V] (G : SimpleGraph V) {s t : V}
local instance splitLiftsDecEq : DecidableEq V := Classical.decEq _
local instance splitLiftsDecRel : DecidableRel G.Adj := Classical.decRel _

def splitBalance (flow : SplitArc G → ℝ) (w : SplitVertex V) : ℝ :=
  ∑ e, ((if w=splitTail G e then 1 else 0)-(if w=splitHead G e then 1 else 0))*flow e

theorem splitBalance_in (flow : SplitArc G → ℝ) (v : V) :
    splitBalance G flow (v,false) = flow (.inl (v,false)) + flow (.inl (v,true)) -
      ∑ d : G.Dart, if d.snd=v then flow (.inr d) else 0 := by
  classical
  simp [splitBalance,splitTail,splitHead,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,Prod.mk.injEq,sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ite_mul,eq_comm]
  ring

theorem splitBalance_out (flow : SplitArc G → ℝ) (v : V) :
    splitBalance G flow (v,true) =
      (∑ d : G.Dart, if d.fst=v then flow (.inr d) else 0) - flow (.inl (v,false)) - flow (.inl (v,true)) := by
  classical
  simp [splitBalance,splitTail,splitHead,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,Prod.mk.injEq,sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ite_mul,eq_comm]
  ring

def liftedFlow (M : ℕ) (x : V → ℝ) (f : UnitFlow (G.Path s t)) : SplitArc G → ℝ
  | .inl (v,false) => (M : ℝ)*min (x v) (f.nodeLoad G v)
  | .inl (v,true) => (M : ℝ)*max (f.nodeLoad G v-x v) 0
  | .inr d => (M : ℝ)*f.transport G d.fst d.snd

theorem min_add_excess (x y : ℝ) : min x y + max (y-x) 0 = y := by
  by_cases hxy : y ≤ x
  · rw [min_eq_right hxy,max_eq_right (by linarith)]
    ring
  · rw [min_eq_left (le_of_not_ge hxy),max_eq_left (by linarith)]
    ring

theorem liftedFlow_node (M : ℕ) (x : V → ℝ) (f : UnitFlow (G.Path s t)) (v : V) :
    liftedFlow G M x f (.inl (v,false)) + liftedFlow G M x f (.inl (v,true)) = (M : ℝ)*f.nodeLoad G v := by
  change (M : ℝ)*min (x v) (f.nodeLoad G v)+(M : ℝ)*max (f.nodeLoad G v-x v) 0 = _
  rw [← mul_add,min_add_excess]

theorem extendDart_transport (f : UnitFlow (G.Path s t)) (u v : V) :
    extendDart G (fun d => f.transport G d.fst d.snd) u v = f.transport G u v := by
  by_cases hadj : G.Adj u v
  · simp [extendDart,hadj]
  · simp [extendDart,hadj,f.transport_nonedge G u v hadj]

theorem liftedFlow_incoming (M : ℕ) (x : V → ℝ) (f : UnitFlow (G.Path s t)) (v : V) :
    (∑ d : G.Dart, if d.snd=v then liftedFlow G M x f (.inr d) else 0) =
      (M : ℝ)*∑ u, f.transport G u v := by
  change (∑ d : G.Dart, if d.snd=v then (M : ℝ)*f.transport G d.fst d.snd else 0) = _
  calc
    _ = (M : ℝ)*(∑ d : G.Dart, if d.snd=v then f.transport G d.fst d.snd else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> simp
    _ = _ := by rw [dart_incoming]; simp only [extendDart_transport]

theorem liftedFlow_outgoing (M : ℕ) (x : V → ℝ) (f : UnitFlow (G.Path s t)) (v : V) :
    (∑ d : G.Dart, if d.fst=v then liftedFlow G M x f (.inr d) else 0) =
      (M : ℝ)*∑ u, f.transport G v u := by
  change (∑ d : G.Dart, if d.fst=v then (M : ℝ)*f.transport G d.fst d.snd else 0) = _
  calc
    _ = (M : ℝ)*(∑ d : G.Dart, if d.fst=v then f.transport G d.fst d.snd else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> simp
    _ = _ := by rw [dart_outgoing]; simp only [extendDart_transport]

theorem liftedFlow_balance (M : ℕ) (x : V → ℝ) (f : UnitFlow (G.Path s t)) (w : SplitVertex V) :
    splitBalance G (liftedFlow G M x f) w = (splitDemand M s t w : ℝ) := by
  rcases w with ⟨v,b⟩
  cases b
  · rw [splitBalance_in,liftedFlow_node,liftedFlow_incoming,f.incoming G v]
    by_cases hs : s=v
    all_goals simp [splitDemand,hs,eq_comm,mul_add]
  · rw [splitBalance_out,liftedFlow_outgoing]
    have hn := liftedFlow_node G M x f v
    have ho := f.outgoing G v
    by_cases ht : t=v
    all_goals simp [splitDemand,ht,eq_comm] at *
    all_goals nlinarith

end BuyAtBulkTight.Solver.Sequential
