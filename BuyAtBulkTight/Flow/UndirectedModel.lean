import BuyAtBulk.Model.RationalLP.Vertices
import BuyAtBulk.Model.CompactFlowDecomposition

set_option autoImplicit false

/-!
Rational skew-symmetric flows with value restricted to the unit interval.
The shared capacity of an undirected edge is represented by the two
inequalities f(u,v) <= c(u,v) and f(v,u) <= c(v,u), not by two independent
amounts whose sum could double its capacity.
-/

noncomputable section
namespace BuyAtBulkTight.Flow
open scoped BigOperators

variable {V : Type} [Fintype V]
local instance flowModelDecEq : DecidableEq V := Classical.decEq _

def imbalance (source target v : V) : ℚ :=
  (if source = v then 1 else 0) - (if target = v then 1 else 0)

structure BoundedFlow (capacity : V → V → ℚ) (source target : V) where
  amount : V → V → ℚ
  value : ℚ
  antisymm : ∀ u v, amount u v = -amount v u
  capacity_bound : ∀ u v, amount u v ≤ capacity u v
  balance : ∀ v, ∑ u, amount v u = value * imbalance source target v
  value_nonnegative : 0 ≤ value
  value_le_one : value ≤ 1

namespace BoundedFlow
variable {capacity : V → V → ℚ} {source target : V}

def zero (nonnegative : ∀ u v, 0 ≤ capacity u v) : BoundedFlow capacity source target where
  amount _ _ := 0
  value := 0
  antisymm _ _ := by norm_num
  capacity_bound := nonnegative
  balance _ := by simp
  value_nonnegative := le_rfl
  value_le_one := by norm_num

theorem amount_ge_neg_one (f : BoundedFlow capacity source target)
    (upper : ∀ u v, capacity u v ≤ 1) (u v : V) : -1 ≤ f.amount u v := by
  have bound := (f.capacity_bound v u).trans (upper v u)
  rw [f.antisymm u v]
  linarith

theorem amount_le_one (f : BoundedFlow capacity source target)
    (upper : ∀ u v, capacity u v ≤ 1) (u v : V) : f.amount u v ≤ 1 :=
  (f.capacity_bound u v).trans (upper u v)

theorem amount_self (f : BoundedFlow capacity source target) (v : V) : f.amount v v = 0 := by
  have same := f.antisymm v v
  linarith

def residual (f : BoundedFlow capacity source target) (u v : V) : ℚ :=
  capacity u v - f.amount u v

theorem residual_nonnegative (f : BoundedFlow capacity source target) (u v : V) :
    0 ≤ f.residual u v := sub_nonneg.mpr (f.capacity_bound u v)

theorem amount_nonedge (f : BoundedFlow capacity source target) (G : SimpleGraph V)
    (nonedge : ∀ u v, ¬ G.Adj u v → capacity u v = 0)
    (u v : V) (missing : ¬ G.Adj u v) : f.amount u v = 0 := by
  have forward := f.capacity_bound u v
  have backward := f.capacity_bound v u
  rw [nonedge u v missing] at forward
  rw [nonedge v u (fun h => missing h.symm)] at backward
  linarith [f.antisymm u v]

theorem residual_nonedge (f : BoundedFlow capacity source target) (G : SimpleGraph V)
    (nonedge : ∀ u v, ¬ G.Adj u v → capacity u v = 0)
    (u v : V) (missing : ¬ G.Adj u v) : f.residual u v = 0 := by
  simp only [residual,nonedge u v missing,f.amount_nonedge G nonedge u v missing,sub_self]

end BoundedFlow
end BuyAtBulkTight.Flow
