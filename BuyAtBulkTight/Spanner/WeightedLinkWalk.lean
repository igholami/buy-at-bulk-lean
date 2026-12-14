import BuyAtBulkTight.Spanner.SelectedLinkWalk
import BuyAtBulkTight.Rounding.NodeWalks

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
namespace SelectedLinkWalk
universe u v w
variable {V : Type u} {E : Type v} {links : LinkSystem V E}

def cost (price : E → ℝ) : {s t : V} → SelectedLinkWalk links s t → ℝ
  | _,_,.nil _ => 0
  | _,_,.forward e rest => price e + cost price rest
  | _,_,.backward e rest => price e + cost price rest

@[simp] theorem cost_cast (price : E → ℝ) {s t s' t' : V}
    (hs : s = s') (ht : t = t') (walk : SelectedLinkWalk links s t) :
    cost price (walk.cast hs ht) = cost price walk := by
  subst s'
  subst t'
  rfl

@[simp] theorem cost_append (price : E → ℝ) {s t z : V}
    (p : SelectedLinkWalk links s t) (q : SelectedLinkWalk links t z) :
    cost price (p.append q) = cost price p + cost price q := by
  induction p with
  | nil _ => simp [append,cost]
  | forward e p ih => simp [append,cost,ih,add_assoc]
  | backward e p ih => simp [append,cost,ih,add_assoc]

@[simp] theorem cost_reverse (price : E → ℝ) {s t : V}
    (p : SelectedLinkWalk links s t) : cost price p.reverse = cost price p := by
  induction p with
  | nil _ => rfl
  | forward e p ih => simp [reverse,cost,ih,add_comm]
  | backward e p ih => simp [reverse,cost,ih,add_comm]

theorem cost_nonneg (price : E → ℝ) (hp : ∀ e, 0 ≤ price e) {s t : V}
    (p : SelectedLinkWalk links s t) : 0 ≤ cost price p := by
  induction p with
  | nil _ => exact le_rfl
  | forward e p ih => exact add_nonneg (hp e) ih
  | backward e p ih => exact add_nonneg (hp e) ih

theorem cost_le_uniform (price : E → ℝ) (bound : ℝ) {s t : V}
    (p : SelectedLinkWalk links s t) (hbound : ∀ e ∈ p.used, price e ≤ bound) :
    cost price p ≤ (p.length : ℝ) * bound := by
  induction p with
  | nil _ => simp [cost,length]
  | forward e p ih =>
    have he := hbound e (by simp [used])
    have hr := ih (fun f hf => hbound f (by simp [used,hf]))
    simp only [cost,length,Nat.cast_add,Nat.cast_one]
    linarith
  | backward e p ih =>
    have he := hbound e (by simp [used])
    have hr := ih (fun f hf => hbound f (by simp [used,hf]))
    simp only [cost,length,Nat.cast_add,Nat.cast_one]
    linarith

/-- Length is preserved as an upper bound when the abstract links are
replaced by concrete graph walks. The abstract points are free terminals,
so the realization of an empty walk has zero length. -/
theorem realization_cost_le {Point : Type w} (G : SimpleGraph Point)
    (point : V → Point) (selected : Finset E)
    (edgeWalk : ∀ e ∈ selected, G.Walk (point (links.left e)) (point (links.right e)))
    (nodeLength : Point → ℝ) (hnonneg : ∀ x, 0 ≤ nodeLength x)
    (hzero : ∀ v, nodeLength (point v) = 0) (edgeLength : E → ℝ)
    (hbound : ∀ e he, Rounding.walkCost nodeLength (edgeWalk e he) ≤ edgeLength e)
    {s t : V} (walk : SelectedLinkWalk links s t) (hs : walk.UsesOnly selected) :
    Rounding.walkCost nodeLength (realize G point selected edgeWalk walk hs) ≤
      cost edgeLength walk := by
  induction walk with
  | nil v => simp [realize,cost,hzero]
  | forward e rest ih =>
    change Rounding.walkCost nodeLength ((edgeWalk e _).append _) ≤ edgeLength e + _
    exact (Rounding.walkCost_append_le nodeLength hnonneg _ _).trans
      (add_le_add (hbound e _) (ih _))
  | backward e rest ih =>
    change Rounding.walkCost nodeLength ((edgeWalk e _).reverse.append _) ≤ edgeLength e + _
    apply (Rounding.walkCost_append_le nodeLength hnonneg _ _).trans
    rw [Rounding.walkCost_reverse]
    exact add_le_add (hbound e _) (ih _)

end SelectedLinkWalk
end BuyAtBulkTight.Spanner
