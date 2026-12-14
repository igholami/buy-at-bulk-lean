import BuyAtBulkTight.Spanner.ClusterLifting

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
universe u v w
variable {Point : Type u} {Cluster : Type v} {Edge : Type w}
namespace SelectedLinkWalk
variable {links : LinkSystem Point Edge} {cluster : Point → Cluster}

theorem liftClusters_cost_on
    (old : ∀ x y : Point, cluster x = cluster y → SelectedLinkWalk links x y)
    (length : Edge → ℝ) (allowance : Point → ℝ) (active : Cluster → Prop)
    (W L : ℝ)
    (hold : ∀ x y h, active (cluster x) →
      cost length (old x y h) + allowance x + allowance y ≤ W)
    {a b : Cluster} (route : SelectedLinkWalk (projectLinks links cluster) a b)
    (hactive : active b ∧ ∀ e ∈ route.used,
      active (cluster (links.left e)) ∧ active (cluster (links.right e)))
    (hlink : ∀ e ∈ route.used, length e ≤ L + allowance (links.left e) + allowance (links.right e))
    (x y : Point) (hx : cluster x = a) (hy : cluster y = b) :
    cost length (liftClusters old route x y hx hy) + allowance x + allowance y ≤
      W + (route.length : ℝ) * (W + L) := by
  induction route generalizing x y with
  | nil _ =>
    have ha : active (cluster x) := by simpa only [hx] using hactive.1
    simpa only [liftClusters,SelectedLinkWalk.length,Nat.cast_zero,zero_mul,add_zero] using hold x y _ ha
  | forward e rest ih =>
    have ha : active (cluster x) := by
      have h := (hactive.2 e (by simp [used])).1
      simpa only [hx,projectLinks,Function.comp_apply] using h
    have hfirst := hold x (links.left e) hx ha
    have he := hlink e (by simp [used])
    have hr := ih ⟨hactive.1,fun f hf => hactive.2 f (by simp [used,hf])⟩
      (fun f hf => hlink f (by simp [used,hf])) (links.right e) y rfl hy
    simp only [liftClusters,cost_append,cost,SelectedLinkWalk.length,Nat.cast_add,Nat.cast_one]
    nlinarith
  | backward e rest ih =>
    have ha : active (cluster x) := by
      have h := (hactive.2 e (by simp [used])).2
      simpa only [hx,projectLinks,Function.comp_apply] using h
    have hfirst := hold x (links.right e) hx ha
    have he := hlink e (by simp [used])
    have hr := ih ⟨hactive.1,fun f hf => hactive.2 f (by simp [used,hf])⟩
      (fun f hf => hlink f (by simp [used,hf])) (links.left e) y rfl hy
    simp only [liftClusters,cost_append,cost,SelectedLinkWalk.length,Nat.cast_add,Nat.cast_one]
    nlinarith

theorem liftClusters_effective_cost_on
    (old : ∀ x y : Point, cluster x = cluster y → SelectedLinkWalk links x y)
    (length : Edge → ℝ) (allowance : Point → ℝ) (active : Cluster → Prop)
    (W : ℝ)
    (hold : ∀ x y h, active (cluster x) →
      cost length (old x y h) + allowance x + allowance y ≤ W)
    {a b : Cluster} (route : SelectedLinkWalk (projectLinks links cluster) a b)
    (hactive : active b ∧ ∀ e ∈ route.used,
      active (cluster (links.left e)) ∧ active (cluster (links.right e)))
    (x y : Point) (hx : cluster x = a) (hy : cluster y = b) :
    cost length (liftClusters old route x y hx hy) + allowance x + allowance y ≤
      W + cost (fun e => W + length e - allowance (links.left e) - allowance (links.right e)) route := by
  induction route generalizing x y with
  | nil _ =>
    have ha : active (cluster x) := by simpa only [hx] using hactive.1
    simpa only [liftClusters,cost,add_zero] using hold x y _ ha
  | forward e rest ih =>
    have ha : active (cluster x) := by
      have h := (hactive.2 e (by simp [used])).1
      simpa only [hx,projectLinks,Function.comp_apply] using h
    have hfirst := hold x (links.left e) hx ha
    have hr := ih ⟨hactive.1,fun f hf => hactive.2 f (by simp [used,hf])⟩
      (links.right e) y rfl hy
    simp only [liftClusters,cost_append,cost]
    linarith
  | backward e rest ih =>
    have ha : active (cluster x) := by
      have h := (hactive.2 e (by simp [used])).2
      simpa only [hx,projectLinks,Function.comp_apply] using h
    have hfirst := hold x (links.right e) hx ha
    have hr := ih ⟨hactive.1,fun f hf => hactive.2 f (by simp [used,hf])⟩
      (links.left e) y rfl hy
    simp only [liftClusters,cost_append,cost]
    linarith

end SelectedLinkWalk
end BuyAtBulkTight.Spanner
