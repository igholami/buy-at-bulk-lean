import BuyAtBulkTight.Spanner.ClusterLifting

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
universe u v w
variable {Point : Type u} {Cluster : Type v} {Edge : Type w}
namespace SelectedLinkWalk
variable {links : LinkSystem Point Edge} {cluster : Point → Cluster}

theorem liftClusters_cost_variable
    (old : ∀ x y : Point, cluster x = cluster y → SelectedLinkWalk links x y)
    (length : Edge → ℝ) (allowance : Point → ℝ) (gap : Cluster → ℝ)
    (hold : ∀ x y h, cost length (old x y h) + allowance x + allowance y ≤ gap (cluster x))
    (W : ℝ) (base : Edge → ℝ)
    {a b : Cluster} (route : SelectedLinkWalk (projectLinks links cluster) a b)
    (hgap : gap b ≤ W ∧ ∀ e ∈ route.used,
      gap (cluster (links.left e)) ≤ W ∧ gap (cluster (links.right e)) ≤ W)
    (hlink : ∀ e ∈ route.used, length e ≤ base e + allowance (links.left e) + allowance (links.right e))
    (x y : Point) (hx : cluster x = a) (hy : cluster y = b) :
    cost length (liftClusters old route x y hx hy) + allowance x + allowance y ≤
      W + cost (fun e => W + base e) route := by
  induction route generalizing x y with
  | nil _ =>
    change cost length (old x y _) + allowance x + allowance y ≤ W + 0
    have hg : gap (cluster x) ≤ W := by simpa [hx] using hgap.1
    simpa using (hold x y _).trans hg
  | forward e rest ih =>
    have hfirst := hold x (links.left e) hx
    have hg : gap (cluster x) ≤ W := by
      have h := (hgap.2 e (by simp [used])).1
      simpa [hx,projectLinks] using h
    have he := hlink e (by simp [used])
    have hr := ih ⟨hgap.1,fun f hf => hgap.2 f (by simp [used,hf])⟩
      (fun f hf => hlink f (by simp [used,hf])) (links.right e) y rfl hy
    simp only [liftClusters,cost_append,cost]
    linarith
  | backward e rest ih =>
    have hfirst := hold x (links.right e) hx
    have hg : gap (cluster x) ≤ W := by
      have h := (hgap.2 e (by simp [used])).2
      simpa [hx,projectLinks] using h
    have he := hlink e (by simp [used])
    have hr := ih ⟨hgap.1,fun f hf => hgap.2 f (by simp [used,hf])⟩
      (fun f hf => hlink f (by simp [used,hf])) (links.left e) y rfl hy
    simp only [liftClusters,cost_append,cost]
    linarith


end SelectedLinkWalk
end BuyAtBulkTight.Spanner
