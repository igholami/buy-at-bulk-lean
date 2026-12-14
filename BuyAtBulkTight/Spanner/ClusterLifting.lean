import BuyAtBulkTight.Spanner.WeightedLinkWalk

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
universe u v w
variable {Point : Type u} {Cluster : Type v} {Edge : Type w}

def projectLinks (links : LinkSystem Point Edge) (cluster : Point → Cluster) :
    LinkSystem Cluster Edge where
  left := cluster ∘ links.left
  right := cluster ∘ links.right

namespace SelectedLinkWalk
variable {links : LinkSystem Point Edge} {cluster : Point → Cluster}

/-- Restore actual endpoints: one old cluster walk precedes each link and
one follows the last link. Parallel link identities remain intact. -/
def liftClusters
    (old : ∀ x y : Point, cluster x = cluster y → SelectedLinkWalk links x y) :
    {a b : Cluster} → (route : SelectedLinkWalk (projectLinks links cluster) a b) →
      (x y : Point) → cluster x = a → cluster y = b → SelectedLinkWalk links x y
  | _,_,.nil _,x,y,hx,hy => old x y (hx.trans hy.symm)
  | _,_,.forward e rest,x,y,hx,hy =>
      (old x (links.left e) hx).append (.forward e (liftClusters old rest (links.right e) y rfl hy))
  | _,_,.backward e rest,x,y,hx,hy =>
      (old x (links.right e) hx).append (.backward e (liftClusters old rest (links.left e) y rfl hy))

theorem liftClusters_supported
    (old : ∀ x y : Point, cluster x = cluster y → SelectedLinkWalk links x y)
    (selected : Finset Edge) (hold : ∀ x y h, (old x y h).UsesOnly selected)
    {a b : Cluster} (route : SelectedLinkWalk (projectLinks links cluster) a b)
    (hroute : route.UsesOnly selected) (x y : Point) (hx : cluster x = a) (hy : cluster y = b) :
    (liftClusters old route x y hx hy).UsesOnly selected := by
  induction route generalizing x y with
  | nil _ => exact hold x y _
  | forward e rest ih =>
    apply usesOnly_append (hold x _ _)
    intro f hf
    simp only [used, List.mem_cons] at hf
    rcases hf with he | hr
    · subst f
      exact hroute e (by simp [used])
    · exact ih (fun f hf => hroute f (by simp [used,hf])) _ _ rfl hy f hr
  | backward e rest ih =>
    apply usesOnly_append (hold x _ _)
    intro f hf
    simp only [used, List.mem_cons] at hf
    rcases hf with he | hr
    · subst f
      exact hroute e (by simp [used])
    · exact ih (fun f hf => hroute f (by simp [used,hf])) _ _ rfl hy f hr

/-- Endpoint allowances cancel exactly against the augmented old gaps. -/
theorem liftClusters_cost
    (old : ∀ x y : Point, cluster x = cluster y → SelectedLinkWalk links x y)
    (length : Edge → ℝ) (allowance : Point → ℝ) (gap : Cluster → ℝ)
    (hold : ∀ x y h, cost length (old x y h) + allowance x + allowance y ≤ gap (cluster x))
    (W L : ℝ)
    {a b : Cluster} (route : SelectedLinkWalk (projectLinks links cluster) a b)
    (hgap : gap b ≤ W ∧ ∀ e ∈ route.used,
      gap (cluster (links.left e)) ≤ W ∧ gap (cluster (links.right e)) ≤ W)
    (hlink : ∀ e ∈ route.used, length e ≤ L + allowance (links.left e) + allowance (links.right e))
    (x y : Point) (hx : cluster x = a) (hy : cluster y = b) :
    cost length (liftClusters old route x y hx hy) + allowance x + allowance y ≤
      W + (route.length : ℝ) * (W + L) := by
  induction route generalizing x y with
  | nil _ =>
    change cost length (old x y _) + allowance x + allowance y ≤ W + (0 : ℕ) * (W+L)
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
    simp only [liftClusters,cost_append,cost,SelectedLinkWalk.length,Nat.cast_add,Nat.cast_one]
    nlinarith
  | backward e rest ih =>
    have hfirst := hold x (links.right e) hx
    have hg : gap (cluster x) ≤ W := by
      have h := (hgap.2 e (by simp [used])).2
      simpa [hx,projectLinks] using h
    have he := hlink e (by simp [used])
    have hr := ih ⟨hgap.1,fun f hf => hgap.2 f (by simp [used,hf])⟩
      (fun f hf => hlink f (by simp [used,hf])) (links.left e) y rfl hy
    simp only [liftClusters,cost_append,cost,SelectedLinkWalk.length,Nat.cast_add,Nat.cast_one]
    nlinarith

end SelectedLinkWalk
end BuyAtBulkTight.Spanner
