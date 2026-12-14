import BuyAtBulkTight.Spanner.WeightedLinkWalk

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner.SelectedLinkWalk
universe u v w
variable {V : Type u} {E : Type v} {E' : Type w}
  {links : LinkSystem V E} {links' : LinkSystem V E'}

def mapLinks (f : E → E')
    (hl : ∀ e, links'.left (f e) = links.left e)
    (hr : ∀ e, links'.right (f e) = links.right e) :
    {a b : V} → SelectedLinkWalk links a b → SelectedLinkWalk links' a b
  | _,_,.nil a => .nil a
  | _,_,.forward e rest =>
      (SelectedLinkWalk.forward (links := links') (f e) ((mapLinks f hl hr rest).cast (hr e).symm rfl)).cast (hl e) rfl
  | _,_,.backward e rest =>
      (SelectedLinkWalk.backward (links := links') (f e) ((mapLinks f hl hr rest).cast (hl e).symm rfl)).cast (hr e) rfl

@[simp] theorem used_mapLinks (f : E → E')
    (hl : ∀ e, links'.left (f e) = links.left e)
    (hr : ∀ e, links'.right (f e) = links.right e)
    {a b : V} (walk : SelectedLinkWalk links a b) :
    (walk.mapLinks f hl hr).used = walk.used.map f := by
  induction walk with
  | nil a => rfl
  | forward e rest ih => simp [mapLinks, used, ih]
  | backward e rest ih => simp [mapLinks, used, ih]

@[simp] theorem cost_mapLinks (f : E → E')
    (hl : ∀ e, links'.left (f e) = links.left e)
    (hr : ∀ e, links'.right (f e) = links.right e)
    (length : E' → ℝ) {a b : V} (walk : SelectedLinkWalk links a b) :
    cost length (walk.mapLinks f hl hr) = cost (length ∘ f) walk := by
  induction walk with
  | nil a => rfl
  | forward e rest ih => simp [mapLinks, cost, ih]
  | backward e rest ih => simp [mapLinks, cost, ih]

theorem usesOnly_mapLinks [DecidableEq E'] (f : E → E')
    (hl : ∀ e, links'.left (f e) = links.left e)
    (hr : ∀ e, links'.right (f e) = links.right e)
    {a b : V} {walk : SelectedLinkWalk links a b} {selected : Finset E}
    (h : walk.UsesOnly selected) :
    (walk.mapLinks f hl hr).UsesOnly (selected.image f) := by
  intro e he
  rw [used_mapLinks] at he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
  exact Finset.mem_image.mpr ⟨d,h d hd,rfl⟩

end BuyAtBulkTight.Spanner.SelectedLinkWalk
