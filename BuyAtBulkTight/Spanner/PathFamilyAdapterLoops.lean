import BuyAtBulkTight.Spanner.WeightedLinkWalk

set_option autoImplicit false

/-!
# Removing empty passages between equal points

Occurrence pairs that represent the same point need no available link.
This file gives the explicit removal of those loop steps, preserving both
endpoints and the exact cost when such steps are assigned zero cost.
-/

namespace BuyAtBulkTight.Spanner

namespace LinkSystem

variable {V E : Type} [DecidableEq V] (links : LinkSystem V E)

def withoutLoopCost (charge : E → ℝ) (e : E) : ℝ :=
  if links.left e = links.right e then 0 else charge e

def withoutLoops (selected : Finset E) : Finset E :=
  selected.filter (fun e => links.left e ≠ links.right e)

theorem sum_withoutLoops (selected : Finset E) (charge : E → ℝ) :
    (∑ e ∈ links.withoutLoops selected, charge e) =
      ∑ e ∈ selected, links.withoutLoopCost charge e := by
  rw [withoutLoops, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : links.left e = links.right e <;> simp [withoutLoopCost, he]

end LinkSystem

namespace SelectedLinkWalk

variable {V E : Type} [DecidableEq V] {links : LinkSystem V E}

def eraseLoops : {s t : V} → SelectedLinkWalk links s t → SelectedLinkWalk links s t
  | _, _, .nil v => .nil v
  | _, _, .forward e rest =>
      if h : links.left e = links.right e then (eraseLoops rest).cast h.symm rfl
      else .forward e (eraseLoops rest)
  | _, _, .backward e rest =>
      if h : links.left e = links.right e then (eraseLoops rest).cast h rfl
      else .backward e (eraseLoops rest)

theorem used_eraseLoops {s t : V} (w : SelectedLinkWalk links s t) :
    w.eraseLoops.used = w.used.filter (fun e => links.left e ≠ links.right e) := by
  induction w with
  | nil v => rfl
  | forward e rest ih =>
    by_cases he : links.left e = links.right e
    · simp [eraseLoops, he, used_cast, used, ih]
    · simp [eraseLoops, he, used, ih]
  | backward e rest ih =>
    by_cases he : links.left e = links.right e
    · simp [eraseLoops, he, used_cast, used, ih]
    · simp [eraseLoops, he, used, ih]

theorem eraseLoops_supported {s t : V} (w : SelectedLinkWalk links s t)
    (selected : Finset E) (hw : w.UsesOnly selected) :
    w.eraseLoops.UsesOnly (links.withoutLoops selected) := by
  intro e he
  rw [used_eraseLoops] at he
  have he' := List.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hw e he'.1, of_decide_eq_true he'.2⟩

theorem cost_eraseLoops (charge : E → ℝ) {s t : V}
    (w : SelectedLinkWalk links s t) :
    cost charge w.eraseLoops = cost (links.withoutLoopCost charge) w := by
  induction w with
  | nil v => rfl
  | forward e rest ih =>
    by_cases he : links.left e = links.right e
    · simp [eraseLoops, he, cost, ih, LinkSystem.withoutLoopCost]
    · simp [eraseLoops, he, cost, ih, LinkSystem.withoutLoopCost]
  | backward e rest ih =>
    by_cases he : links.left e = links.right e
    · simp [eraseLoops, he, cost, ih, LinkSystem.withoutLoopCost]
    · simp [eraseLoops, he, cost, ih, LinkSystem.withoutLoopCost]

end SelectedLinkWalk
end BuyAtBulkTight.Spanner
