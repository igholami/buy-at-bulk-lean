import BuyAtBulkTight.Rounding.NetworkCost
import BuyAtBulkTight.Spanner.WeightedLinkWalk

/-! Support containment for concrete realizations of selected-link walks. -/
noncomputable section
namespace BuyAtBulkTight.Rounding

open SimpleGraph BuyAtBulkTight.Spanner
variable {V C E : Type*} [DecidableEq V] {G : SimpleGraph V}

def WalkSupported (bought : Finset V) {s t : V} (w : G.Walk s t) : Prop :=
  ∀ v ∈ w.support, v ∈ bought

theorem WalkSupported.mono {S T : Finset V} {s t : V} {w : G.Walk s t}
    (hw : WalkSupported S w) (hst : S ⊆ T) : WalkSupported T w :=
  fun v hv => hst (hw v hv)

theorem WalkSupported.append {S : Finset V} {s t z : V}
    {w : G.Walk s t} {w' : G.Walk t z}
    (hw : WalkSupported S w) (hw' : WalkSupported S w') :
    WalkSupported S (w.append w') := by
  intro v hv
  rw [SimpleGraph.Walk.mem_support_append_iff] at hv
  exact hv.elim (hw v) (hw' v)

theorem WalkSupported.reverse {S : Finset V} {s t : V} {w : G.Walk s t}
    (hw : WalkSupported S w) : WalkSupported S w.reverse := by
  intro v hv
  exact hw v (by simpa using hv)

theorem WalkSupported.copy {S : Finset V} {s t s' t' : V} {w : G.Walk s t}
    (hw : WalkSupported S w) (hs : s = s') (ht : t = t') :
    WalkSupported S (w.copy hs ht) := by
  subst s'
  subst t'
  exact hw

theorem WalkSupported.toPath {S : Finset V} {s t : V} {w : G.Walk s t}
    (hw : WalkSupported S w) : WalkSupported S w.toPath.val :=
  fun v hv => hw v (w.support_toPath_subset_support hv)

theorem realize_supported {links : LinkSystem C E} (point : C → V)
    (selected : Finset E)
    (edgeWalk : ∀ e ∈ selected, G.Walk (point (links.left e)) (point (links.right e)))
    (S : Finset V) (hpoints : ∀ c, point c ∈ S)
    (hedges : ∀ e he, WalkSupported S (edgeWalk e he))
    {s t : C} (w : SelectedLinkWalk links s t) (hs : w.UsesOnly selected) :
    WalkSupported S (w.realize G point selected edgeWalk hs) := by
  induction w with
  | nil c =>
    intro v hv
    simp only [SelectedLinkWalk.realize, SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact hv ▸ hpoints c
  | forward e rest ih =>
    exact (hedges e _).append (ih _)
  | backward e rest ih =>
    exact (hedges e _).reverse.append (ih _)

end BuyAtBulkTight.Rounding
