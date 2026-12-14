import BuyAtBulkTight.Solver.SequentialInactiveCoordinates
import BuyAtBulkTight.Solver.SequentialGraphBridge
import BuyAtBulkTight.Solver.SequentialScaling
import BuyAtBulkTight.Solver.SequentialRestriction

/-! The compressed opening state has at most one entry per original paid
resource. Zero-preserving coefficient rounding and deletion do not enlarge
that index set. The bounds use the actual resource-to-subdivision-node map. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
attribute [local instance] Classical.propDecidable

namespace ResourceSystem
variable {R : Type} [Fintype R] {h : ℕ} {P : Fin h → Type}
  (S : ResourceSystem R h P)

theorem positiveResource_card_le_of_cover {A : Type} [Fintype A] (label : A → R)
    (covers : ∀ v, 0 < S.buying v → ∃ a, label a = v) :
    Fintype.card S.PositiveResource ≤ Fintype.card A := by
  let encode (v : S.PositiveResource) : A := Classical.choose (covers v.val v.property)
  have correct (v : S.PositiveResource) : label (encode v) = v.val :=
    Classical.choose_spec (covers v.val v.property)
  apply Fintype.card_le_of_injective encode
  intro u v equal
  apply Subtype.ext
  exact (correct u).symm.trans ((congrArg label equal).trans (correct v))

theorem positiveResource_card_le_of_zero_preserved {Q : Fin h → Type}
    (T : ResourceSystem R h Q)
    (preserved : ∀ v, S.buying v = 0 → T.buying v = 0) :
    Fintype.card T.PositiveResource ≤ Fintype.card S.PositiveResource := by
  let embed (v : T.PositiveResource) : S.PositiveResource := ⟨v.val, by
    by_contra nonpositive
    have zero : S.buying v.val = 0 :=
      le_antisymm (le_of_not_gt nonpositive) (S.buying_nonneg v.val)
    exact (ne_of_gt v.property) (preserved v.val zero)⟩
  apply Fintype.card_le_of_injective embed
  intro u v equal
  apply Subtype.ext
  exact congrArg (fun w : S.PositiveResource => w.val) equal

theorem rounded_positiveResource_card_le (Q : ℕ) (L : ℝ) :
    Fintype.card (S.rounded Q L).PositiveResource ≤ Fintype.card S.PositiveResource := by
  apply S.positiveResource_card_le_of_zero_preserved (S.rounded Q L)
  intro v zero
  simp [rounded, roundedCoefficient, Function.comp_def, zero]

theorem restricted_positiveResource_card_le (B : ℝ) :
    Fintype.card (S.restrictedSystem B).PositiveResource ≤
      Fintype.card S.PositiveResource := by
  apply S.positiveResource_card_le_of_zero_preserved (S.restrictedSystem B)
  intro v zero
  simp [restrictedSystem, zero]

theorem rounded_restricted_positiveResource_card_le (B : ℝ) (Q : ℕ) (L : ℝ) :
    Fintype.card ((S.restrictedSystem B).rounded Q L).PositiveResource ≤
      Fintype.card S.PositiveResource :=
  ((S.restrictedSystem B).rounded_positiveResource_card_le Q L).trans
    (S.restricted_positiveResource_card_le B)

end ResourceSystem

namespace GraphBridge
open BuyAtBulk BuyAtBulk.NodeReduction

theorem system_buying_eq_zero_off_resources (D : GraphData) (v : NodeReduction.Vertex D)
    (unassigned : ∀ a, resourceVertex D a ≠ v) : (system D).buying v = 0 := by
  change (nodeCost D D.buying v : ℝ) = 0
  simp [nodeCost, unassigned]

@[simp] theorem system_buying_leaf (D : GraphData) (i : Fin D.requestCount) (side : Bool) :
    (system D).buying (.leaf i side) = 0 := by
  exact system_buying_eq_zero_off_resources D _ (fun a => resourceVertex_ne_leaf D a i side)

theorem system_buying_nonedge (D : GraphData) (e : Sym2 D.Vertex)
    (nonedge : e ∉ D.graph.edgeSet) : (system D).buying (.edge e) = 0 := by
  apply system_buying_eq_zero_off_resources D
  intro a equal
  cases location : D.location a with
  | inl v => simp [resourceVertex, location] at equal
  | inr f =>
    have same : f = e := by simpa [resourceVertex, location] using equal
    have valid := D.location_valid a
    rw [location] at valid
    exact nonedge (same ▸ valid)

theorem system_positiveResource_cover (D : GraphData) (v : NodeReduction.Vertex D)
    (positive : 0 < (system D).buying v) : ∃ a, resourceVertex D a = v := by
  by_contra absent
  have zero := system_buying_eq_zero_off_resources D v (fun a equal => absent ⟨a, equal⟩)
  exact (ne_of_gt positive) zero

theorem system_positiveResource_card_le (D : GraphData) :
    Fintype.card (system D).PositiveResource ≤ D.resourceCount := by
  simpa only [Fintype.card_fin] using
    (system D).positiveResource_card_le_of_cover (resourceVertex D)
      (system_positiveResource_cover D)

theorem rounded_system_positiveResource_card_le (D : GraphData) (Q : ℕ) (L : ℝ) :
    Fintype.card ((system D).rounded Q L).PositiveResource ≤ D.resourceCount :=
  ((system D).rounded_positiveResource_card_le Q L).trans (system_positiveResource_card_le D)

theorem restricted_system_positiveResource_card_le (D : GraphData) (B : ℝ) :
    Fintype.card ((system D).restrictedSystem B).PositiveResource ≤ D.resourceCount :=
  ((system D).restricted_positiveResource_card_le B).trans (system_positiveResource_card_le D)

theorem rounded_restricted_system_positiveResource_card_le
    (D : GraphData) (B : ℝ) (Q : ℕ) (L : ℝ) :
    Fintype.card (((system D).restrictedSystem B).rounded Q L).PositiveResource ≤
      D.resourceCount :=
  ((system D).rounded_restricted_positiveResource_card_le B Q L).trans
    (system_positiveResource_card_le D)

end GraphBridge
end BuyAtBulkTight.Solver.Sequential
