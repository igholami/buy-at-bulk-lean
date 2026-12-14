import BuyAtBulkTight.Tariff.RationalMenuRepresentation

/-! The actual affine coefficients use only the queried tariff values. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff

theorem segmentMenu_query_determined (S : Finset ℝ) {D : ℝ} {C E : ℝ → ℝ}
    (bounds : ∀ t ∈ S, 0 ≤ t ∧ t ≤ D) (c0 : C 0 = 0) (e0 : E 0 = 0)
    (cm : MonotoneOn C (Set.Icc 0 D)) (em : MonotoneOn E (Set.Icc 0 D))
    (cc : ConcaveOn ℝ (Set.Icc 0 D) C) (ec : ConcaveOn ℝ (Set.Icc 0 D) E)
    (agree : ∀ t ∈ S, C t = E t) :
    segmentMenu S bounds c0 cm cc = segmentMenu S bounds e0 em ec := by
  apply FiniteMenu.ext_coefficients
  · funext p
    change secantIntercept C p.left p.right = secantIntercept E p.left p.right
    unfold secantIntercept
    rw [agree _ p.left_mem,agree _ p.right_mem]
  · funext p
    change secantSlope C p.left p.right = secantSlope E p.left p.right
    unfold secantSlope
    rw [agree _ p.left_mem,agree _ p.right_mem]

theorem subadditiveMenu_query_determined (Q : Finset ℝ) {D : ℝ} {C E : ℝ → ℝ}
    (positive : ∀ t ∈ Q, 0 < t) (bounded : ∀ t ∈ Q, t ≤ D)
    (c0 : C 0 = 0) (e0 : E 0 = 0)
    (cm : MonotoneOn C (Set.Icc 0 D)) (em : MonotoneOn E (Set.Icc 0 D))
    (agree : ∀ t ∈ Q, C t = E t) :
    subadditiveQueryMenu Q positive bounded c0 cm = subadditiveQueryMenu Q positive bounded e0 em := by
  apply FiniteMenu.ext_coefficients
  · funext t
    exact agree t.val t.property
  · funext t
    exact congrArg (fun x => x / t.val) (agree t.val t.property)

end BuyAtBulkTight.Tariff
