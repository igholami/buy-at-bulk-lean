import BuyAtBulkTight.Tariff.FiniteMenu
import BuyAtBulkTight.Tariff.QuerySet

/-! The affine menu obtained from queried subadditive traffic costs. -/
noncomputable section
namespace BuyAtBulkTight.Tariff
open scoped BigOperators

variable (Q : Finset ℝ) {D : ℝ} {C : ℝ → ℝ}
  (positive : ∀ t ∈ Q, 0 < t) (bounded : ∀ t ∈ Q, t ≤ D)
  (h0 : C 0 = 0) (mono : MonotoneOn C (Set.Icc 0 D))

def subadditiveQueryMenu : FiniteMenu {t : ℝ // t ∈ Q} where
  buying t := C t.val
  rental t := C t.val / t.val
  buying_nonneg t := by
    have h := mono ⟨le_rfl, (positive _ t.property).le.trans (bounded _ t.property)⟩
      ⟨(positive _ t.property).le, bounded _ t.property⟩ (positive _ t.property).le
    simpa only [h0] using h
  rental_nonneg t := by
    apply div_nonneg _ (positive _ t.property).le
    have h := mono ⟨le_rfl, (positive _ t.property).le.trans (bounded _ t.property)⟩
      ⟨(positive _ t.property).le, bounded _ t.property⟩ (positive _ t.property).le
    simpa only [h0] using h

variable [Nonempty {t : ℝ // t ∈ Q}]

theorem subadditiveQueryMenu_dominates (subadditive : SubadditiveOn D C)
    {u : ℝ} (hu : 0 ≤ u) (huD : u ≤ D) :
    C u ≤ (subadditiveQueryMenu Q positive bounded h0 mono).value u := by
  classical
  by_cases hu0 : u = 0
  · simp [hu0, h0]
  · simp only [FiniteMenu.value, ite_eq_right hu0]
    apply Finset.le_inf'
    intro t _
    have hp := subadditive_piece_bound subadditive h0 mono hu huD
      (positive _ t.property) (bounded _ t.property)
    have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    simp only [ite_eq_left hup] at hp
    change C u ≤ C t.val + (C t.val / t.val) * u
    nlinarith [show C t.val * (1 + u / t.val) = C t.val + C t.val / t.val * u by ring]

theorem subadditiveQueryMenu_approx {u eps : ℝ} (hu : 0 ≤ u) (huD : u ≤ D)
    (near : ∃ t ∈ Q, t ≤ u ∧ u ≤ (1 + eps) * t) :
    (subadditiveQueryMenu Q positive bounded h0 mono).value u ≤ (2 + eps) * C u := by
  obtain ⟨t, ht, htu, hut⟩ := near
  let a : {t : ℝ // t ∈ Q} := ⟨t, ht⟩
  have ht0 := positive t ht
  have CtCu : C t ≤ C u := mono ⟨ht0.le, bounded t ht⟩ ⟨hu, huD⟩ htu
  have Cu0 : 0 ≤ C u := by
    have h := mono ⟨le_rfl, hu.trans huD⟩ ⟨hu, huD⟩ hu
    simpa only [h0] using h
  have ratio : u / t ≤ 1 + eps := (div_le_iff₀ ht0).mpr hut
  calc
    _ ≤ (subadditiveQueryMenu Q positive bounded h0 mono).line a u :=
      FiniteMenu.value_le_line _ a hu
    _ = C t * (1 + u / t) := by dsimp [subadditiveQueryMenu, FiniteMenu.line, a]; ring
    _ ≤ C u * (1 + u / t) := mul_le_mul_of_nonneg_right CtCu (by positivity)
    _ ≤ C u * (2 + eps) := mul_le_mul_of_nonneg_left (by linarith) Cu0
    _ = _ := mul_comm _ _

end BuyAtBulkTight.Tariff
