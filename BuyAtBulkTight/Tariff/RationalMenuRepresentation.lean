import BuyAtBulkTight.Tariff.RationalQueries
import BuyAtBulkTight.Tariff.QueryMenus

set_option autoImplicit false

/-! Exact rational representations of the actual queried affine menus. -/
noncomputable section
namespace BuyAtBulkTight.Tariff

namespace FiniteMenu
variable {A B : Type*}

def RationalCoefficients (M : FiniteMenu A) : Prop :=
  ∀ a, IsRational (M.buying a) ∧ IsRational (M.rental a)

theorem ext_coefficients (M N : FiniteMenu A)
    (buying : M.buying = N.buying) (rental : M.rental = N.rental) : M = N := by
  cases M
  cases N
  cases buying
  cases rental
  rfl

theorem rational_scale (M : FiniteMenu A) (hM : M.RationalCoefficients)
    (r : ℝ) (hr : 0 ≤ r) (hrational : IsRational r) :
    (M.scale r hr).RationalCoefficients :=
  fun a => ⟨hrational.mul (hM a).1, hrational.mul (hM a).2⟩

theorem rational_reindex (M : FiniteMenu A) (hM : M.RationalCoefficients) (e : B ≃ A) :
    (M.reindex e).RationalCoefficients := fun b => hM (e b)

end FiniteMenu

namespace RationalMenu
variable {A : Type*}

def fromReal (M : FiniteMenu A) (rational : M.RationalCoefficients) : RationalMenu A where
  buying a := Classical.choose (rational a).1
  rental a := Classical.choose (rational a).2
  buying_nonneg a := by
    have h : (0 : ℝ) ≤ (Classical.choose (rational a).1 : ℚ) := by
      rw [Classical.choose_spec (rational a).1]
      exact M.buying_nonneg a
    exact_mod_cast h
  rental_nonneg a := by
    have h : (0 : ℝ) ≤ (Classical.choose (rational a).2 : ℚ) := by
      rw [Classical.choose_spec (rational a).2]
      exact M.rental_nonneg a
    exact_mod_cast h

@[simp] theorem fromReal_toReal (M : FiniteMenu A) (rational : M.RationalCoefficients) :
    (fromReal M rational).toReal = M := by
  apply FiniteMenu.ext_coefficients
  · funext a
    exact Classical.choose_spec (rational a).1
  · funext a
    exact Classical.choose_spec (rational a).2

end RationalMenu

structure RationalIndexedMenu where
  count : ℕ
  positive : 0 < count
  menu : RationalMenu (Fin count)

namespace RationalIndexedMenu
instance (M : RationalIndexedMenu) : Nonempty (Fin M.count) := ⟨⟨0, M.positive⟩⟩

def value (M : RationalIndexedMenu) (u : ℝ) : ℝ := M.menu.toReal.value u

def ofFinite {A : Type*} [Fintype A] [Nonempty A] (M : FiniteMenu A)
    (rational : M.RationalCoefficients) : RationalIndexedMenu where
  count := Fintype.card A
  positive := Fintype.card_pos
  menu := RationalMenu.fromReal (M.reindex (Fintype.equivFin A).symm)
    (M.rational_reindex rational (Fintype.equivFin A).symm)

@[simp] theorem ofFinite_count {A : Type*} [Fintype A] [Nonempty A] (M : FiniteMenu A)
    (rational : M.RationalCoefficients) : (ofFinite M rational).count = Fintype.card A := rfl

theorem ofFinite_value {A : Type*} [Fintype A] [Nonempty A] (M : FiniteMenu A)
    (rational : M.RationalCoefficients) {u : ℝ} (hu : 0 ≤ u) :
    (ofFinite M rational).value u = M.value u := by
  unfold value ofFinite
  rw [RationalMenu.fromReal_toReal]
  exact M.reindex_value (Fintype.equivFin A).symm hu

end RationalIndexedMenu

theorem segmentMenu_rational (S : Finset ℝ) {D : ℝ} {C : ℝ → ℝ}
    (bounds : ∀ t ∈ S, 0 ≤ t ∧ t ≤ D) (h0 : C 0 = 0)
    (mono : MonotoneOn C (Set.Icc 0 D)) (concave : ConcaveOn ℝ (Set.Icc 0 D) C)
    (knotsRational : ∀ t ∈ S, IsRational t)
    (valuesRational : ∀ t ∈ S, IsRational (C t)) :
    (segmentMenu S bounds h0 mono concave).RationalCoefficients := by
  intro p
  have ha := knotsRational p.left p.left_mem
  have hb := knotsRational p.right p.right_mem
  have hCa := valuesRational p.left p.left_mem
  have hCb := valuesRational p.right p.right_mem
  exact ⟨((hb.mul hCa).sub (ha.mul hCb)).div (hb.sub ha),
    (hCb.sub hCa).div (hb.sub ha)⟩

theorem subadditiveQueryMenu_rational (Q : Finset ℝ) {D : ℝ} {C : ℝ → ℝ}
    (positive : ∀ t ∈ Q, 0 < t) (bounded : ∀ t ∈ Q, t ≤ D)
    (h0 : C 0 = 0) (mono : MonotoneOn C (Set.Icc 0 D))
    (pointsRational : ∀ t ∈ Q, IsRational t)
    (valuesRational : ∀ t ∈ Q, IsRational (C t)) :
    (subadditiveQueryMenu Q positive bounded h0 mono).RationalCoefficients := by
  intro t
  exact ⟨valuesRational t.val t.property,
    (valuesRational t.val t.property).div (pointsRational t.val t.property)⟩

end BuyAtBulkTight.Tariff
