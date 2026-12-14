import BuyAtBulkTight.Tariff.CableApproximation
import BuyAtBulkTight.Tariff.RationalMenuRepresentation

/-! Rational cable inputs and their exact affine-menu representation. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff

structure RationalCableMenu (A : Type*) where
  buying : A → ℚ
  capacity : A → ℚ
  buying_nonneg : ∀ a, 0 ≤ buying a
  capacity_pos : ∀ a, 0 < capacity a

namespace RationalCableMenu
variable {A : Type*} (C : RationalCableMenu A)

def toReal : CableMenu A where
  buying a := C.buying a
  capacity a := C.capacity a
  buying_nonneg a := by exact_mod_cast C.buying_nonneg a
  capacity_pos a := by exact_mod_cast C.capacity_pos a

def affine : RationalMenu A where
  buying := C.buying
  rental a := C.buying a / C.capacity a
  buying_nonneg := C.buying_nonneg
  rental_nonneg a := div_nonneg (C.buying_nonneg a) (C.capacity_pos a).le

theorem affine_toReal : C.affine.toReal = C.toReal.menu := by
  apply FiniteMenu.ext_coefficients
  · rfl
  · funext a
    exact Rat.cast_div _ _

end RationalCableMenu
end BuyAtBulkTight.Tariff
