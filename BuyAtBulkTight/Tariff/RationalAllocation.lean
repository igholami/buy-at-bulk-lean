import BuyAtBulkTight.Tariff.SortedLayers
import BuyAtBulkTight.Tariff.QueryMenus
import Mathlib.Data.Rat.BigOperators

/-! Rational layer allocations attain the same exact local LP payment. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff
open scoped BigOperators
attribute [local instance] Classical.propDecidable

structure RationalMenu (A : Type*) where
  buying : A → ℚ
  rental : A → ℚ
  buying_nonneg : ∀ a, 0 ≤ buying a
  rental_nonneg : ∀ a, 0 ≤ rental a

namespace RationalMenu
variable {A : Type*} (M : RationalMenu A)
def toReal : FiniteMenu A where
  buying a := M.buying a
  rental a := M.rental a
  buying_nonneg a := by exact_mod_cast M.buying_nonneg a
  rental_nonneg a := by exact_mod_cast M.rental_nonneg a
def toIndexed [Fintype A] [Nonempty A] : IndexedMenu := IndexedMenu.ofFinite M.toReal
theorem toIndexed_value [Fintype A] [Nonempty A] {u : ℝ} (hu : 0 ≤ u) :
    M.toIndexed.value u = M.toReal.value u := IndexedMenu.ofFinite_value M.toReal hu
end RationalMenu

def rationalLayerOrder {h : ℕ} (z : Fin h → ℚ) : Equiv.Perm (Fin h) :=
  descendingOrder (fun i => (z i : ℝ))
def rationalAt {h : ℕ} (z : Fin h → ℚ) (n : ℕ) : ℚ :=
  if hn : n < h then z (rationalLayerOrder z ⟨n,hn⟩) else 0
def rationalWidth {h : ℕ} (z : Fin h → ℚ) (j : Fin h) : ℚ :=
  rationalAt z j.val - rationalAt z (j.val+1)

def rationalLayers {h : ℕ} (z demand : Fin h → ℚ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (hd : ∀ i, 0 < demand i) : ThroughputLayers h :=
  sortedLayers (fun i => (z i : ℝ)) (fun i => (demand i : ℝ))
    (fun i => by exact_mod_cast hz0 i) (fun i => by exact_mod_cast hz1 i) (fun i => by exact_mod_cast hd i)

namespace rationalLayers
variable {h : ℕ} (z demand : Fin h → ℚ)
  (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (hd : ∀ i, 0 < demand i)

theorem at_cast (n : ℕ) : (rationalAt z n : ℝ) = (rationalLayers z demand hz0 hz1 hd).throughput n := by
  unfold rationalAt rationalLayers sortedLayers rationalLayerOrder
  split_ifs <;> simp_all

theorem width_cast (j : Fin h) :
    (rationalWidth z j : ℝ) = (rationalLayers z demand hz0 hz1 hd).width j.val := by
  unfold rationalWidth ThroughputLayers.width
  rw [Rat.cast_sub,at_cast,at_cast]

end rationalLayers
end BuyAtBulkTight.Tariff
