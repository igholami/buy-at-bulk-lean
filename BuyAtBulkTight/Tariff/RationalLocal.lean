import BuyAtBulkTight.Tariff.RationalAllocation

/-! A rational local solution with the original request indexing. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff
open scoped BigOperators
attribute [local instance] Classical.propDecidable

structure RationalMenuSolution {h : ℕ} (z : Fin h → ℚ) (A : Type*) [Fintype A] where
  opening : A → ℚ
  usage : Fin h → A → ℚ
  opening_nonneg : ∀ a, 0 ≤ opening a
  usage_nonneg : ∀ i a, 0 ≤ usage i a
  capacity : ∀ i a, usage i a ≤ opening a
  throughput : ∀ i, ∑ a, usage i a = z i
  opening_total : ∑ a, opening a ≤ 1

namespace RationalMenuSolution
def cost {h : ℕ} {z : Fin h → ℚ} {A : Type*} [Fintype A]
    (s : RationalMenuSolution z A) (demand : Fin h → ℚ) (M : RationalMenu A) : ℚ :=
  ∑ a, (M.buying a * s.opening a + M.rental a * ∑ i, demand i * s.usage i a)
end RationalMenuSolution

def rationalGroup {J A : Type*} [Fintype J] (pick : J → A) (value : J → ℚ) (a : A) : ℚ :=
  ∑ j, if pick j = a then value j else 0

theorem rationalGroup_cast {J A : Type*} [Fintype J] (pick : J → A) (value : J → ℚ) (a : A) :
    (rationalGroup pick value a : ℝ) = groupAmount pick (fun j => (value j : ℝ)) a := by
  simp only [rationalGroup,groupAmount,Rat.cast_sum,apply_ite,Rat.cast_zero]

def rationalOpening {h : ℕ} {A : Type*} (z : Fin h → ℚ) (pick : Fin h → A) : A → ℚ :=
  rationalGroup pick (rationalWidth z)
def rationalUsage {h : ℕ} {A : Type*} (z : Fin h → ℚ) (pick : Fin h → A) (i : Fin h) : A → ℚ :=
  rationalGroup pick (fun j => if ((rationalLayerOrder z).symm i).val ≤ j.val then rationalWidth z j else 0)

namespace RationalAllocation
variable {h : ℕ} {A : Type*} [Fintype A] (z demand : Fin h → ℚ)
  (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (hd : ∀ i, 0 < demand i) (pick : Fin h → A)

theorem opening_cast (a : A) :
    (rationalOpening z pick a : ℝ) =
      ((rationalLayers z demand hz0 hz1 hd).menuAllocation pick).opening a := by
  rw [rationalOpening,rationalGroup_cast]
  simp only [rationalLayers.width_cast z demand hz0 hz1 hd]
  rfl

theorem usage_cast (i : Fin h) (a : A) :
    (rationalUsage z pick i a : ℝ) =
      ((rationalLayers z demand hz0 hz1 hd).menuAllocation pick).usage ((rationalLayerOrder z).symm i) a := by
  rw [rationalUsage,rationalGroup_cast]
  simp only [apply_ite,Rat.cast_zero,rationalLayers.width_cast z demand hz0 hz1 hd]
  rfl

def solution : RationalMenuSolution z A where
  opening := rationalOpening z pick
  usage := rationalUsage z pick
  opening_nonneg a := by
    have b := ((rationalLayers z demand hz0 hz1 hd).menuAllocation pick).opening_nonneg a
    rw [← opening_cast z demand hz0 hz1 hd pick] at b
    exact_mod_cast b
  usage_nonneg i a := by
    have b := ((rationalLayers z demand hz0 hz1 hd).menuAllocation pick).usage_nonneg ((rationalLayerOrder z).symm i) a
    rw [← usage_cast z demand hz0 hz1 hd pick] at b
    exact_mod_cast b
  capacity i a := by
    have b := ((rationalLayers z demand hz0 hz1 hd).menuAllocation pick).capacity ((rationalLayerOrder z).symm i) a
    rw [← usage_cast z demand hz0 hz1 hd pick,← opening_cast z demand hz0 hz1 hd pick] at b
    exact_mod_cast b
  throughput i := by
    have b := ((rationalLayers z demand hz0 hz1 hd).menuAllocation pick).throughput ((rationalLayerOrder z).symm i)
    have value : (rationalLayers z demand hz0 hz1 hd).throughput ((rationalLayerOrder z).symm i).val = (z i : ℝ) :=
      sortedLayers.throughput_rank _ _ _ _ _ i
    simp_rw [← usage_cast z demand hz0 hz1 hd pick,value] at b
    exact_mod_cast b
  opening_total := by
    have b := ((rationalLayers z demand hz0 hz1 hd).menuAllocation pick).opening_total
    simp_rw [← opening_cast z demand hz0 hz1 hd pick] at b
    exact_mod_cast b

end RationalAllocation
end BuyAtBulkTight.Tariff
