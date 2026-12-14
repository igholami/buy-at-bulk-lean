import BuyAtBulkTight.Tariff.MenuDual

/-! A layer allocation attaining the exact local menu LP benchmark. -/
noncomputable section
namespace BuyAtBulkTight.Tariff
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def groupAmount {J A : Type*} [Fintype J] (pick : J → A) (value : J → ℝ) (a : A) : ℝ :=
  ∑ j, if pick j = a then value j else 0

theorem groupAmount_nonneg {J A : Type*} [Fintype J] (pick : J → A) (value : J → ℝ)
    (hvalue : ∀ j, 0 ≤ value j) (a : A) : 0 ≤ groupAmount pick value a := by
  apply Finset.sum_nonneg
  intro j _
  split_ifs <;> first | exact hvalue j | exact le_rfl

theorem groupAmount_mono {J A : Type*} [Fintype J] (pick : J → A) (x y : J → ℝ)
    (hxy : ∀ j, x j ≤ y j) (a : A) : groupAmount pick x a ≤ groupAmount pick y a := by
  apply Finset.sum_le_sum
  intro j _
  by_cases h : pick j = a <;> simp only [h, ite_true, ite_false] <;> first | exact hxy j | exact le_rfl

theorem groupAmount_total {J A : Type*} [Fintype J] [Fintype A]
    (pick : J → A) (value : J → ℝ) : (∑ a, groupAmount pick value a) = ∑ j, value j := by
  classical
  unfold groupAmount
  rw [Finset.sum_comm]
  simp

theorem groupAmount_weighted {J A : Type*} [Fintype J] [Fintype A]
    (pick : J → A) (value : J → ℝ) (weight : A → ℝ) :
    (∑ a, weight a * groupAmount pick value a) = ∑ j, weight (pick j) * value j := by
  classical
  unfold groupAmount
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_ite, eq_comm]

namespace ThroughputLayers
variable {h : ℕ} (L : ThroughputLayers h) {A : Type*} [Fintype A]

theorem first_le_one : L.throughput 0 ≤ 1 := by
  by_cases hh : h = 0
  · simpa [hh] using L.terminal.le.trans (show (0 : ℝ) ≤ 1 by norm_num)
  · exact L.bounded 0 (Nat.pos_of_ne_zero hh)

def menuAllocation (pick : Fin h → A) : LocalMenuSolution L A where
  opening := groupAmount pick (fun j => L.width j.val)
  usage i := groupAmount pick (fun j => L.usage i.val j.val)
  opening_nonneg := groupAmount_nonneg pick _ (fun j => L.width_nonneg j.isLt)
  usage_nonneg i := groupAmount_nonneg pick _ (fun j => L.usage_nonneg j.isLt)
  capacity i := groupAmount_mono pick _ _ (fun j => L.usage_le_width j.isLt)
  throughput i := by
    rw [groupAmount_total]
    simpa only [Finset.sum_range] using L.sum_usage i.isLt
  opening_total := by
    rw [groupAmount_total]
    have total : (∑ j : Fin h, L.width j.val) = L.throughput 0 := by
      simpa only [Finset.sum_range] using L.sum_width
    rw [total]
    exact L.first_le_one

theorem menuAllocation_load (pick : Fin h → A) (a : A) :
    (∑ i : Fin h, L.demand i.val * (L.menuAllocation pick).usage i a) =
      groupAmount pick (fun j => L.width j.val * L.load j.val) a := by
  change (∑ i : Fin h, L.demand i.val * groupAmount pick (fun j => L.usage i.val j.val) a) = _
  have total : ∀ j : Fin h, (∑ i : Fin h, L.demand i.val * L.usage i.val j.val) =
      L.width j.val * L.load j.val := by
    intro j
    simpa only [Finset.sum_range] using L.fractional_load j.isLt
  calc
    _ = groupAmount pick (fun j => ∑ i : Fin h, L.demand i.val * L.usage i.val j.val) a := by
      unfold groupAmount
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : pick j = a <;> simp [hj, mul_ite]
    _ = _ := by simp_rw [total]

theorem menuAllocation_cost (pick : Fin h → A) (buy rent : A → ℝ) {C : ℝ → ℝ}
    (attains : ∀ j : Fin h, C (L.load j.val) = buy (pick j) + rent (pick j) * L.load j.val) :
    (L.menuAllocation pick).cost buy rent = L.payment C := by
  unfold LocalMenuSolution.cost
  simp_rw [L.menuAllocation_load]
  change (∑ a, (buy a * groupAmount pick (fun j => L.width j.val) a +
    rent a * groupAmount pick (fun j => L.width j.val * L.load j.val) a)) = _
  rw [Finset.sum_add_distrib, groupAmount_weighted, groupAmount_weighted,
    ← Finset.sum_add_distrib]
  unfold payment
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [attains]
  ring

/-- Exact local LP optimization: an explicit optimum is attained by
assigning each layer to a minimizing affine option. -/
theorem menu_lp_exact (buy rent : A → ℝ) {C : ℝ → ℝ} (h0 : C 0 = 0)
    (concave : ConcaveOn ℝ (Set.Icc 0 (demandPrefix L.demand h)) C)
    (line : ∀ a u, 0 ≤ u → u ≤ demandPrefix L.demand h → C u ≤ buy a + rent a * u)
    (attains : ∀ j : Fin h, ∃ a, C (L.load j.val) = buy a + rent a * L.load j.val) :
    ∃ optimum : LocalMenuSolution L A, optimum.cost buy rent = L.payment C ∧
      ∀ other : LocalMenuSolution L A, L.payment C ≤ other.cost buy rent := by
  let pick := fun j => Classical.choose (attains j)
  refine ⟨L.menuAllocation pick, ?_, ?_⟩
  · exact L.menuAllocation_cost pick buy rent (fun j => Classical.choose_spec (attains j))
  · intro other
    exact L.menu_payment_lower other h0 concave buy rent line

end ThroughputLayers
end BuyAtBulkTight.Tariff
