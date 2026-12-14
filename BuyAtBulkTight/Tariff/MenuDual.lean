import BuyAtBulkTight.Tariff.Diminishing
import Mathlib.Algebra.BigOperators.Fin

/-!
# The exact local menu LP: the lower bound

Successive concave cost increments give an explicit feasible dual
inequality.  The proof applies to every feasible opening/usage matrix;
it does not assume that a layer allocation is optimal.
-/

noncomputable section
namespace BuyAtBulkTight.Tariff

open scoped BigOperators

structure LocalMenuSolution {h : ℕ} (L : ThroughputLayers h) (A : Type*) [Fintype A] where
  opening : A → ℝ
  usage : Fin h → A → ℝ
  opening_nonneg : ∀ a, 0 ≤ opening a
  usage_nonneg : ∀ i a, 0 ≤ usage i a
  capacity : ∀ i a, usage i a ≤ opening a
  throughput : ∀ i, ∑ a, usage i a = L.throughput i.val
  opening_total : ∑ a, opening a ≤ 1

namespace LocalMenuSolution

variable {h : ℕ} {L : ThroughputLayers h} {A : Type*} [Fintype A]

def cost (S : LocalMenuSolution L A) (buy rent : A → ℝ) : ℝ :=
  ∑ a, (buy a * S.opening a + rent a * ∑ i : Fin h, L.demand i.val * S.usage i a)

end LocalMenuSolution

namespace ThroughputLayers

variable {h : ℕ} (L : ThroughputLayers h) {C : ℝ → ℝ}

def excess (rent : ℝ) (i : Fin h) : ℝ :=
  if rent * L.demand i.val < L.increment C i.val then L.increment C i.val - rent * L.demand i.val else 0

theorem excess_nonneg (rent : ℝ) (i : Fin h) : 0 ≤ L.excess (C := C) rent i := by
  unfold excess
  split_ifs with h
  · exact sub_nonneg.mpr h.le
  · exact le_rfl

theorem increment_le_rental_excess (rent : ℝ) (i : Fin h) :
    L.increment C i.val ≤ rent * L.demand i.val + L.excess (C := C) rent i := by
  unfold excess
  split_ifs with h <;> linarith

theorem excess_sum_le (h0 : C 0 = 0)
    (concave : ConcaveOn ℝ (Set.Icc 0 (demandPrefix L.demand h)) C)
    (buy rent : ℝ)
    (line : ∀ u, 0 ≤ u → u ≤ demandPrefix L.demand h → C u ≤ buy + rent * u) :
    (∑ i : Fin h, L.excess (C := C) rent i) ≤ buy := by
  classical
  let S := (Finset.univ : Finset (Fin h)).filter
    (fun i => rent * L.demand i.val < L.increment C i.val)
  have demand0 : 0 ≤ ∑ i ∈ S, L.demand i.val :=
    Finset.sum_nonneg (fun i _ => (L.demand_pos i.val i.isLt).le)
  have demand_bound : (∑ i ∈ S, L.demand i.val) ≤ demandPrefix L.demand h := by
    unfold demandPrefix
    rw [Finset.sum_range]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => (L.demand_pos i.val i.isLt).le)
  have subset := L.subset_increments_fin h0 concave S
  have tariff := line _ demand0 demand_bound
  have expansion : (∑ i : Fin h, L.excess (C := C) rent i) =
      (∑ i ∈ S, L.increment C i.val) - rent * ∑ i ∈ S, L.demand i.val := by
    unfold excess
    rw [← Finset.sum_filter]
    change (∑ i ∈ S, (L.increment C i.val - rent * L.demand i.val)) = _
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  linarith

theorem option_dual_bound {A : Type*} [Fintype A] (S : LocalMenuSolution L A)
    (h0 : C 0 = 0) (concave : ConcaveOn ℝ (Set.Icc 0 (demandPrefix L.demand h)) C)
    (buy rent : A → ℝ)
    (line : ∀ a u, 0 ≤ u → u ≤ demandPrefix L.demand h → C u ≤ buy a + rent a * u)
    (a : A) :
    (∑ i : Fin h, L.increment C i.val * S.usage i a) ≤
      buy a * S.opening a + rent a * ∑ i : Fin h, L.demand i.val * S.usage i a := by
  have pointwise : ∀ i : Fin h, L.increment C i.val * S.usage i a ≤
      rent a * (L.demand i.val * S.usage i a) + L.excess (C := C) (rent a) i * S.opening a := by
    intro i
    have first := mul_le_mul_of_nonneg_right (L.increment_le_rental_excess (C := C) (rent a) i) (S.usage_nonneg i a)
    have second := mul_le_mul_of_nonneg_left (S.capacity i a) (L.excess_nonneg (C := C) (rent a) i)
    nlinarith
  calc
    _ ≤ ∑ i : Fin h, (rent a * (L.demand i.val * S.usage i a) +
        L.excess (C := C) (rent a) i * S.opening a) :=
      Finset.sum_le_sum (fun i _ => pointwise i)
    _ = rent a * (∑ i : Fin h, L.demand i.val * S.usage i a) +
        (∑ i : Fin h, L.excess (C := C) (rent a) i) * S.opening a := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (L.excess_sum_le h0 concave (buy a) (rent a) (line a))
        (S.opening_nonneg a)
      linarith

/-- Every feasible local menu LP solution pays at least the layer benchmark. -/
theorem menu_payment_lower {A : Type*} [Fintype A] (S : LocalMenuSolution L A)
    (h0 : C 0 = 0) (concave : ConcaveOn ℝ (Set.Icc 0 (demandPrefix L.demand h)) C)
    (buy rent : A → ℝ)
    (line : ∀ a u, 0 ≤ u → u ≤ demandPrefix L.demand h → C u ≤ buy a + rent a * u) :
    L.payment C ≤ S.cost buy rent := by
  rw [L.payment_increment_identity h0, Finset.sum_range]
  calc
    _ = ∑ a, ∑ i : Fin h, L.increment C i.val * S.usage i a := by
      simp_rw [← S.throughput, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum (fun a _ => L.option_dual_bound S h0 concave buy rent line a)

end ThroughputLayers
end BuyAtBulkTight.Tariff
