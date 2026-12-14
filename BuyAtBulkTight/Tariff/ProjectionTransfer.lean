import BuyAtBulkTight.Tariff.CloneGraph
import BuyAtBulkTight.Tariff.FiniteExpectation

/-!
# Universal tariff guarantees for the actual projected routings

The distribution and its copy marginals are fixed independently of the
tariff.  Projection and demand assignment are the explicit graph
constructions of `CloneGraph`, not extra assumptions on the output.
-/

noncomputable section
namespace BuyAtBulkTight.Tariff

open scoped BigOperators

variable {V I Ω : Type*} [DecidableEq V] [Fintype I] [Fintype Ω]
  (G : SimpleGraph V) (J : V → Type*) [∀ v, Fintype (J v)]
  (source target : I → Sigma J)
  (paths : Ω → ∀ i, (cloneGraph G J).Path (source i) (target i))
  (demand : I → ℝ) (anchor : ∀ v, J v) (hd : ∀ i, 0 ≤ demand i)
  (P : FiniteLaw Ω)

include anchor hd in
theorem projected_expect_le (v : V) {C : ℝ → ℝ}
    (h0 : C 0 = 0) (mono : MonotoneOn C (Set.Icc 0 (∑ i, demand i)))
    (subadditive : SubadditiveOn (∑ i, demand i) C) :
    P.expect (fun ω => C (projectedLoad G J source target (paths ω) demand v)) ≤
      ∑ j, P.expect (fun ω => C (rawLoad G J source target (paths ω) demand v j)) := by
  have hp := P.expect_mono (fun ω => projection_cost_le G J source target (paths ω)
    demand anchor hd v h0 mono subadditive)
  refine hp.trans_eq ?_
  unfold FiniteLaw.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

include anchor hd in
theorem concave_projection_transfer (v : V) (opening scale : J v → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (ho : ∀ j, 0 ≤ opening j) (hs0 : ∀ j, 0 ≤ scale j)
    (hsD : ∀ j, scale j ≤ ∑ i, demand i)
    (support : ∀ j, P.positive (fun ω => rawLoad G J source target (paths ω) demand v j) ≤ K * opening j)
    (mean : ∀ j, P.expect (fun ω => rawLoad G J source target (paths ω) demand v j) ≤
      (K * opening j) * scale j)
    {C : ℝ → ℝ} (h0 : C 0 = 0) (mono : MonotoneOn C (Set.Icc 0 (∑ i, demand i)))
    (concave : ConcaveOn ℝ (Set.Icc 0 (∑ i, demand i)) C) :
    P.expect (fun ω => C (projectedLoad G J source target (paths ω) demand v)) ≤
      K * ∑ j, opening j * C (scale j) := by
  refine (projected_expect_le G J source target paths demand anchor hd P v h0 mono
    (concave_subadditive concave h0)).trans ?_
  calc
    _ ≤ ∑ j, (K * opening j) * C (scale j) := by
      apply Finset.sum_le_sum
      intro j _
      exact P.concave_marginal_bound
        (fun ω => rawLoad_nonneg G J source target (paths ω) demand hd v j)
        (fun ω => rawLoad_le_total G J source target (paths ω) demand hd v j)
        (mul_nonneg hK (ho j)) (hs0 j) (hsD j) (support j) (mean j) h0 mono concave
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

include anchor hd in
theorem subadditive_projection_transfer (v : V) (opening scale : J v → ℝ) (K : ℝ)
    (hsD : ∀ j, scale j ≤ ∑ i, demand i)
    (positive_scale : ∀ j, opening j = 0 ∨ 0 < scale j)
    (support : ∀ j, P.positive (fun ω => rawLoad G J source target (paths ω) demand v j) ≤ K * opening j)
    (mean : ∀ j, P.expect (fun ω => rawLoad G J source target (paths ω) demand v j) ≤
      (K * opening j) * scale j)
    {C : ℝ → ℝ} (h0 : C 0 = 0) (mono : MonotoneOn C (Set.Icc 0 (∑ i, demand i)))
    (subadditive : SubadditiveOn (∑ i, demand i) C) :
    P.expect (fun ω => C (projectedLoad G J source target (paths ω) demand v)) ≤
      (2 * K) * ∑ j, opening j * C (scale j) := by
  refine (projected_expect_le G J source target paths demand anchor hd P v h0 mono subadditive).trans ?_
  calc
    _ ≤ ∑ j, (2 * (K * opening j)) * C (scale j) := by
      apply Finset.sum_le_sum
      intro j _
      rcases positive_scale j with hj | hj
      · have zero_event : P.positive (fun ω => rawLoad G J source target (paths ω) demand v j) = 0 := by
          apply le_antisymm
          · simpa only [hj, mul_zero] using support j
          · exact P.positive_nonneg _
        have cost_zero := P.expect_eq_zero_of_positive_eq_zero
          (fun ω => rawLoad_nonneg G J source target (paths ω) demand hd v j) zero_event h0
        change P.expect (C ∘ (fun ω => rawLoad G J source target (paths ω) demand v j)) ≤ _
        rw [cost_zero, hj]
        simp
      · exact P.subadditive_marginal_bound
          (fun ω => rawLoad_nonneg G J source target (paths ω) demand hd v j)
          (fun ω => rawLoad_le_total G J source target (paths ω) demand hd v j)
          hj (hsD j) (support j) (mean j) h0 mono subadditive
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

end BuyAtBulkTight.Tariff
