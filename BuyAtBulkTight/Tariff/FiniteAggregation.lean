import BuyAtBulkTight.Tariff.FiniteExpectation
import Mathlib.Data.Finset.Max

/-! Summing resource bounds and selecting a cheapest member of a finite law. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.FiniteLaw
open scoped BigOperators
variable {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)

theorem expect_const (c : ℝ) : P.expect (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul,P.total,one_mul]

theorem expect_sum {A : Type*} [Fintype A] (X : A → Ω → ℝ) :
    P.expect (fun ω => ∑ a, X a ω) = ∑ a, P.expect (X a) := by
  unfold expect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem exists_le_expect [Nonempty Ω] (X : Ω → ℝ) : ∃ ω, X ω ≤ P.expect X := by
  classical
  obtain ⟨ω,_,hmin⟩ := (Finset.univ : Finset Ω).exists_min_image X Finset.univ_nonempty
  have b := P.expect_mono (fun σ => hmin σ (Finset.mem_univ _))
  rw [P.expect_const] at b
  exact ⟨ω,b⟩

end BuyAtBulkTight.Tariff.FiniteLaw
