import BuyAtBulkTight.Rounding.ConditionalObjective
import BuyAtBulkTight.Rounding.SpannerAdapter

/-! The objective rounding theorem with every construction premise
discharged by the finite LP preprocessing and the constructed spanner. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type}

theorem objective_rounding (lp : FinitePathLP G (Fin h) P)
    (H J : ℕ) (hB : 0 < lp.buyingBudget) (hh : 0 < h) (hJ : 0 < J)
    (hJH : 2 * J + 1 ≤ H) (hHJ : H ≤ 2 * J + 2)
    (hpower : (2 * h : ℝ) ≤ (2 : ℝ) ^ H)
    (weight : Fin h → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    ∃ out : IntegralOutput lp, out.objective weight ≤
      (342 / 5 : ℝ) * H * (lp.buyingBudget + fractionalRental lp weight) ∧
      ∀ i, lp.fractionalLength i = 0 → walkCost lp.length (out.path i).val = 0 := by
  apply conditional_objective_rounding lp H J hB hh hJ hJH hHJ hpower weight hw
  intro ρ prep shift hshift _
  exact prep.objective_certificate_exists shift hshift weight hw

#print axioms objective_rounding

end BuyAtBulkTight.Rounding
