import BuyAtBulkTight.Rounding.SupportedOutput
import BuyAtBulkTight.Rounding.Simultaneous
import BuyAtBulkTight.Rounding.Objective

/-! The large-instance theorems with explicit positive-flow source
support and, for the objective guarantee, every zero-length request. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type}

theorem supported_simultaneous_rounding (lp : FinitePathLP G (Fin h) P)
    (H J : ℕ) (hB : 0 < lp.buyingBudget) (hh : 0 < h) (hJ : 0 < J)
    (hJH : 2 * J + 1 ≤ H) (hHJ : H ≤ 2 * J + 2)
    (hpower : (2 * h : ℝ) ≤ (2 : ℝ) ^ H) :
    ∃ out : IntegralOutput lp, out.SourceSupported ∧
      out.buying ≤ (603 / 5 : ℝ) * H * lp.buyingBudget ∧
      ∀ i, walkCost lp.length (out.path i).val ≤
        (603 / 5 : ℝ) * H * lp.fractionalLength i := by
  obtain ⟨out, hbuy, hlength⟩ := simultaneous_rounding lp.restrictPositive H J hB hh hJ hJH hHJ hpower
  refine ⟨out.liftPositive, out.liftPositive_sourceSupported, ?_, ?_⟩
  · exact out.liftPositive_buying.trans hbuy
  · intro i
    rw [out.liftPositive_length i]
    exact (hlength i).trans_eq (by rw [lp.restrictPositive_fractionalLength i])

theorem supported_objective_rounding (lp : FinitePathLP G (Fin h) P)
    (H J : ℕ) (hB : 0 < lp.buyingBudget) (hh : 0 < h) (hJ : 0 < J)
    (hJH : 2 * J + 1 ≤ H) (hHJ : H ≤ 2 * J + 2)
    (hpower : (2 * h : ℝ) ≤ (2 : ℝ) ^ H)
    (weight : Fin h → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    ∃ out : IntegralOutput lp, out.SourceSupported ∧
      out.objective weight ≤ (342 / 5 : ℝ) * H * (lp.buyingBudget + fractionalRental lp weight) ∧
      ∀ i, lp.fractionalLength i = 0 → walkCost lp.length (out.path i).val = 0 := by
  obtain ⟨out, hcost, hzero⟩ := objective_rounding lp.restrictPositive H J hB hh hJ hJH hHJ hpower weight hw
  refine ⟨out.liftPositive, out.liftPositive_sourceSupported, ?_, ?_⟩
  · exact out.liftPositive_objective weight |>.trans (hcost.trans_eq (by
      rw [lp.restrictPositive_buyingBudget, restrictPositive_fractionalRental]))
  · intro i hi
    rw [out.liftPositive_length i]
    apply hzero i
    simpa using hi

#print axioms supported_simultaneous_rounding
#print axioms supported_objective_rounding

end BuyAtBulkTight.Rounding
