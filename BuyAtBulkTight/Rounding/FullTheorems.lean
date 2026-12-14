import BuyAtBulkTight.Rounding.SupportedOutput
import BuyAtBulkTight.Rounding.AllCases

/-! Complete finite path-LP rounding guarantees. Every center, common
purchase, spanner, averaging candidate, and original-graph path is
constructed. The output uses only positive-flow input-path support. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type}

theorem supported_simultaneous_rounding_all (lp : FinitePathLP G (Fin h) P) (hh : 0 < h) :
    ∃ out : IntegralOutput lp, out.SourceSupported ∧
      out.buying ≤ (603 / 5 : ℝ) * roundingHeight h * lp.buyingBudget ∧
      ∀ i, walkCost lp.length (out.path i).val ≤
        (603 / 5 : ℝ) * roundingHeight h * lp.fractionalLength i := by
  obtain ⟨out, hbuy, hlength⟩ := simultaneous_rounding_all lp.restrictPositive hh
  refine ⟨out.liftPositive, out.liftPositive_sourceSupported, ?_, ?_⟩
  · exact out.liftPositive_buying.trans hbuy
  · intro i
    rw [out.liftPositive_length i]
    exact (hlength i).trans_eq (by rw [lp.restrictPositive_fractionalLength i])

theorem supported_objective_rounding_all (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (weight : Fin h → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    ∃ out : IntegralOutput lp, out.SourceSupported ∧
      out.objective weight ≤
        (342 / 5 : ℝ) * roundingHeight h * (lp.buyingBudget + fractionalRental lp weight) ∧
      ∀ i, lp.fractionalLength i = 0 → walkCost lp.length (out.path i).val = 0 := by
  obtain ⟨out, hcost, hzero⟩ := objective_rounding_all lp.restrictPositive hh weight hw
  refine ⟨out.liftPositive, out.liftPositive_sourceSupported, ?_, ?_⟩
  · exact out.liftPositive_objective weight |>.trans (hcost.trans_eq (by
      rw [lp.restrictPositive_buyingBudget, restrictPositive_fractionalRental]))
  · intro i hi
    rw [out.liftPositive_length i]
    apply hzero i
    simpa using hi

/-- The simultaneous `121H` theorem with the exact logarithmic height,
source support, and every zero fractional length budget preserved. -/
theorem simultaneous_rounding_121 (lp : FinitePathLP G (Fin h) P) (hh : 0 < h) :
    ∃ out : IntegralOutput lp, out.SourceSupported ∧
      out.buying ≤ 121 * roundingHeight h * lp.buyingBudget ∧
      (∀ i, walkCost lp.length (out.path i).val ≤
        121 * roundingHeight h * lp.fractionalLength i) ∧
      ∀ i, lp.fractionalLength i = 0 → walkCost lp.length (out.path i).val = 0 := by
  obtain ⟨out, hs, hb, hl⟩ := supported_simultaneous_rounding_all lp hh
  have hconstant : (603 / 5 : ℝ) * roundingHeight h ≤ 121 * roundingHeight h :=
    mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  refine ⟨out, hs, hb.trans (mul_le_mul_of_nonneg_right hconstant lp.buyingBudget_nonneg), ?_, ?_⟩
  · intro i
    exact (hl i).trans (mul_le_mul_of_nonneg_right hconstant (lp.fractionalLength_nonneg i))
  · intro i hi
    have hli := hl i
    rw [hi, mul_zero] at hli
    exact le_antisymm hli (walkCost_nonneg lp.length lp.length_nonneg _)

/-- The objective `69H` theorem for arbitrary nonnegative demands,
with no supplied rounding certificate and no omitted zero-length case. -/
theorem objective_rounding_69 (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (weight : Fin h → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    ∃ out : IntegralOutput lp, out.SourceSupported ∧
      out.objective weight ≤
        69 * roundingHeight h * (lp.buyingBudget + fractionalRental lp weight) ∧
      ∀ i, lp.fractionalLength i = 0 → walkCost lp.length (out.path i).val = 0 := by
  obtain ⟨out, hs, hc, hz⟩ := supported_objective_rounding_all lp hh weight hw
  have hconstant : (342 / 5 : ℝ) * roundingHeight h ≤ 69 * roundingHeight h :=
    mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  exact ⟨out, hs, hc.trans (mul_le_mul_of_nonneg_right hconstant
    (add_nonneg lp.buyingBudget_nonneg (fractionalRental_nonneg lp weight hw))), hz⟩

#print axioms simultaneous_rounding_121
#print axioms objective_rounding_69

end BuyAtBulkTight.Rounding
