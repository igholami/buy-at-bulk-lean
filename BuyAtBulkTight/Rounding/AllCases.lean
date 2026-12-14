import BuyAtBulkTight.Rounding.DirectRounding
import BuyAtBulkTight.Rounding.Height
import BuyAtBulkTight.Rounding.Simultaneous
import BuyAtBulkTight.Rounding.Objective

set_option autoImplicit false

noncomputable section
namespace BuyAtBulkTight.Rounding
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}

theorem directOutput_small_buying (lp : FinitePathLP G (Fin h) P)
    (hdeg : lp.buyingBudget = 0 ∨ h ≤ 2) : lp.directOutput.buying ≤ 4*lp.buyingBudget := by
  rcases hdeg with hB | hh
  · rw [lp.directOutput_zero_buying hB,hB,mul_zero]
  · have hn : (2*h:ℝ) ≤ 4 := by exact_mod_cast (show 2*h ≤ 4 by omega)
    exact lp.directOutput_buying.trans (mul_le_mul_of_nonneg_right hn lp.buyingBudget_nonneg)

/-- All positive request counts, including zero buying budget. The height
is the actual ceiling log₂(2h), not an input size surrogate. -/
theorem simultaneous_rounding_all (lp : FinitePathLP G (Fin h) P) (hh : 0 < h) :
    ∃ out : IntegralOutput lp,
      out.buying ≤ (603/5:ℝ)*roundingHeight h*lp.buyingBudget ∧
      ∀ i, walkCost lp.length (out.path i).val ≤
        (603/5:ℝ)*roundingHeight h*lp.fractionalLength i := by
  by_cases hdeg : lp.buyingBudget = 0 ∨ h ≤ 2
  · have hH : (1:ℝ) ≤ roundingHeight h := by exact_mod_cast roundingHeight_pos h hh
    refine ⟨lp.directOutput,?_,?_⟩
    · exact (directOutput_small_buying lp hdeg).trans
        (mul_le_mul_of_nonneg_right (by linarith) lp.buyingBudget_nonneg)
    · intro i
      exact (lp.directOutput_length i).trans
        (mul_le_mul_of_nonneg_right (by linarith) (lp.fractionalLength_nonneg i))
  · have hB : 0 < lp.buyingBudget := lt_of_le_of_ne lp.buyingBudget_nonneg
      (Ne.symm (fun he => hdeg (Or.inl he)))
    have hlarge : 3 ≤ h := by omega
    obtain ⟨hJH,hHJ⟩ := roundingLevels_bounds h hh
    exact simultaneous_rounding lp (roundingHeight h) (roundingLevels h) hB hh
      (roundingLevels_pos h hlarge) hJH hHJ (roundingHeight_power h)

/-- The objective guarantee, with every input case and every zero length
budget included. All paths and the purchased set are constructed. -/
theorem objective_rounding_all (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (weight : Fin h → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    ∃ out : IntegralOutput lp, out.objective weight ≤
      (342/5:ℝ)*roundingHeight h*(lp.buyingBudget+fractionalRental lp weight) ∧
      ∀ i, lp.fractionalLength i = 0 → walkCost lp.length (out.path i).val = 0 := by
  by_cases hdeg : lp.buyingBudget = 0 ∨ h ≤ 2
  · have hH : (1:ℝ) ≤ roundingHeight h := by exact_mod_cast roundingHeight_pos h hh
    refine ⟨lp.directOutput,?_,fun i hi => lp.directOutput_zero i hi⟩
    have hb := (directOutput_small_buying lp hdeg).trans
      (mul_le_mul_of_nonneg_right
        (show (4:ℝ) ≤ (342/5:ℝ)*roundingHeight h by linarith) lp.buyingBudget_nonneg)
    have hr := (lp.directOutput_rental weight hw).trans
      (mul_le_mul_of_nonneg_right
        (show (2:ℝ) ≤ (342/5:ℝ)*roundingHeight h by linarith)
        (fractionalRental_nonneg lp weight hw))
    have hs := add_le_add hb hr
    change lp.directOutput.objective weight ≤ _ at hs
    exact hs.trans_eq (by ring)
  · have hB : 0 < lp.buyingBudget := lt_of_le_of_ne lp.buyingBudget_nonneg
      (Ne.symm (fun he => hdeg (Or.inl he)))
    have hlarge : 3 ≤ h := by omega
    obtain ⟨hJH,hHJ⟩ := roundingLevels_bounds h hh
    exact objective_rounding lp (roundingHeight h) (roundingLevels h) hB hh
      (roundingLevels_pos h hlarge) hJH hHJ (roundingHeight_power h) weight hw

#print axioms simultaneous_rounding_all
#print axioms objective_rounding_all

end BuyAtBulkTight.Rounding
