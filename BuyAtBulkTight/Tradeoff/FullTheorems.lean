import BuyAtBulkTight.Tradeoff.RawRounding
import BuyAtBulkTight.Tradeoff.Spanner
import BuyAtBulkTight.Rounding.SpannerAdapter
import BuyAtBulkTight.Rounding.DirectRounding
import BuyAtBulkTight.Rounding.SupportedOutput

set_option autoImplicit false

/-!
# Buying--length tradeoff for every finite natural path LP

The multi-survivor spanner, centers, cover, paths, and purchases are all
constructed. Restricting the input graph to positive-flow path support
and transporting the result back prevents unsupported resources from
entering the output. Every positive request count and zero budget case
is included.
-/

noncomputable section
namespace BuyAtBulkTight.Rounding
open SimpleGraph BuyAtBulkTight.Spanner TreeFamily BuyAtBulkTight.Tradeoff
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type} {lp : FinitePathLP G (Fin h) P}
    {ρ : ℝ} {H J : ℕ}

namespace PreparedRounding

theorem tradeoff_certificate_exists (prep : PreparedRounding lp ρ H J)
    (g : ℝ) (hg : 1 < g) : Nonempty (prep.TradeoffCertificate g) := by
  apply TreeFamily.tradeoff_spanner_exists
  · intro c
    exact (centerPrice_pos lp prep.retained (rawBase lp ρ) J prep.base_pos c).le
  · exact prep.roundedAt_nonneg 1 le_rfl
  · exact prep.roundedAt_spacing 1 le_rfl
  · exact prep.roundedAt_allowance 1 le_rfl
  · intro e
    have he := (prep.links (prep.roundedAt 1) (prep.roundedAt_ge 1 le_rfl)).length_bound e
    change _ ≤ _ + 3 * prep.roundedAt 1 e.1 + _ at he
    change _ ≤ 3 * prep.roundedAt 1 e.1 + _ + _
    unfold ConcreteLinks.linkLength
    linarith
  · exact hg

end PreparedRounding

theorem tradeoff_rounding_all (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (t : ℕ) (ht : 0 < t) :
    ∃ out : IntegralOutput lp,
      out.buying ≤ 4800 * t * (h : ℝ) ^ (1 / (t : ℝ)) * lp.buyingBudget ∧
      ∀ i, walkCost lp.length (out.path i).val ≤ 3000 * t * lp.fractionalLength i := by
  by_cases hdeg : lp.buyingBudget = 0 ∨ h ≤ 2
  · have hb : lp.directOutput.buying ≤ 4 * lp.buyingBudget := by
      rcases hdeg with hB | hsmall
      · rw [lp.directOutput_zero_buying hB, hB, mul_zero]
      · have hn : (2 * h : ℝ) ≤ 4 := by exact_mod_cast (show 2 * h ≤ 4 by omega)
        exact lp.directOutput_buying.trans (mul_le_mul_of_nonneg_right hn lp.buyingBudget_nonneg)
    refine ⟨lp.directOutput, hb.trans (direct_buying_bound h t hh ht
      lp.buyingBudget lp.buyingBudget_nonneg), ?_⟩
    intro i
    exact (lp.directOutput_length i).trans
      (direct_length_bound t ht (lp.fractionalLength i) (lp.fractionalLength_nonneg i))
  · have hB : 0 < lp.buyingBudget := lt_of_le_of_ne lp.buyingBudget_nonneg
      (Ne.symm (fun he => hdeg (Or.inl he)))
    have hlarge : 3 ≤ h := by omega
    obtain ⟨hJH, hHJ⟩ := roundingLevels_bounds h hh
    let prep := prepareRounding lp (11 / 25) (roundingHeight h) (roundingLevels h)
      (by norm_num) (by norm_num) hB hh (roundingLevels_pos h hlarge) hJH hHJ (roundingHeight_power h)
    obtain ⟨certificate⟩ := prep.tradeoff_certificate_exists (radius (roundingHeight h) t)
      (one_lt_radius _ _)
    exact prep.tradeoff_quantitative t ht certificate

/-- The tradeoff uses only positive-flow source-path support and
preserves every zero fractional length budget exactly. -/
theorem supported_tradeoff_rounding (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (t : ℕ) (ht : 0 < t) :
    ∃ out : IntegralOutput lp, out.SourceSupported ∧
      out.buying ≤ 4800 * t * (h : ℝ) ^ (1 / (t : ℝ)) * lp.buyingBudget ∧
      (∀ i, walkCost lp.length (out.path i).val ≤ 3000 * t * lp.fractionalLength i) ∧
      ∀ i, lp.fractionalLength i = 0 → walkCost lp.length (out.path i).val = 0 := by
  obtain ⟨out, hb, hl⟩ := tradeoff_rounding_all lp.restrictPositive hh t ht
  have hlength : ∀ i, walkCost lp.length (out.liftPositive.path i).val ≤
      3000 * t * lp.fractionalLength i := by
    intro i
    rw [out.liftPositive_length i]
    exact (hl i).trans_eq (by rw [lp.restrictPositive_fractionalLength i])
  refine ⟨out.liftPositive, out.liftPositive_sourceSupported,
    out.liftPositive_buying.trans hb, hlength, ?_⟩
  intro i hi
  have hz := hlength i
  rw [hi, mul_zero] at hz
  exact le_antisymm hz (walkCost_nonneg lp.length lp.length_nonneg _)

#print axioms tradeoff_rounding_all
#print axioms supported_tradeoff_rounding

end BuyAtBulkTight.Rounding
