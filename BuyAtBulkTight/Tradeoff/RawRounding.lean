import BuyAtBulkTight.Rounding.ShiftedObjective
import BuyAtBulkTight.Rounding.OutputModel
import BuyAtBulkTight.Tradeoff.Numerics

set_option autoImplicit false

/-!
# Original-graph paths from a concrete tradeoff spanner

This intermediate adapter consumes a concrete selected-link routing.
It constructs the purchased original vertices and each request's simple
path. The separate spanner construction supplies the certificate.
-/

noncomputable section
namespace BuyAtBulkTight.Rounding
open SimpleGraph BuyAtBulkTight.Spanner TreeFamily BuyAtBulkTight.Tradeoff
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type} {lp : FinitePathLP G (Fin h) P}
    {ρ : ℝ} {H J : ℕ}

theorem gridRound_le_six (U shift : ℝ) (hU : 0 ≤ U) (hshift : shift ≤ 6) :
    gridRound U shift ≤ 6 * U := by
  unfold gridRound
  split_ifs with hpos
  · exact (choosePositiveScale U hpos).round_le_six shift hshift
  · positivity

namespace PreparedRounding
variable (prep : PreparedRounding lp ρ H J)

abbrev TradeoffCertificate (g : ℝ) :=
  (roundedRequestFamily prep.data (prep.roundedAt 1)).TradeoffSpannerCertificate
    (centerPrice lp prep.retained (rawBase lp ρ) J)
    (centerAllowance lp prep.retained (rawBase lp ρ) J)
    (prep.links (prep.roundedAt 1) (prep.roundedAt_ge 1 le_rfl)).linkLength g
    (requestLeft prep.data) (requestRight prep.data)

/-- The purchased network includes the common cover, bottom arms,
direct retained paths, and actual realizations of the selected links. -/
theorem tradeoff_retained (g : ℝ) (hg : 2 ≤ g) (certificate : prep.TradeoffCertificate g) :
    ∃ out : IntegralOutput lp,
      out.buying ≤ ((21 * (1 + 2 * g ^ 3) / 2 + 1) / 2) * H * lp.buyingBudget / ρ ∧
      ∀ i, walkCost lp.length (out.path i).val ≤
        (2 + 6 * tradeoffStretch g (Fintype.card prep.Center)) * (prep.retained i).cutoff := by
  let R := certificate.toRequestRouting
  let out : IntegralOutput lp :=
    ⟨prep.outputNetwork (prep.roundedAt 1) (prep.roundedAt_ge 1 le_rfl) R,
     prep.outputPath (prep.roundedAt 1) (prep.roundedAt_ge 1 le_rfl) R,
     prep.outputPath_supported (prep.roundedAt 1) (prep.roundedAt_ge 1 le_rfl) R⟩
  refine ⟨out, ?_, ?_⟩
  · exact prep.outputNetwork_price_of_spanner (prep.roundedAt 1)
      (prep.roundedAt_ge 1 le_rfl) R (1 + 2 * g ^ 3)
      (buying_factor_ge_seven g hg) certificate.buying_bound
  · intro i
    let K := tradeoffStretch g (Fintype.card prep.Center)
    have hK : 0 ≤ K := tradeoffStretch_nonneg g _ (lt_of_lt_of_le (by norm_num) hg)
    have hU := (prep.retained i).cutoff_nonneg
    have hcycle := walkCost_toPath_le lp.length lp.length_nonneg
      (prep.outputWalk (prep.roundedAt 1) (prep.roundedAt_ge 1 le_rfl) R i)
    change walkCost lp.length (out.path i).val ≤ _ at hcycle
    apply hcycle.trans
    by_cases hi : rawBase lp ρ < lp.pathBuying i (prep.retained i).chosen
    · have hwalk := prep.outputWalk_length_active (prep.roundedAt 1)
        (prep.roundedAt_ge 1 le_rfl) R i hi
      have hroute := certificate.length_bound (prep.indirectIndex i hi)
      change R.augmentedLength _ _ _ ≤ K * prep.roundedAt 1 (prep.indirectIndex i hi) at hroute
      have hgrid : prep.roundedAt 1 (prep.indirectIndex i hi) ≤ 6 * (prep.retained i).cutoff := by
        simpa only [roundedAt, prep.data_label i hi] using
          gridRound_le_six (prep.retained i).cutoff 1 hU (by norm_num)
      have hscale := mul_le_mul_of_nonneg_left hgrid hK
      have htotal := hwalk.trans (add_le_add le_rfl (hroute.trans hscale))
      convert htotal using 1 <;> dsimp [K] <;> ring
    · have hwalk := prep.outputWalk_length_direct (prep.roundedAt 1)
        (prep.roundedAt_ge 1 le_rfl) R i hi
      apply hwalk.trans
      change _ ≤ (2 + 6 * K) * _
      nlinarith

theorem tradeoff_quantitative
    (prep : PreparedRounding lp (11 / 25) (roundingHeight h) (roundingLevels h))
    (t : ℕ) (ht : 0 < t)
    (certificate : prep.TradeoffCertificate (radius (roundingHeight h) t)) :
    ∃ out : IntegralOutput lp,
      out.buying ≤ 4800 * t * (h : ℝ) ^ (1 / (t : ℝ)) * lp.buyingBudget ∧
      ∀ i, walkCost lp.length (out.path i).val ≤ 3000 * t * lp.fractionalLength i := by
  obtain ⟨out, hbuy, hlength⟩ := prep.tradeoff_retained (radius (roundingHeight h) t)
    (radius_ge_two _ _) certificate
  refine ⟨out, hbuy.trans (buying_tradeoff_bound h t prep.requests_pos ht
    lp.buyingBudget lp.buyingBudget_nonneg), ?_⟩
  intro i
  apply (hlength i).trans
  unfold tradeoffStretch
  apply retained_length_bound t ht _ _ _ ?_ (prep.retained i).cutoff_nonneg
    (lp.fractionalLength_nonneg i) ?_
  · apply logarithmic_radius_bound (roundingHeight h) t
      (roundingHeight_pos h prep.requests_pos) ht
    have hc := prep.center_log
    linarith
  · have hq := (prep.retained i).length_le (by norm_num : (11 / 25 : ℝ) < 1)
    norm_num at hq
    convert hq using 1 <;> ring

end PreparedRounding
end BuyAtBulkTight.Rounding
