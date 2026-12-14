import BuyAtBulkTight.Rounding.SpannerAdapter
import BuyAtBulkTight.Rounding.UnionRouting
import BuyAtBulkTight.Rounding.ConditionalObjective

/-! Simultaneous buying and per-request length rounding, obtained from
two constructed spanners on the interlaced geometric grids. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open SimpleGraph BuyAtBulkTight.Spanner TreeFamily
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type} {lp : FinitePathLP G (Fin h) P}
    {ρ : ℝ} {H J : ℕ}

namespace PreparedRounding
variable (prep : PreparedRounding lp ρ H J)

theorem simultaneous_retained :
    ∃ out : IntegralOutput lp,
      out.buying ≤ 53 * H * lp.buyingBudget / ρ ∧
      ∀ i, walkCost lp.length (out.path i).val ≤
        (2 + (49 / 20 : ℝ) * (18 + (248 / 9 : ℝ) * ((H : ℝ) - 3 / 2))) *
          (prep.retained i).cutoff := by
  let c1 := Classical.choice (prep.simultaneous_certificate_exists 1 le_rfl)
  let c2 := Classical.choice (prep.simultaneous_certificate_exists (49 / 20) (by norm_num))
  let R := unionRouting prep.data (prep.roundedAt 1) (prep.roundedAt (49 / 20))
    c1.toRequestRouting c2.toRequestRouting
  let out : IntegralOutput lp :=
    ⟨prep.outputNetwork (prep.roundedAt 1) (prep.roundedAt_ge 1 le_rfl) R,
     prep.outputPath (prep.roundedAt 1) (prep.roundedAt_ge 1 le_rfl) R,
     prep.outputPath_supported (prep.roundedAt 1) (prep.roundedAt_ge 1 le_rfl) R⟩
  refine ⟨out, ?_, ?_⟩
  · have h1 := c1.buying_bound
    have h2 := c2.buying_bound
    have hu := unionRouting_buying prep.data (prep.roundedAt 1) (prep.roundedAt (49 / 20))
      c1.toRequestRouting c2.toRequestRouting
    have hbuy : R.buying (centerPrice lp prep.retained (rawBase lp ρ) J) ≤
        10 * ∑ c : prep.Center, centerPrice lp prep.retained (rawBase lp ρ) J c := by
      change _ ≤ (1 + 2 * 2) * _ at h1 h2
      change R.buying _ ≤ _ at hu
      linarith
    have hout := prep.outputNetwork_price_of_spanner (prep.roundedAt 1)
      (prep.roundedAt_ge 1 le_rfl) R 10 (by norm_num) hbuy
    norm_num at hout
    exact hout
  · intro i
    let K := 18 + (248 / 9 : ℝ) * ((H : ℝ) - 3 / 2)
    have hH : (3 : ℝ) ≤ H := by exact_mod_cast prep.height_ge_three
    have hK : 0 ≤ K := by dsimp [K]; linarith
    have hU := (prep.retained i).cutoff_nonneg
    have hcycle := walkCost_toPath_le lp.length lp.length_nonneg
      (prep.outputWalk (prep.roundedAt 1) (prep.roundedAt_ge 1 le_rfl) R i)
    change walkCost lp.length (out.path i).val ≤ _ at hcycle
    apply hcycle.trans
    by_cases hi : rawBase lp ρ < lp.pathBuying i (prep.retained i).chosen
    · have hwalk := prep.outputWalk_length_active (prep.roundedAt 1)
        (prep.roundedAt_ge 1 le_rfl) R i hi
      have hroute := unionRouting_length prep.data (prep.roundedAt 1) (prep.roundedAt (49 / 20))
        (prep.links (prep.roundedAt 1) (prep.roundedAt_ge 1 le_rfl)).linkLength
        2 c1 c2 (prep.indirectIndex i hi)
      have hstretch := pathStretch_two_bound_all (Fintype.card prep.Center) H hH prep.center_log
      have hmin0 : 0 ≤ min (prep.roundedAt 1 (prep.indirectIndex i hi))
          (prep.roundedAt (49 / 20) (prep.indirectIndex i hi)) :=
        le_min (prep.roundedAt_nonneg 1 le_rfl _) (prep.roundedAt_nonneg (49 / 20) (by norm_num) _)
      have hmult := mul_le_mul_of_nonneg_right hstretch hmin0
      have hgrid := gridRound_interlaced (prep.retained i).cutoff hU
      have hlabels : min (prep.roundedAt 1 (prep.indirectIndex i hi))
          (prep.roundedAt (49 / 20) (prep.indirectIndex i hi)) ≤
          (49 / 20 : ℝ) * (prep.retained i).cutoff := by
        simpa only [roundedAt, prep.data_label i hi] using hgrid
      have hmin := mul_le_mul_of_nonneg_left hlabels hK
      have hroute' := hroute.trans (hmult.trans hmin)
      change R.augmentedLength _ _ _ ≤ _ at hroute'
      have htotal := hwalk.trans (add_le_add le_rfl hroute')
      convert htotal using 1 <;> dsimp [K] <;> ring
    · have hwalk := prep.outputWalk_length_direct (prep.roundedAt 1)
        (prep.roundedAt_ge 1 le_rfl) R i hi
      apply hwalk.trans
      change _ ≤ (2 + (49 / 20 : ℝ) * K) * _
      nlinarith

end PreparedRounding

/-- The `120.6H` simultaneous bound requires no supplied spanner,
center, covering, or routing certificate. -/
theorem simultaneous_rounding (lp : FinitePathLP G (Fin h) P)
    (H J : ℕ) (hB : 0 < lp.buyingBudget) (hh : 0 < h) (hJ : 0 < J)
    (hJH : 2 * J + 1 ≤ H) (hHJ : H ≤ 2 * J + 2)
    (hpower : (2 * h : ℝ) ≤ (2 : ℝ) ^ H) :
    ∃ out : IntegralOutput lp,
      out.buying ≤ (603 / 5 : ℝ) * H * lp.buyingBudget ∧
      ∀ i, walkCost lp.length (out.path i).val ≤
        (603 / 5 : ℝ) * H * lp.fractionalLength i := by
  let prep := prepareRounding lp (11 / 25) H J (by norm_num) (by norm_num)
    hB hh hJ hJH hHJ hpower
  obtain ⟨out, hbuy, hlength⟩ := prep.simultaneous_retained
  refine ⟨out, ?_, ?_⟩
  · have hHB : 0 ≤ (H : ℝ) * lp.buyingBudget := mul_nonneg (Nat.cast_nonneg _) hB.le
    have hcoeff := mul_le_mul_of_nonneg_right simultaneous_buying_coefficient hHB
    have hrewrite : 53 * (H : ℝ) * lp.buyingBudget / (11 / 25) =
        (53 * (25 / 11 : ℝ)) * ((H : ℝ) * lp.buyingBudget) := by ring
    rw [hrewrite] at hbuy
    convert hbuy.trans hcoeff using 1 <;> ring
  · intro i
    apply (hlength i).trans
    apply simultaneous_length_arithmetic (Nat.cast_nonneg H) (prep.retained i).cutoff_nonneg
      (lp.fractionalLength_nonneg i)
    have hq := (prep.retained i).length_le (by norm_num : (11 / 25 : ℝ) < 1)
    norm_num at hq
    convert hq using 1 <;> ring

#print axioms simultaneous_rounding

end BuyAtBulkTight.Rounding
