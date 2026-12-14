import BuyAtBulkTight.Rounding.WeightedRawRouting

/-!
# Objective rounding after a supplied weighted spanner

This is an explicitly conditional intermediate theorem. The finite shift
and the original-graph network are constructed here; existence of the
weighted tree-family spanner is a separate construction obligation.
-/
noncomputable section
namespace BuyAtBulkTight.Rounding
open SimpleGraph BuyAtBulkTight.Spanner TreeFamily
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type} {lp : FinitePathLP G (Fin h) P}
    {ρ : ℝ} {H J : ℕ}

namespace PreparedRounding
variable (prep : PreparedRounding lp ρ H J)

include prep in
theorem height_ge_three : 3 ≤ H := by
  have := prep.levels_pos
  have := prep.levels_lower
  omega

theorem center_log : Real.log (Fintype.card prep.Center : ℝ) / Real.log 2 ≤ (H : ℝ) - 3 / 2 := by
  by_cases hn : Fintype.card prep.Center = 0
  · rw [hn]
    simp only [Nat.cast_zero, Real.log_zero, zero_div]
    have hH : (3 : ℝ) ≤ H := by exact_mod_cast prep.height_ge_three
    linarith
  · exact center_log_bound _ h H (Nat.pos_of_ne_zero hn) prep.requests_pos prep.center_count prep.scale_reaches

def roundedAt (shift : ℝ) (t : Fin (Fintype.card prep.Indirect)) : ℝ :=
  gridRound (prep.data t).label shift

theorem roundedAt_ge (shift : ℝ) (hshift : 1 ≤ shift) (t : Fin (Fintype.card prep.Indirect)) :
    (prep.data t).label ≤ prep.roundedAt shift t := gridRound_ge _ _ (prep.data t).label_nonneg hshift

theorem roundedAt_nonneg (shift : ℝ) (hshift : 1 ≤ shift) (t : Fin (Fintype.card prep.Indirect)) :
    0 ≤ prep.roundedAt shift t := (prep.data t).label_nonneg.trans (prep.roundedAt_ge shift hshift t)

theorem shifted_weight_sum (shift : ℝ) (hshift : 1 ≤ shift)
    (weight : Fin h → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    (∑ t, prep.indirectWeight weight t * prep.roundedAt shift t) ≤
      ∑ i, weight i * gridRound (prep.retained i).cutoff shift := by
  classical
  rw [← prep.sum_indirectIndex weight (prep.roundedAt shift)]
  have heq : (∑ i : prep.Indirect, weight i.val * prep.roundedAt shift (prep.indirectIndex i.val i.property)) =
      ∑ i : prep.Indirect, weight i.val * gridRound (prep.retained i.val).cutoff shift := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [roundedAt, prep.data_label i.val i.property]
  rw [heq]
  have hpartition := Fintype.sum_subtype_add_sum_subtype
    (fun i => rawBase lp ρ < lp.pathBuying i (prep.retained i).chosen)
    (fun i => weight i * gridRound (prep.retained i).cutoff shift)
  have hnonneg : 0 ≤ ∑ i : {i : Fin h // ¬ rawBase lp ρ < lp.pathBuying i (prep.retained i).chosen},
      weight i.val * gridRound (prep.retained i.val).cutoff shift := by
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i.val)
      (gridRound_nonneg _ _ (by linarith)))
  linarith

abbrev ObjectiveCertificate (shift : ℝ) (hshift : 1 ≤ shift) (weight : Fin h → ℝ) :=
  (roundedRequestFamily prep.data (prep.roundedAt shift)).WeightedPathSpannerCertificate
    (centerPrice lp prep.retained (rawBase lp ρ) J)
    (centerAllowance lp prep.retained (rawBase lp ρ) J)
    (prep.links (prep.roundedAt shift) (prep.roundedAt_ge shift hshift)).linkLength 3
    (requestLeft prep.data) (requestRight prep.data) (prep.indirectWeight weight)

theorem objective_network_buying (shift : ℝ) (hshift : 1 ≤ shift) (weight : Fin h → ℝ)
    (certificate : prep.ObjectiveCertificate shift hshift weight) :
    (∑ v ∈ prep.outputNetwork (prep.roundedAt shift) (prep.roundedAt_ge shift hshift)
      certificate.toRequestRouting, lp.buying v) ≤ (149 / 4 : ℝ) * H * lp.buyingBudget / ρ := by
  have hbuy := prep.outputNetwork_price_of_spanner (prep.roundedAt shift) (prep.roundedAt_ge shift hshift)
    certificate.toRequestRouting 7 (by norm_num) (by
      have hb := certificate.buying_bound
      norm_num at hb
      exact hb)
  norm_num at hbuy
  exact hbuy

theorem objective_network_rental (shift : ℝ) (hshift : 1 ≤ shift)
    (weight : Fin h → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (certificate : prep.ObjectiveCertificate shift hshift weight) :
    (∑ i, weight i * walkCost lp.length
      (prep.outputPath (prep.roundedAt shift) (prep.roundedAt_ge shift hshift) certificate.toRequestRouting i).val) ≤
      2 * (∑ i, weight i * (prep.retained i).cutoff) +
        (18 + (3623 / 200 : ℝ) * ((H : ℝ) - 3 / 2)) *
          ∑ i, weight i * gridRound (prep.retained i).cutoff shift := by
  let K := 18 + (3623 / 200 : ℝ) * ((H : ℝ) - 3 / 2)
  have hH : (3 : ℝ) ≤ H := by exact_mod_cast prep.height_ge_three
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have hstretch := weightedPathStretch_three_bound_all (Fintype.card prep.Center) H hH prep.center_log
  have hroute := prep.outputPath_weighted_length (prep.roundedAt shift) (prep.roundedAt_ge shift hshift)
    certificate.toRequestRouting weight hw
  have hcert := certificate.length_bound
  have hweighted : (∑ t, prep.indirectWeight weight t *
      (weightedPathStretch 3 (Fintype.card prep.Center) * prep.roundedAt shift t)) ≤
        K * (∑ t, prep.indirectWeight weight t * prep.roundedAt shift t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    have hd : 0 ≤ prep.indirectWeight weight t := hw _
    have hm := mul_le_mul_of_nonneg_right hstretch
      (mul_nonneg hd (prep.roundedAt_nonneg shift hshift t))
    convert hm using 1 <;> ring
  have hsubset := mul_le_mul_of_nonneg_left (prep.shifted_weight_sum shift hshift weight hw) hK
  change _ ≤ 2 * (∑ i, weight i * (prep.retained i).cutoff) + K * _
  change _ ≤ ∑ t, prep.indirectWeight weight t *
      (weightedPathStretch 3 (Fintype.card prep.Center) * prep.roundedAt shift t) at hcert
  exact hroute.trans (add_le_add le_rfl (hcert.trans (hweighted.trans hsubset)))

theorem objective_network_rental_good_shift (shift : ℝ) (hshift : 1 ≤ shift)
    (weight : Fin h → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (hgood : (∑ i, weight i * gridRound (prep.retained i).cutoff shift) ≤
      (45 / 16 : ℝ) * ∑ i, weight i * (prep.retained i).cutoff)
    (certificate : prep.ObjectiveCertificate shift hshift weight) :
    (∑ i, weight i * walkCost lp.length
      (prep.outputPath (prep.roundedAt shift) (prep.roundedAt_ge shift hshift) certificate.toRequestRouting i).val) ≤
      (1019 / 20 : ℝ) * H * ∑ i, weight i * (prep.retained i).cutoff := by
  have hH : (3 : ℝ) ≤ H := by exact_mod_cast prep.height_ge_three
  have hK : 0 ≤ 18 + (3623 / 200 : ℝ) * ((H : ℝ) - 3 / 2) := by linarith
  have hq : 0 ≤ ∑ i, weight i * (prep.retained i).cutoff :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (prep.retained i).cutoff_nonneg)
  have hroute := prep.objective_network_rental shift hshift weight hw certificate
  have hmean := mul_le_mul_of_nonneg_left hgood hK
  have harith := mul_le_mul_of_nonneg_right (objective_length_arithmetic (show (0 : ℝ) ≤ H by positivity)) hq
  nlinarith

end PreparedRounding
end BuyAtBulkTight.Rounding
