import BuyAtBulkTight.Rounding.ShiftedObjective
import BuyAtBulkTight.Spanner.PathSpanner
import BuyAtBulkTight.Spanner.WeightedSpanner

/-! The constructed tree-family theorem applied to the family generated
from the finite path LP. No spanner-existence premise remains here. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open SimpleGraph BuyAtBulkTight.Spanner TreeFamily
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type} {lp : FinitePathLP G (Fin h) P}
    {ρ : ℝ} {H J : ℕ}

namespace PreparedRounding
variable (prep : PreparedRounding lp ρ H J)

theorem roundedAt_spacing (shift : ℝ) (hshift : 1 ≤ shift)
    (s t : Fin (Fintype.card prep.Indirect))
    (hst : prep.roundedAt shift s < prep.roundedAt shift t) :
    6 * prep.roundedAt shift s ≤ prep.roundedAt shift t := by
  by_cases hs : 0 < prep.roundedAt shift s
  · exact gridRound_separation _ _ shift hshift hs hst
  · have hz := le_antisymm (le_of_not_gt hs) (prep.roundedAt_nonneg shift hshift s)
    rw [hz, mul_zero]
    exact prep.roundedAt_nonneg shift hshift t

theorem roundedAt_allowance (shift : ℝ) (hshift : 1 ≤ shift)
    (t : Fin (Fintype.card prep.Indirect)) (x : Fin (2 * (prep.data t).top + 2)) :
    centerAllowance lp prep.retained (rawBase lp ρ) J
      ((roundedRequestFamily prep.data (prep.roundedAt shift)).occurrence t x) ≤
        prep.roundedAt shift t :=
  ((prep.data t).position_allowance x).trans (prep.roundedAt_ge shift hshift t)

abbrev SimultaneousCertificate (shift : ℝ) (hshift : 1 ≤ shift) :=
  (roundedRequestFamily prep.data (prep.roundedAt shift)).PathSpannerCertificate
    (centerPrice lp prep.retained (rawBase lp ρ) J)
    (centerAllowance lp prep.retained (rawBase lp ρ) J)
    (prep.links (prep.roundedAt shift) (prep.roundedAt_ge shift hshift)).linkLength 2
    (requestLeft prep.data) (requestRight prep.data)

theorem simultaneous_certificate_exists (shift : ℝ) (hshift : 1 ≤ shift) :
    Nonempty (prep.SimultaneousCertificate shift hshift) := by
  apply TreeFamily.path_spanner_exists
  · intro c
    exact (centerPrice_pos lp prep.retained (rawBase lp ρ) J prep.base_pos c).le
  · exact prep.roundedAt_nonneg shift hshift
  · exact prep.roundedAt_spacing shift hshift
  · exact prep.roundedAt_allowance shift hshift
  · intro e
    have he := (prep.links (prep.roundedAt shift) (prep.roundedAt_ge shift hshift)).length_bound e
    change _ ≤ _ + 3 * prep.roundedAt shift e.1 + _ at he
    change _ ≤ 3 * prep.roundedAt shift e.1 + _ + _
    unfold ConcreteLinks.linkLength
    linarith
  · intro e hs
    have he := (prep.links (prep.roundedAt shift) (prep.roundedAt_ge shift hshift)).sharp_bound e hs
    change _ ≤ _ + 2 * prep.roundedAt shift e.1 + _ at he
    change _ ≤ 2 * prep.roundedAt shift e.1 + _ + _
    unfold ConcreteLinks.linkLength
    linarith
  · norm_num

theorem objective_certificate_exists (shift : ℝ) (hshift : 1 ≤ shift)
    (weight : Fin h → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    Nonempty (prep.ObjectiveCertificate shift hshift weight) := by
  apply TreeFamily.weighted_spanner_exists
  · intro c
    exact (centerPrice_pos lp prep.retained (rawBase lp ρ) J prep.base_pos c).le
  · exact prep.roundedAt_nonneg shift hshift
  · exact prep.roundedAt_spacing shift hshift
  · exact prep.roundedAt_allowance shift hshift
  · intro e
    have he := (prep.links (prep.roundedAt shift) (prep.roundedAt_ge shift hshift)).length_bound e
    change _ ≤ _ + 3 * prep.roundedAt shift e.1 + _ at he
    change _ ≤ 3 * prep.roundedAt shift e.1 + _ + _
    unfold ConcreteLinks.linkLength
    linarith
  · intro e hs
    have he := (prep.links (prep.roundedAt shift) (prep.roundedAt_ge shift hshift)).sharp_bound e hs
    change _ ≤ _ + 2 * prep.roundedAt shift e.1 + _ at he
    change _ ≤ 2 * prep.roundedAt shift e.1 + _ + _
    unfold ConcreteLinks.linkLength
    linarith
  · norm_num
  · intro t
    exact hw _

end PreparedRounding
end BuyAtBulkTight.Rounding
