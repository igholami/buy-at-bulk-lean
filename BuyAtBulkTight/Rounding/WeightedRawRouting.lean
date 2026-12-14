import BuyAtBulkTight.Rounding.RawRouting
import BuyAtBulkTight.Rounding.ShiftAveraging
import BuyAtBulkTight.Rounding.StretchArithmetic
import Mathlib.Data.Fintype.BigOperators

/-! Weighted length of the actual paths after all direct routes are restored. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open SimpleGraph BuyAtBulkTight.Spanner TreeFamily
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type} {lp : FinitePathLP G (Fin h) P}
    {ρ : ℝ} {H J : ℕ}

namespace PreparedRounding
variable (prep : PreparedRounding lp ρ H J)

def indirectWeight (weight : Fin h → ℝ) (t : Fin (Fintype.card prep.Indirect)) : ℝ :=
  weight ((Fintype.equivFin prep.Indirect).symm t).val

theorem sum_indirectIndex (weight : Fin h → ℝ) (f : Fin (Fintype.card prep.Indirect) → ℝ) :
    (∑ i : prep.Indirect, weight i.val * f (prep.indirectIndex i.val i.property)) =
      ∑ t, prep.indirectWeight weight t * f t := by
  apply Fintype.sum_equiv (Fintype.equivFin prep.Indirect)
  intro i
  simp only [indirectWeight, indirectIndex, Equiv.symm_apply_apply]

variable (rounded : Fin (Fintype.card prep.Indirect) → ℝ)
    (hrounded : ∀ t, (prep.data t).label ≤ rounded t)
    (R : (roundedRequestFamily prep.data rounded).RequestRouting
      (requestLeft prep.data) (requestRight prep.data))

/-- This statement charges the actual cycle-erased paths, with the
spanner's endpoint allowances included in its augmented length. -/
theorem outputPath_weighted_length (weight : Fin h → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    (∑ i, weight i * walkCost lp.length (prep.outputPath rounded hrounded R i).val) ≤
      2 * (∑ i, weight i * (prep.retained i).cutoff) +
        ∑ t, prep.indirectWeight weight t * R.augmentedLength
          (prep.links rounded hrounded).linkLength (centerAllowance lp prep.retained (rawBase lp ρ) J) t := by
  classical
  let p := fun i => rawBase lp ρ < lp.pathBuying i (prep.retained i).chosen
  let cost := fun i => weight i * walkCost lp.length (prep.outputPath rounded hrounded R i).val
  let quantile := fun i => weight i * (prep.retained i).cutoff
  let aug : Fin (Fintype.card prep.Indirect) → ℝ := fun t => R.augmentedLength (prep.links rounded hrounded).linkLength
    (centerAllowance lp prep.retained (rawBase lp ρ) J) t
  have hactive : (∑ i : prep.Indirect, cost i.val) ≤
      2 * (∑ i : prep.Indirect, quantile i.val) + ∑ t, prep.indirectWeight weight t * aug t := by
    calc
      _ ≤ ∑ i : prep.Indirect, weight i.val *
          (2 * (prep.retained i.val).cutoff + aug (prep.indirectIndex i.val i.property)) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hw i.val)
        exact (walkCost_toPath_le lp.length lp.length_nonneg _).trans
          (prep.outputWalk_length_active rounded hrounded R i.val i.property)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [prep.sum_indirectIndex weight aug]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [quantile]
        ring
  have hdirect : (∑ i : {i : Fin h // ¬ p i}, cost i.val) ≤
      2 * ∑ i : {i : Fin h // ¬ p i}, quantile i.val := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := (walkCost_toPath_le lp.length lp.length_nonneg
      (prep.outputWalk rounded hrounded R i.val)).trans
      (prep.outputWalk_length_direct rounded hrounded R i.val i.property)
    have hm := mul_le_mul_of_nonneg_left hi (hw i.val)
    have hnonneg := mul_nonneg (hw i.val) (prep.retained i.val).cutoff_nonneg
    dsimp [cost, quantile, outputPath]
    linarith
  have hcostpart := Fintype.sum_subtype_add_sum_subtype p cost
  have hquantpart := Fintype.sum_subtype_add_sum_subtype p quantile
  change (∑ i, cost i) ≤ 2 * (∑ i, quantile i) + ∑ t, prep.indirectWeight weight t * aug t
  change (∑ i : prep.Indirect, cost i.val) + _ = _ at hcostpart
  change (∑ i : prep.Indirect, quantile i.val) + _ = _ at hquantpart
  linarith

end PreparedRounding
end BuyAtBulkTight.Rounding
