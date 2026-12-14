import BuyAtBulkTight.Rounding.OutputModel
import BuyAtBulkTight.Rounding.ShiftedObjective
import BuyAtBulkTight.Rounding.ZeroQuantile

/-!
# Conditional completion of the objective rounding argument

The only remaining construction premise is existence of the explicitly
typed weighted spanner certificates. Neither this premise nor the final
rounding conclusion is declared as an axiom. This module constructs the
retention candidate, shift, purchased vertices, and original-graph paths.
-/
noncomputable section
namespace BuyAtBulkTight.Rounding
open SimpleGraph BuyAtBulkTight.Spanner TreeFamily
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type}

namespace PreparedRounding
variable {lp : FinitePathLP G (Fin h) P} {ρ : ℝ} {H J : ℕ}
    (prep : PreparedRounding lp ρ H J)

def objectiveOutput (shift : ℝ) (hshift : 1 ≤ shift) (weight : Fin h → ℝ)
    (certificate : prep.ObjectiveCertificate shift hshift weight) : IntegralOutput lp where
  bought := prep.outputNetwork (prep.roundedAt shift) (prep.roundedAt_ge shift hshift) certificate.toRequestRouting
  path := prep.outputPath (prep.roundedAt shift) (prep.roundedAt_ge shift hshift) certificate.toRequestRouting
  supported := prep.outputPath_supported (prep.roundedAt shift) (prep.roundedAt_ge shift hshift) certificate.toRequestRouting

theorem objectiveOutput_zero_length (shift : ℝ) (hshift : 1 ≤ shift) (weight : Fin h → ℝ)
    (certificate : prep.ObjectiveCertificate shift hshift weight) (i : Fin h)
    (hzero : lp.fractionalLength i = 0) :
    walkCost lp.length ((prep.objectiveOutput shift hshift weight certificate).path i).val = 0 := by
  have hU := (prep.retained i).cutoff_zero prep.rho_le_one hzero
  apply le_antisymm _ (walkCost_nonneg lp.length lp.length_nonneg _)
  have hcycle := walkCost_toPath_le lp.length lp.length_nonneg
    (prep.outputWalk (prep.roundedAt shift) (prep.roundedAt_ge shift hshift) certificate.toRequestRouting i)
  apply hcycle.trans
  by_cases hi : rawBase lp ρ < lp.pathBuying i (prep.retained i).chosen
  · have hwalk := prep.outputWalk_length_active (prep.roundedAt shift)
      (prep.roundedAt_ge shift hshift) certificate.toRequestRouting i hi
    have hlabel : (roundedRequestFamily prep.data (prep.roundedAt shift)).label
        (prep.indirectIndex i hi) = 0 := by
      change gridRound (prep.data (prep.indirectIndex i hi)).label shift = 0
      rw [prep.data_label i hi, hU, gridRound_zero]
    have hspanner := certificate.zero_length (prep.indirectIndex i hi) hlabel
    rw [hU, mul_zero, zero_add] at hwalk
    exact hwalk.trans hspanner
  · have hwalk := prep.outputWalk_length_direct (prep.roundedAt shift)
      (prep.roundedAt_ge shift hshift) certificate.toRequestRouting i hi
    exact hwalk.trans_eq hU

/-- Explicitly conditional on the weighted spanner construction. -/
theorem conditional_objective (weight : Fin h → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (spanner : ∀ shift : ℝ, ∀ hshift : 1 ≤ shift, shift < 6 →
      Nonempty (prep.ObjectiveCertificate shift hshift weight)) :
    ∃ out : IntegralOutput lp, out.objective weight ≤
      (149 / 4 : ℝ) * H * lp.buyingBudget / ρ +
        (1019 / 20 : ℝ) * H * ∑ i, weight i * (prep.retained i).cutoff ∧
      ∀ i, lp.fractionalLength i = 0 → walkCost lp.length (out.path i).val = 0 := by
  obtain ⟨shift, hshift, hshift6, hgood⟩ := exists_good_shift
    (fun i => (prep.retained i).cutoff) weight (fun i => (prep.retained i).cutoff_nonneg) hw
  let certificate := Classical.choice (spanner shift hshift hshift6)
  refine ⟨prep.objectiveOutput shift hshift weight certificate, ?_, ?_⟩
  · exact add_le_add (prep.objective_network_buying shift hshift weight certificate)
      (prep.objective_network_rental_good_shift shift hshift weight hw hgood certificate)
  · exact prep.objectiveOutput_zero_length shift hshift weight certificate

end PreparedRounding

/-- This intermediate theorem has the full original-graph output and
the exact `68.4H` objective coefficient. Its stated spanner premise must
be discharged by the independent tree-family construction. -/
theorem conditional_objective_rounding (lp : FinitePathLP G (Fin h) P)
    (H J : ℕ) (hB : 0 < lp.buyingBudget) (hh : 0 < h) (hJ : 0 < J)
    (hJH : 2 * J + 1 ≤ H) (hHJ : H ≤ 2 * J + 2)
    (hpower : (2 * h : ℝ) ≤ (2 : ℝ) ^ H)
    (weight : Fin h → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (spanner : ∀ ρ : ℝ, ∀ prep : PreparedRounding lp ρ H J,
      ∀ shift : ℝ, ∀ hshift : 1 ≤ shift, shift < 6 →
        Nonempty (prep.ObjectiveCertificate shift hshift weight)) :
    ∃ out : IntegralOutput lp, out.objective weight ≤
      (342 / 5 : ℝ) * H * (lp.buyingBudget + fractionalRental lp weight) ∧
      ∀ i, lp.fractionalLength i = 0 → walkCost lp.length (out.path i).val = 0 := by
  let Q := commonQuantilePartition lp.paths lp.flow lp.pathLength (13 / 51) (by norm_num)
  let rho := Q.partition.right
  have hrho (j : Fin Q.partition.count) : 0 < rho j := by
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 13 / 51)
      (Q.partition.point_bounds (j.val + 1) j.isLt).1
  have hrho1 (j : Fin Q.partition.count) : rho j ≤ 1 :=
    (Q.partition.point_bounds (j.val + 1) j.isLt).2
  let prep := fun j => prepareRounding lp (rho j) H J (hrho j) (hrho1 j) hB hh hJ hJH hHJ hpower
  let cutoff := fun j i => ((prep j).retained i).cutoff
  let cost := fun j => (149 / 4 : ℝ) * H * lp.buyingBudget / rho j +
    (1019 / 20 : ℝ) * H * ∑ i, weight i * cutoff j i
  have hcoeffB : 0 ≤ (149 / 4 : ℝ) * H * lp.buyingBudget := by positivity
  have hcoeffR : 0 ≤ (1019 / 20 : ℝ) * H := by positivity
  obtain ⟨j, hj⟩ := finite_retention_selection Q (by norm_num) (by norm_num)
    lp.flow_nonneg lp.pathLength_nonneg weight hw cutoff (fun j i => ((prep j).retained i).quantile)
    ((149 / 4 : ℝ) * H * lp.buyingBudget) ((1019 / 20 : ℝ) * H) hcoeffB hcoeffR cost (fun _ => le_rfl)
  obtain ⟨out, hout, hzero⟩ := (prep j).conditional_objective weight hw (spanner (rho j) (prep j))
  refine ⟨out, hout.trans (hj.trans ?_), hzero⟩
  have harith := objective_retention_arithmetic H lp.buyingBudget (fractionalRental lp weight)
    (Nat.cast_nonneg H) hB.le (fractionalRental_nonneg lp weight hw)
  convert harith using 1 <;> norm_num [fractionalRental, FinitePathLP.fractionalLength]

end BuyAtBulkTight.Rounding
