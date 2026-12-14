import BuyAtBulkTight.Rounding.GeneratedFamily
import BuyAtBulkTight.Rounding.JointBuying
import BuyAtBulkTight.Rounding.LiftingNetwork

/-!
# Preprocessing the raw finite path LP

Only numerical scale conditions are supplied. The retained distributions,
common purchase, chosen centers, all arms, and the entire request-tree
family are then chosen from their proved finite constructions.
-/
noncomputable section
namespace BuyAtBulkTight.Rounding
open BuyAtBulkTight.Covering BuyAtBulkTight.Spanner
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type}

def rawBase (lp : FinitePathLP G (Fin h) P) (ρ : ℝ) : ℝ :=
  2 * lp.buyingBudget / (ρ * h)

structure PreparedRounding (lp : FinitePathLP G (Fin h) P) (ρ : ℝ) (H J : ℕ) where
  rho_pos : 0 < ρ
  rho_le_one : ρ ≤ 1
  budget_pos : 0 < lp.buyingBudget
  requests_pos : 0 < h
  levels_pos : 0 < J
  levels_lower : 2 * J + 1 ≤ H
  levels_upper : H ≤ 2 * J + 2
  scale_reaches : (2 * h : ℝ) ≤ (2 : ℝ) ^ H
  retained : ∀ i, RetainedRequest lp ρ i
  bought : Finset V
  covered : CoversScans lp retained (rawBase lp ρ) J bought
  cover_bound : (∑ v ∈ bought, lp.buying v) ≤
    ((H : ℝ) - 1) * lp.buyingBudget / (2 * ρ) + (21 / ρ) *
      ∑ v, lp.buying v * lp.opening v * min (1 + (7 / 8 : ℝ) * H)
        (logPlus (lp.buying v / (lp.buyingBudget / (2 * ρ * h))))

def prepareRounding (lp : FinitePathLP G (Fin h) P) (ρ : ℝ) (H J : ℕ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hB : 0 < lp.buyingBudget) (hh : 0 < h)
    (hJ : 0 < J) (hJH : 2 * J + 1 ≤ H) (hHJ : H ≤ 2 * J + 2)
    (hpower : (2 * h : ℝ) ≤ (2 : ℝ) ^ H) : PreparedRounding lp ρ H J := by
  apply Classical.choice
  let ret := fun i => chooseRetention lp ρ hρ hρ1 i
  obtain ⟨bought, covered, hcover⟩ := exists_common_purchase lp ret (rawBase lp ρ) J
    hρ hB H hh hJ hJH hpower
  exact ⟨⟨hρ, hρ1, hB, hh, hJ, hJH, hHJ, hpower, ret, bought, covered, hcover⟩⟩

namespace PreparedRounding
variable {lp : FinitePathLP G (Fin h) P} {ρ : ℝ} {H J : ℕ}
    (prep : PreparedRounding lp ρ H J)

include prep in
theorem base_pos : 0 < rawBase lp ρ := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast prep.requests_pos
  exact div_pos (mul_pos (by norm_num) prep.budget_pos) (mul_pos prep.rho_pos hhR)

theorem top_reaches (i : Fin h) :
    lp.pathBuying i (prep.retained i).chosen ≤ buyingLevel (rawBase lp ρ) J :=
  (prep.retained i).buying_le.trans
    (top_buyingLevel_reaches_budget lp.buyingBudget ρ h H J prep.budget_pos.le
      prep.rho_pos prep.requests_pos prep.levels_upper prep.scale_reaches)

abbrev Center := ChosenCenter lp prep.retained (rawBase lp ρ) J
abbrev Indirect := IndirectRequest lp prep.retained (rawBase lp ρ)

def data : Fin (Fintype.card prep.Indirect) →
    RequestCenterData G prep.Center
      (centerRepresentative lp prep.retained (rawBase lp ρ) J)
      (centerPrice lp prep.retained (rawBase lp ρ) J)
      (centerAllowance lp prep.retained (rawBase lp ρ) J)
      (residualPrice lp.buying prep.bought) lp.length (rawBase lp ρ) :=
  indexedRequestData lp prep.retained (rawBase lp ρ) J prep.bought prep.covered
    prep.base_pos.le prep.top_reaches

theorem center_free_buying (c : prep.Center) :
    residualPrice lp.buying prep.bought (centerRepresentative lp prep.retained (rawBase lp ρ) J c) = 0 := by
  apply le_antisymm
  · exact (residualPrice_le lp.buying prep.bought lp.buying_nonneg _).trans
      (le_of_eq (centerRepresentative_buying lp prep.retained (rawBase lp ρ) J c))
  · exact residualPrice_nonneg lp.buying prep.bought lp.buying_nonneg _

def links (rounded : Fin (Fintype.card prep.Indirect) → ℝ)
    (hrounded : ∀ t, (prep.data t).label ≤ rounded t) :
    ConcreteLinks (G := G) (roundedRequestFamily prep.data rounded)
      (centerRepresentative lp prep.retained (rawBase lp ρ) J)
      (residualPrice lp.buying prep.bought) lp.length
      (centerPrice lp prep.retained (rawBase lp ρ) J)
      (centerAllowance lp prep.retained (rawBase lp ρ) J) :=
  requestConcreteLinks prep.data rounded hrounded prep.base_pos.le
    (residualPrice_nonneg lp.buying prep.bought lp.buying_nonneg) lp.length_nonneg
    (centerAllowance_nonneg lp prep.retained (rawBase lp ρ) J) prep.center_free_buying
    (centerRepresentative_length lp prep.retained (rawBase lp ρ) J)

theorem center_count : (Fintype.card prep.Center : ℝ) ≤ (7 / 10 : ℝ) * h :=
  chosenCenter_card_le lp prep.retained J prep.rho_pos prep.budget_pos prep.requests_pos

theorem joint_buying (Gfactor : ℝ) (hG : 7 ≤ Gfactor) :
    (∑ v ∈ prep.bought, lp.buying v) +
      Gfactor * (∑ c : prep.Center, centerPrice lp prep.retained (rawBase lp ρ) J c) +
      8 * lp.buyingBudget / ρ ≤
        ((21 * Gfactor / 2 + 1) / 2) * H * lp.buyingBudget / ρ :=
  common_and_centers_bound lp prep.retained J H Gfactor prep.rho_pos prep.budget_pos
    prep.requests_pos prep.levels_lower (by have := prep.levels_pos; have := prep.levels_lower; omega)
    hG prep.bought prep.cover_bound

def indirectIndex (i : Fin h) (hi : rawBase lp ρ < lp.pathBuying i (prep.retained i).chosen) :
    Fin (Fintype.card prep.Indirect) := (Fintype.equivFin prep.Indirect) ⟨i, hi⟩

@[simp] theorem data_source (i : Fin h) (hi : rawBase lp ρ < lp.pathBuying i (prep.retained i).chosen) :
    (prep.data (prep.indirectIndex i hi)).source = lp.source i := by
  change lp.source ((Fintype.equivFin prep.Indirect).symm ((Fintype.equivFin prep.Indirect) ⟨i, hi⟩)).val = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem data_target (i : Fin h) (hi : rawBase lp ρ < lp.pathBuying i (prep.retained i).chosen) :
    (prep.data (prep.indirectIndex i hi)).target = lp.target i := by
  change lp.target ((Fintype.equivFin prep.Indirect).symm ((Fintype.equivFin prep.Indirect) ⟨i, hi⟩)).val = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem data_label (i : Fin h) (hi : rawBase lp ρ < lp.pathBuying i (prep.retained i).chosen) :
    (prep.data (prep.indirectIndex i hi)).label = (prep.retained i).cutoff := by
  change (prep.retained ((Fintype.equivFin prep.Indirect).symm ((Fintype.equivFin prep.Indirect) ⟨i, hi⟩)).val).cutoff = _
  rw [Equiv.symm_apply_apply]

end PreparedRounding
end BuyAtBulkTight.Rounding
