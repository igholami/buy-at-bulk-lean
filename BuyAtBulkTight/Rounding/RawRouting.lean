import BuyAtBulkTight.Rounding.Preprocessing

/-!
# Actual LP routes, conditional on a supplied tree-family routing

Every request receives an original-graph simple path. Cheap requests use
their retained path; the remaining requests use the constructed bottom
arms and concrete realizations of the supplied selected-link walks.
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

def directIndices : Finset (Fin h) :=
  Finset.univ.filter fun i => ¬ rawBase lp ρ < lp.pathBuying i (prep.retained i).chosen

def directNodes : Finset V := prep.directIndices.biUnion fun i =>
  (lp.path i (prep.retained i).chosen).val.support.toFinset

theorem request_partition : Fintype.card prep.Indirect + prep.directIndices.card = h := by
  classical
  rw [Fintype.card_subtype]
  simpa [directIndices, Indirect, IndirectRequest] using
    (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin h)))
      (p := fun i => rawBase lp ρ < lp.pathBuying i (prep.retained i).chosen))

theorem directNodes_price :
    (∑ v ∈ prep.directNodes, residualPrice lp.buying prep.bought v) ≤
      prep.directIndices.card * rawBase lp ρ := by
  apply (biUnion_price_le _ (residualPrice_nonneg lp.buying prep.bought lp.buying_nonneg)
    prep.directIndices _).trans
  calc
    _ ≤ ∑ _i ∈ prep.directIndices, rawBase lp ρ := by
      apply Finset.sum_le_sum
      intro i hi
      exact (support_price_le_walkCost _ (residualPrice_nonneg lp.buying prep.bought lp.buying_nonneg)
        (lp.path i (prep.retained i).chosen).val).trans
        ((walkCost_mono _ lp.buying (residualPrice_le lp.buying prep.bought lp.buying_nonneg) _).trans
          (le_of_not_gt (Finset.mem_filter.mp hi).2))
    _ = _ := by simp

variable (rounded : Fin (Fintype.card prep.Indirect) → ℝ)
    (hrounded : ∀ t, (prep.data t).label ≤ rounded t)
    (R : (roundedRequestFamily prep.data rounded).RequestRouting
      (requestLeft prep.data) (requestRight prep.data))

def outputWalk (i : Fin h) : G.Walk (lp.source i) (lp.target i) :=
  if hi : rawBase lp ρ < lp.pathBuying i (prep.retained i).chosen then
    (RoutingLift.walk prep.data rounded (prep.links rounded hrounded) R (prep.indirectIndex i hi)).copy
      (prep.data_source i hi) (prep.data_target i hi)
  else (lp.path i (prep.retained i).chosen).val

def outputPath (i : Fin h) : G.Path (lp.source i) (lp.target i) :=
  (prep.outputWalk rounded hrounded R i).toPath

def outputNetwork : Finset V := prep.bought ∪
  (RoutingLift.network prep.data rounded (prep.links rounded hrounded) R ∪ prep.directNodes)

theorem outputWalk_supported (i : Fin h) :
    WalkSupported (prep.outputNetwork rounded hrounded R) (prep.outputWalk rounded hrounded R i) := by
  unfold outputWalk
  split_ifs with hi
  · apply WalkSupported.mono (WalkSupported.copy
      (RoutingLift.walk_supported prep.data rounded (prep.links rounded hrounded) R (prep.indirectIndex i hi))
      (prep.data_source i hi) (prep.data_target i hi))
    intro v hv
    exact Finset.mem_union_right _ (Finset.mem_union_left _ hv)
  · intro v hv
    apply Finset.mem_union_right
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
      List.mem_toFinset.mpr hv⟩

theorem outputPath_supported (i : Fin h) :
    WalkSupported (prep.outputNetwork rounded hrounded R) (prep.outputPath rounded hrounded R i).val :=
  (prep.outputWalk_supported rounded hrounded R i).toPath

theorem outputWalk_length_active (i : Fin h)
    (hi : rawBase lp ρ < lp.pathBuying i (prep.retained i).chosen) :
    walkCost lp.length (prep.outputWalk rounded hrounded R i) ≤
      2 * (prep.retained i).cutoff + R.augmentedLength (prep.links rounded hrounded).linkLength
        (centerAllowance lp prep.retained (rawBase lp ρ) J) (prep.indirectIndex i hi) := by
  rw [outputWalk, dif_pos hi, walkCost_copy]
  have hlen := RoutingLift.walk_length prep.data rounded (prep.links rounded hrounded) R
    lp.length_nonneg (centerRepresentative_length lp prep.retained (rawBase lp ρ) J)
    (prep.indirectIndex i hi)
  simpa only [prep.data_label i hi] using hlen

theorem outputWalk_length_direct (i : Fin h)
    (hi : ¬ rawBase lp ρ < lp.pathBuying i (prep.retained i).chosen) :
    walkCost lp.length (prep.outputWalk rounded hrounded R i) ≤ (prep.retained i).cutoff := by
  rw [outputWalk, dif_neg hi]
  exact (prep.retained i).chosen_length_le

/-- Buying the common cover, bottom arms, direct paths, and selected
link realizations is bounded using the original LP prices. -/
theorem outputNetwork_price :
    (∑ v ∈ prep.outputNetwork rounded hrounded R, lp.buying v) ≤
      (∑ v ∈ prep.bought, lp.buying v) +
        8 * lp.buyingBudget / ρ + R.buying (centerPrice lp prep.retained (rawBase lp ρ) J) := by
  rw [outputNetwork, purchase_union_eq]
  have hu := union_price_le _ (residualPrice_nonneg lp.buying prep.bought lp.buying_nonneg)
    (RoutingLift.network prep.data rounded (prep.links rounded hrounded) R) prep.directNodes
  have hr := RoutingLift.network_price prep.data rounded (prep.links rounded hrounded) R
    (residualPrice_nonneg lp.buying prep.bought lp.buying_nonneg) prep.center_free_buying
  have hd := prep.directNodes_price
  have hpartition : (Fintype.card prep.Indirect : ℝ) + prep.directIndices.card = (h : ℝ) := by
    exact_mod_cast prep.request_partition
  have hdnonneg : 0 ≤ (prep.directIndices.card : ℝ) * rawBase lp ρ :=
    mul_nonneg (Nat.cast_nonneg _) prep.base_pos.le
  have hbaseline : 4 * (h : ℝ) * rawBase lp ρ = 8 * lp.buyingBudget / ρ := by
    have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt prep.requests_pos)
    unfold rawBase
    field_simp
    <;> ring
  have hcounts : 4 * (Fintype.card prep.Indirect : ℝ) * rawBase lp ρ +
      prep.directIndices.card * rawBase lp ρ ≤ 8 * lp.buyingBudget / ρ := by
    rw [← hbaseline, ← hpartition]
    nlinarith
  linarith

theorem outputNetwork_price_of_spanner (Gfactor : ℝ) (hG : 7 ≤ Gfactor)
    (hspanner : R.buying (centerPrice lp prep.retained (rawBase lp ρ) J) ≤
      Gfactor * ∑ c : prep.Center, centerPrice lp prep.retained (rawBase lp ρ) J c) :
    (∑ v ∈ prep.outputNetwork rounded hrounded R, lp.buying v) ≤
      ((21 * Gfactor / 2 + 1) / 2) * H * lp.buyingBudget / ρ := by
  have hnet := prep.outputNetwork_price rounded hrounded R
  have hjoint := prep.joint_buying Gfactor hG
  linarith

end PreparedRounding
end BuyAtBulkTight.Rounding
