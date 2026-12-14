import BuyAtBulkTight.Spanner.PlanAssemblyPacket

set_option autoImplicit false

/-! The sharper origin charge follows from strict endpoint prices. Direct
exits to the preceding layer use their full path allowance and no second
exit; all other final steps use two short links. -/

namespace BuyAtBulkTight.Spanner
noncomputable section
namespace TreeFamily.GeometricLayerData
variable {C K : Type} [Fintype K] [DecidableEq K] {F : TreeFamily C}
  {bucket : Finset (Fin F.count)} {cluster : C → K} {price : C → ℝ}
  {hp : ∀ c, 0 ≤ price c} {root : K} {d : ℕ}
  (D : F.GeometricLayerData bucket cluster price hp root d)

theorem stopExit_cost_of_previous (stop : K)
    (hclass : F.AtLayer bucket cluster root d stop ∨
      F.ExceptionalInLayer bucket cluster price hp root d stop)
    (hprev : F.AtLayer bucket cluster root d stop) (effective : F.Link → ℝ) :
    (D.stopExit stop hclass).walk.cost effective = 0 := by
  unfold stopExit
  rw [dif_pos hprev]
  dsimp only
  erw [SelectedLinkWalk.cost_cast]
  rfl

theorem exit_cost_le (effective : F.Link → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (short : ∀ e ∈ D.preselected, effective e ≤ L) (i : Fin D.ordinaryCount) :
    (D.plans.exitWalk i).cost effective ≤ L := by
  have h := (D.plans.exitWalk i).cost_le_uniform effective L
    (fun e he => short e ((D.plans.exit_supported i) e he))
  have hlen : ((D.plans.exitWalk i).length : ℝ) ≤ 1 := by
    exact_mod_cast D.plans.exit_short i
  exact h.trans ((mul_le_mul_of_nonneg_right hlen hL).trans_eq (one_mul L))

theorem exceptional_cost_le (effective : F.Link → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (short : ∀ e ∈ D.preselected, effective e ≤ L) (i : Fin D.exceptionalCount) :
    (D.packetLayer.exceptionalExit i).cost effective ≤ L := by
  change (D.exceptionalWalk i).cost effective ≤ L
  have h := (D.exceptionalWalk i).cost_le_uniform effective L
    (fun e he => short e (D.exceptionalWalk_supported i e he))
  rw [D.exceptionalWalk_length] at h
  simpa using h

theorem shortcut_strict_of_next (i : Fin D.ordinaryCount)
    (origin current : Fin (D.planLength i + 1)) (before : origin ≤ current)
    (hn : current.val+1 < D.planLength i+1) :
    F.bottleneck price (D.shortcut i origin current before) <
      price (F.target (D.shortcut i origin current before)) := by
  have hp := (D.rawPlan i).stops.positive
  have hn' : current.val+1 < (D.rawPlan i).stops.steps := by
    dsimp [planLength] at hn
    omega
  exact ((D.rawPlan i).stops.spoke origin.val current.val before (D.position_lt_steps i current)).trans_lt
    ((D.rawPlan i).stops.next_high current.val hn')

theorem routeBounds (effective : F.Link → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (full : ∀ e : F.Link, e.1 ∈ bucket → effective e ≤ 2*L)
    (strict : ∀ e : F.Link, e.1 ∈ bucket →
      (F.bottleneck price e < price (F.source e) ∨
       F.bottleneck price e < price (F.target e)) → effective e ≤ L) :
    LayerRouteBounds D.plans effective L (2*L) := by
  have hshort : ∀ e ∈ D.preselected, effective e ≤ L := fun e he =>
    strict e (D.preselected_in_bucket e he) (Or.inl (D.preselected_strict e he))
  constructor
  · intro i origin current before hn
    exact strict _ (D.shortcut_in_bucket i origin current before)
      (Or.inr (D.shortcut_strict_of_next i origin current before hn))
  · intro i origin current before hn
    have hpos := (D.rawPlan i).stops.positive
    have hb := D.position_lt_steps i current
    have hlast : current.val+1 = (D.rawPlan i).stops.steps := by
      change ¬current.val+1 < D.planLength i+1 at hn
      dsimp [planLength] at hn
      omega
    rcases D.shortcut_previous_or_strict i origin current before with hprev | hstrict
    · have hpstop : F.AtLayer bucket cluster root d
          ((D.rawPlan i).stopCluster (D.rawPlan i).stops.steps) := by
        change F.AtLayer bucket cluster root d ((D.rawPlan i).stopCluster (current.val+1)) at hprev
        rwa [hlast] at hprev
      have hexit : (D.plans.exitWalk i).cost effective = 0 :=
        D.stopExit_cost_of_previous _ (D.rawPlan i).exit_classification hpstop effective
      rw [hexit,add_zero]
      exact full _ (D.shortcut_in_bucket i origin current before)
    · have hs := strict _ (D.shortcut_in_bucket i origin current before) (Or.inr hstrict)
      have he := D.exit_cost_le effective L hL hshort i
      change effective (D.shortcut i origin current before) + (D.plans.exitWalk i).cost effective ≤ _
      linarith

#print axioms routeBounds

end TreeFamily.GeometricLayerData
end
end BuyAtBulkTight.Spanner
