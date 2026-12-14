import BuyAtBulkTight.Rounding.LiftRouting
import BuyAtBulkTight.Spanner.PlanAssemblyPacket

/-!
# Path-family costs for the executed geometric layer

The strict endpoint-price test is already proved for the actual request
paths and is part of `ConcreteLinks.sharp_bound`. Here it supplies the
ordinary and boundary costs consumed by the finite packet queue.
-/
noncomputable section
namespace BuyAtBulkTight.Rounding
open BuyAtBulkTight.Spanner
open scoped BigOperators

variable {V C K : Type} {G : SimpleGraph V} [Fintype K] [DecidableEq K]
    {F : TreeFamily C} {representative : C → V} {buying length : V → ℝ}
    {price allowance : C → ℝ}

def effectiveLinkCost (F : TreeFamily C) (allowance : C → ℝ)
    (linkLength : F.Link → ℝ) (W : ℝ) (e : F.Link) : ℝ :=
  2 * W + linkLength e - allowance (F.source e) - allowance (F.target e)

namespace ConcreteLinks
variable (L : ConcreteLinks (G := G) F representative buying length price allowance)
    {bucket : Finset (Fin F.count)} {W : ℝ}

theorem effective_general (hlabel : ∀ t ∈ bucket, F.label t ≤ W)
    (e : F.Link) (he : e.1 ∈ bucket) :
    effectiveLinkCost F allowance L.linkLength W e ≤ 5 * W := by
  have h := L.length_bound e
  have hW := hlabel e.1 he
  unfold effectiveLinkCost ConcreteLinks.linkLength
  linarith

theorem effective_sharp (hlabel : ∀ t ∈ bucket, F.label t ≤ W)
    (e : F.Link) (he : e.1 ∈ bucket)
    (hs : F.bottleneck price e < price (F.source e) ∨ F.bottleneck price e < price (F.target e)) :
    effectiveLinkCost F allowance L.linkLength W e ≤ 4 * W := by
  have h := L.sharp_bound e hs
  have hW := hlabel e.1 he
  unfold effectiveLinkCost ConcreteLinks.linkLength
  linarith

theorem effective_nonneg (hl : ∀ v, 0 ≤ length v)
    (hallowance : ∀ t ∈ bucket, ∀ x, allowance (F.occurrence t x) ≤ W)
    (e : F.Link) (he : e.1 ∈ bucket) :
    0 ≤ effectiveLinkCost F allowance L.linkLength W e := by
  have hlen := walkCost_nonneg length hl (L.walk e)
  have hx := hallowance e.1 he e.2.1
  have hy := hallowance e.1 he e.2.2
  change allowance (F.source e) ≤ W at hx
  change allowance (F.target e) ≤ W at hy
  unfold effectiveLinkCost ConcreteLinks.linkLength
  linarith

end ConcreteLinks

namespace GeometricPathLayer
variable {bucket : Finset (Fin F.count)} {cluster : C → K}
    {hp : ∀ c, 0 ≤ price c} {root : K} {d : ℕ}
    (D : F.GeometricLayerData bucket cluster price hp root d)
    (L : ConcreteLinks (G := G) F representative buying length price allowance)
    (W : ℝ) (hW : 0 ≤ W) (hlabel : ∀ t ∈ bucket, F.label t ≤ W)

theorem ordinary_shortcut_strict (i : Fin D.ordinaryCount)
    (origin current : Fin (D.planLength i + 1)) (before : origin ≤ current)
    (hnext : current.val + 1 < D.planLength i + 1) :
    F.bottleneck price (D.shortcut i origin current before) <
      price (F.target (D.shortcut i origin current before)) := by
  have hs := D.shortcut_affordable i origin current before
  rw [D.step_node] at hs
  have hpos := (D.rawPlan i).stops.positive
  have hn : current.val + 1 < (D.rawPlan i).stops.steps := by
    dsimp [TreeFamily.GeometricLayerData.planLength] at hnext
    omega
  exact hs.trans_lt ((D.rawPlan i).stops.next_high current.val hn)

include hlabel in
theorem preselected_cost (e : F.Link) (he : e ∈ D.preselected) :
    effectiveLinkCost F allowance L.linkLength W e ≤ 4 * W :=
  L.effective_sharp hlabel e (D.preselected_in_bucket e he) (Or.inl (D.preselected_strict e he))

include hW hlabel in
theorem exitWalk_cost (i : Fin D.ordinaryCount) :
    (D.plans.exitWalk i).cost (effectiveLinkCost F allowance L.linkLength W) ≤ 4 * W := by
  have h := SelectedLinkWalk.cost_le_uniform (effectiveLinkCost F allowance L.linkLength W)
    (4 * W) (D.plans.exitWalk i)
    (fun e he => preselected_cost D L W hlabel e (D.plans.exit_supported i e he))
  have hshort : ((D.plans.exitWalk i).length : ℝ) ≤ 1 := by exact_mod_cast D.plans.exit_short i
  exact h.trans (by nlinarith)

theorem exitWalk_cost_zero (i : Fin D.ordinaryCount)
    (hprev : F.AtLayer bucket cluster root d
      ((D.rawPlan i).stopCluster (D.rawPlan i).stops.steps)) :
    (D.plans.exitWalk i).cost (effectiveLinkCost F allowance L.linkLength W) = 0 := by
  change (D.stopExit _ (D.rawPlan i).exit_classification).walk.cost _ = 0
  unfold TreeFamily.GeometricLayerData.stopExit
  erw [dite_eq_left hprev]
  dsimp only
  erw [SelectedLinkWalk.cost_cast]
  rfl

include hW hlabel in
/-- The actual ordinary-layer plans satisfy the sharp path constants. -/
theorem routeBounds : LayerRouteBounds D.packetLayer.plans
    (effectiveLinkCost F allowance L.linkLength W) (4 * W) (8 * W) := by
  constructor
  · intro i origin current before hnext
    exact L.effective_sharp hlabel (D.shortcut i origin current before)
      (D.shortcut_in_bucket i origin current before)
      (Or.inr (ordinary_shortcut_strict D i origin current before hnext))
  · intro i origin current before hlast
    change ¬ current.val + 1 < D.planLength i + 1 at hlast
    change effectiveLinkCost F allowance L.linkLength W (D.shortcut i origin current before) +
      (D.plans.exitWalk i).cost _ ≤ 8 * W
    have htarget : cluster (F.target (D.shortcut i origin current before)) =
        (D.rawPlan i).stopCluster (D.rawPlan i).stops.steps := by
      have h := D.shortcut_right i origin current before
      rw [dite_eq_right hlast] at h
      exact h
    by_cases hprev : F.AtLayer bucket cluster root d
        ((D.rawPlan i).stopCluster (D.rawPlan i).stops.steps)
    · rw [exitWalk_cost_zero D L W i hprev, add_zero]
      exact (L.effective_general hlabel _ (D.shortcut_in_bucket i origin current before)).trans
        (by linarith)
    · have hstrict := (D.shortcut_previous_or_strict i origin current before).resolve_left
        (by simpa only [htarget] using hprev)
      have hs := L.effective_sharp hlabel _ (D.shortcut_in_bucket i origin current before) (Or.inr hstrict)
      have he := exitWalk_cost D L W hW hlabel i
      linarith

include hlabel in
theorem exceptional_cost_sharp (i : Fin D.exceptionalCount) :
    (D.packetLayer.exceptionalExit i).cost (effectiveLinkCost F allowance L.linkLength W) ≤ 4 * W := by
  have hs := L.effective_sharp hlabel (D.exceptionalExit i).link (D.exceptionalExit i).in_bucket
    (Or.inl (D.exceptional_link_strict i))
  change (D.exceptionalWalk i).cost _ ≤ _
  unfold TreeFamily.GeometricLayerData.exceptionalWalk
  erw [SelectedLinkWalk.cost_cast]
  simpa only [SelectedLinkWalk.cost, add_zero] using hs

include hW hlabel in
theorem exceptional_cost (i : Fin D.exceptionalCount) :
    (D.packetLayer.exceptionalExit i).cost (effectiveLinkCost F allowance L.linkLength W) ≤ 8 * W :=
  (exceptional_cost_sharp D L W hlabel i).trans (by linarith)

end GeometricPathLayer
end BuyAtBulkTight.Rounding
