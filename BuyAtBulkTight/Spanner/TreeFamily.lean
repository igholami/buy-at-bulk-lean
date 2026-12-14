import BuyAtBulkTight.Spanner.TreeCandidates
import Mathlib.Basic.NNReal.Defs
import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false

/-!
# Finite trees on shared priced points

Occurrences retain their tree and position, even if two represent the same
point. Links retain both occurrence indices. Cluster activities are computed
from all pairs in the current bucket and are proved to be attained by
affordable candidates.
-/

namespace BuyAtBulkTight.Spanner

open scoped NNReal

structure TreeFamily (C : Type) where
  count : ℕ
  occCount : Fin count → ℕ
  graph : (t : Fin count) → SimpleGraph (Fin (occCount t))
  isTree : ∀ t, (graph t).IsTree
  occurrence : (t : Fin count) → Fin (occCount t) → C
  label : Fin count → ℝ

namespace TreeFamily

variable {C K : Type} (F : TreeFamily C)

def Link := (t : Fin F.count) × (Fin (F.occCount t) × Fin (F.occCount t))

instance : Fintype F.Link := inferInstanceAs
  (Fintype ((t : Fin F.count) × (Fin (F.occCount t) × Fin (F.occCount t))))
instance : DecidableEq F.Link := inferInstanceAs
  (DecidableEq ((t : Fin F.count) × (Fin (F.occCount t) × Fin (F.occCount t))))

def source (e : F.Link) : C := F.occurrence e.1 e.2.1
def target (e : F.Link) : C := F.occurrence e.1 e.2.2

noncomputable def bottleneck (price : C → ℝ) (e : F.Link) : ℝ :=
  walkBottleneck (price ∘ F.occurrence e.1)
    (uniqueTreePath (F.isTree e.1) e.2.1 e.2.2)

def priceNN (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (c : C) : ℝ≥0 := ⟨price c,hp c⟩

noncomputable def thresholdNN (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (e : F.Link) : ℝ≥0 :=
  min (priceNN price hp (F.source e)) (priceNN price hp (F.target e))

@[simp] theorem coe_thresholdNN (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (e : F.Link) :
    (F.thresholdNN price hp e : ℝ) = min (price (F.source e)) (price (F.target e)) := rfl

noncomputable def crossingPairs [DecidableEq K] (bucket : Finset (Fin F.count))
    (cluster : C → K) (c : K) : Finset F.Link :=
  Finset.univ.filter (fun e => e.1 ∈ bucket ∧ cluster (F.source e) = c ∧
    cluster (F.target e) ≠ c)

noncomputable def activityNN [DecidableEq K] (bucket : Finset (Fin F.count))
    (cluster : C → K) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (c : K) : ℝ≥0 :=
  (F.crossingPairs bucket cluster c).sup (F.thresholdNN price hp)

noncomputable def affordablePairs [DecidableEq K] (bucket : Finset (Fin F.count))
    (cluster : C → K) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (c : K) : Finset F.Link :=
  (F.crossingPairs bucket cluster c).filter
    (fun e => F.bottleneck price e ≤ F.thresholdNN price hp e)

theorem crossing_activity_le_maximum [Fintype C] [DecidableEq C] [DecidableEq K]
    (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (c : K) :
    F.activityNN bucket cluster price hp c ≤
      (Finset.univ.filter (fun v => cluster v = c)).sup (priceNN price hp) := by
  apply Finset.sup_le
  intro e he
  obtain ⟨_,hsource,_⟩ := (Finset.mem_filter.mp he).2
  exact (min_le_left _ _).trans
    (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsource⟩))

/-- Every crossing pair is dominated by an affordable crossing in the same
tree. This is derived from the tree path, with its repeated point occurrences
left intact. -/
theorem crossing_dominated_by_affordable [DecidableEq K]
    (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (c : K)
    (e : F.Link) (he : e ∈ F.crossingPairs bucket cluster c) :
    ∃ f ∈ F.affordablePairs bucket cluster price hp c,
      F.thresholdNN price hp e ≤ F.thresholdNN price hp f := by
  classical
  obtain ⟨ht,hsource,htarget⟩ := (Finset.mem_filter.mp he).2
  let tau : ℝ := F.thresholdNN price hp e
  have htau : 0 ≤ tau := (F.thresholdNN price hp e).property
  have hs : tau ≤ (price ∘ F.occurrence e.1) e.2.1 := min_le_left _ _
  have hy : tau ≤ (price ∘ F.occurrence e.1) e.2.2 := min_le_right _ _
  have hcross : (cluster ∘ F.occurrence e.1) e.2.1 ≠
      (cluster ∘ F.occurrence e.1) e.2.2 := by
    intro h
    exact htarget (h.symm.trans hsource)
  obtain ⟨x,y,hx,hy',hh,hcheap⟩ := tree_candidate_crossing (F.isTree e.1)
    (price ∘ F.occurrence e.1) (cluster ∘ F.occurrence e.1) tau htau
    e.2.1 e.2.2 hs hy hcross
  let f : F.Link := ⟨e.1,x,y⟩
  have hfsource : cluster (F.source f) = c := hx.trans hsource
  have hftarget : cluster (F.target f) ≠ c := by
    intro h
    exact hy' (h.trans hsource.symm)
  refine ⟨f,?_,?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,hfsource,hftarget⟩,?_⟩
    exact hcheap
  · exact_mod_cast hh

/-- Affordable candidates attain exactly the activity defined by all
crossing pairs. In particular no expensive bottleneck is assumed away. -/
theorem affordable_activity_eq [DecidableEq K]
    (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (c : K) :
    (F.affordablePairs bucket cluster price hp c).sup (F.thresholdNN price hp) =
      F.activityNN bucket cluster price hp c := by
  apply le_antisymm
  · apply Finset.sup_le
    intro e he
    exact Finset.le_sup (Finset.mem_filter.mp he).1
  · apply Finset.sup_le
    intro e he
    obtain ⟨f,hf,hw⟩ := F.crossing_dominated_by_affordable bucket cluster price hp c e he
    exact hw.trans (Finset.le_sup hf)

end TreeFamily
end BuyAtBulkTight.Spanner
