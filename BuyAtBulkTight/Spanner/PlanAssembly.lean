import BuyAtBulkTight.Spanner.LayerGeometry
import BuyAtBulkTight.Spanner.LayerPlans
import Mathlib.Data.Fin.Tuple.Sort

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open SimpleGraph
open scoped BigOperators NNReal
noncomputable section
attribute [local instance] Classical.propDecidable

def activityEnumeration {A : Type} [Fintype A] (weight : A → ℝ) :
    Fin (Fintype.card A) ≃ A :=
  (Tuple.sort (weight ∘ (Fintype.equivFin A).symm)).trans (Fintype.equivFin A).symm

theorem activityEnumeration_monotone {A : Type} [Fintype A] (weight : A → ℝ) :
    Monotone (weight ∘ activityEnumeration weight) :=
  Tuple.monotone_sort (weight ∘ (Fintype.equivFin A).symm)

theorem activityEnumeration_index_lt {A : Type} [Fintype A] (weight : A → ℝ)
    {x y : A} (h : weight x < weight y) :
    (activityEnumeration weight).symm x < (activityEnumeration weight).symm y := by
  by_contra hnot
  have hl := activityEnumeration_monotone weight (le_of_not_gt hnot)
  have hle : weight y ≤ weight x := by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hl
  exact not_lt_of_ge hle h

namespace TreeFamily
variable {C K : Type} [Fintype K] [DecidableEq K] (F : TreeFamily C)

abbrev LayerVertex (bucket : Finset (Fin F.count)) (cluster : C → K)
    (root : K) (d : ℕ) := {c : K // F.AtLayer bucket cluster root d c}

abbrev OrdinaryVertex (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (root : K) (d : ℕ) :=
  {c : K // F.OrdinaryInLayer bucket cluster price hp root d c}

abbrev ExceptionalVertex (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (root : K) (d : ℕ) :=
  {c : K // F.ExceptionalInLayer bucket cluster price hp root d c}

structure ConcreteLayerPlan (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (root : K) (d : ℕ) (c : K) where
  pathData : F.LayerPrefix bucket cluster root d c
  stops : TreeStopPlan (F.isTree pathData.tree) (price ∘ F.occurrence pathData.tree)
    (cluster ∘ F.occurrence pathData.tree) (fun k => (F.activityNN bucket cluster price hp k : ℝ))
    (F.OrdinaryInLayer bucket cluster price hp root d) pathData.walk

theorem concreteLayerPlan_exists (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (root : K) (d : ℕ)
    (c : K) (hc : F.OrdinaryInLayer bucket cluster price hp root d c) :
    Nonempty (F.ConcreteLayerPlan bucket cluster price hp root d c) := by
  let pref := F.layerPrefix bucket cluster root d c hc.1
  have hlow := F.ordinary_low_in_tree bucket cluster price hp root d pref.tree pref.in_bucket
    pref.target pref.target_layer
  have hs : F.OrdinaryInLayer bucket cluster price hp root d
      (cluster (F.occurrence pref.tree pref.source)) := by simpa only [pref.source_cluster] using hc
  obtain ⟨stops⟩ := treeStopPlan_exists (F.isTree pref.tree) (price ∘ F.occurrence pref.tree)
    (cluster ∘ F.occurrence pref.tree) (fun k => (F.activityNN bucket cluster price hp k : ℝ))
    (F.OrdinaryInLayer bucket cluster price hp root d)
    (fun k => (F.activityNN bucket cluster price hp k).property) hlow pref.walk pref.isPath hs
  exact ⟨⟨pref,stops⟩⟩

def concreteLayerPlan (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (root : K) (d : ℕ)
    (c : K) (hc : F.OrdinaryInLayer bucket cluster price hp root d c) :
    F.ConcreteLayerPlan bucket cluster price hp root d c :=
  Classical.choice (F.concreteLayerPlan_exists bucket cluster price hp root d c hc)

namespace ConcreteLayerPlan
variable {F} {bucket : Finset (Fin F.count)} {cluster : C → K}
  {price : C → ℝ} {hp : ∀ c, 0 ≤ price c} {root : K} {d : ℕ} {c : K}
  (plan : F.ConcreteLayerPlan bucket cluster price hp root d c)

def stopCluster (j : ℕ) : K := cluster (F.occurrence plan.pathData.tree (plan.stops.position j))

theorem first_cluster : plan.stopCluster 0 = c := by
  unfold stopCluster
  rw [plan.stops.first]
  exact plan.pathData.source_cluster

theorem exit_classification :
    F.AtLayer bucket cluster root d (plan.stopCluster plan.stops.steps) ∨
      F.ExceptionalInLayer bucket cluster price hp root d (plan.stopCluster plan.stops.steps) := by
  by_cases he : plan.stops.position plan.stops.steps = plan.pathData.target
  · left
    simpa only [stopCluster, he] using plan.pathData.target_layer
  · right
    have hcur := plan.pathData.before_target _ (plan.stops.supported _ (le_refl _)) he
    have hno := plan.stops.exit.resolve_left he
    by_contra hn
    exact hno ⟨hcur,hn⟩

end ConcreteLayerPlan

structure GeometricLayerData (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (root : K) (d : ℕ) where
  ordinaryCount : ℕ
  ordinary : Fin ordinaryCount ≃ F.OrdinaryVertex bucket cluster price hp root d
  sorted : Monotone (fun i => (F.activityNN bucket cluster price hp (ordinary i).val : ℝ))
  previousCount : ℕ
  previous : Fin previousCount ≃ F.LayerVertex bucket cluster root d
  exceptionalCount : ℕ
  exceptional : Fin exceptionalCount ≃ F.ExceptionalVertex bucket cluster price hp root d
  rawPlan : ∀ i, F.ConcreteLayerPlan bucket cluster price hp root d (ordinary i).val
  exceptionalExit : ∀ i, F.LayerExceptionalExit bucket cluster price hp root d (exceptional i).val

def geometricLayerData (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (root : K) (d : ℕ) :
    F.GeometricLayerData bucket cluster price hp root d := by
  let O := F.OrdinaryVertex bucket cluster price hp root d
  let P := F.LayerVertex bucket cluster root d
  let E := F.ExceptionalVertex bucket cluster price hp root d
  let order : Fin (Fintype.card O) ≃ O :=
    activityEnumeration (fun c : O => (F.activityNN bucket cluster price hp c.val : ℝ))
  let exc : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  exact {
    ordinaryCount := Fintype.card O
    ordinary := order
    sorted := activityEnumeration_monotone
      (fun c : O => (F.activityNN bucket cluster price hp c.val : ℝ))
    previousCount := Fintype.card P
    previous := (Fintype.equivFin P).symm
    exceptionalCount := Fintype.card E
    exceptional := exc
    rawPlan := fun i => F.concreteLayerPlan bucket cluster price hp root d (order i).val (order i).property
    exceptionalExit := fun i => Classical.choice
      (F.layerExceptionalExit_exists bucket cluster price hp root d (exc i).val (exc i).property) }

namespace GeometricLayerData
variable {F} {bucket : Finset (Fin F.count)} {cluster : C → K}
  {price : C → ℝ} {hp : ∀ c, 0 ≤ price c} {root : K} {d : ℕ}
  (D : F.GeometricLayerData bucket cluster price hp root d)

def preselected : Finset F.Link := Finset.univ.image fun i => (D.exceptionalExit i).link

def exceptionalTarget (i : Fin D.exceptionalCount) : Fin D.previousCount :=
  D.previous.symm ⟨cluster (F.target (D.exceptionalExit i).link), (D.exceptionalExit i).target_layer⟩

@[simp] theorem exceptionalTarget_node (i : Fin D.exceptionalCount) :
    (D.previous (D.exceptionalTarget i)).val = cluster (F.target (D.exceptionalExit i).link) := by
  simp [exceptionalTarget]

def exceptionalWalk (i : Fin D.exceptionalCount) :
    SelectedLinkWalk (F.clusterLinkSystem cluster) (D.exceptional i).val
      (D.previous (D.exceptionalTarget i)).val :=
  (SelectedLinkWalk.forward (D.exceptionalExit i).link (.nil _)).cast
    (D.exceptionalExit i).source_cluster (D.exceptionalTarget_node i).symm

@[simp] theorem exceptionalWalk_length (i : Fin D.exceptionalCount) :
    (D.exceptionalWalk i).length = 1 := by
  unfold exceptionalWalk
  erw [SelectedLinkWalk.length_cast]
  rfl

theorem exceptionalWalk_supported (i : Fin D.exceptionalCount) :
    (D.exceptionalWalk i).UsesOnly D.preselected := by
  intro link hlink
  have he : link = (D.exceptionalExit i).link := by
    unfold exceptionalWalk at hlink
    erw [SelectedLinkWalk.used_cast] at hlink
    simpa [SelectedLinkWalk.used] using hlink
  subst link
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

structure StopExit (stop : K) where
  target : Fin D.previousCount
  walk : SelectedLinkWalk (F.clusterLinkSystem cluster) stop (D.previous target).val
  short : walk.length ≤ 1
  supported : walk.UsesOnly D.preselected

def stopExit (stop : K)
    (hclass : F.AtLayer bucket cluster root d stop ∨
      F.ExceptionalInLayer bucket cluster price hp root d stop) : D.StopExit stop := by
  by_cases hprev : F.AtLayer bucket cluster root d stop
  · let target := D.previous.symm ⟨stop,hprev⟩
    have he : stop = (D.previous target).val := by simp [target]
    refine ⟨target,(SelectedLinkWalk.nil stop).cast rfl he,?_,?_⟩
    · erw [SelectedLinkWalk.length_cast]
      exact Nat.zero_le _
    · intro link hlink
      erw [SelectedLinkWalk.used_cast] at hlink
      simp [SelectedLinkWalk.used] at hlink
  · have hex := hclass.resolve_left hprev
    let i := D.exceptional.symm ⟨stop,hex⟩
    have he : (D.exceptional i).val = stop := by simp [i]
    refine ⟨D.exceptionalTarget i,(D.exceptionalWalk i).cast he rfl,?_,?_⟩
    · erw [SelectedLinkWalk.length_cast]
      exact le_of_eq (D.exceptionalWalk_length i)
    · intro link hlink
      erw [SelectedLinkWalk.used_cast] at hlink
      exact D.exceptionalWalk_supported i link hlink

def planExit (i : Fin D.ordinaryCount) :
    D.StopExit ((D.rawPlan i).stopCluster (D.rawPlan i).stops.steps) :=
  D.stopExit _ (D.rawPlan i).exit_classification

def planTarget (i : Fin D.ordinaryCount) : Fin D.previousCount := (D.planExit i).target

def planLength (i : Fin D.ordinaryCount) : ℕ := (D.rawPlan i).stops.steps - 1

theorem position_lt_steps (i : Fin D.ordinaryCount) (j : Fin (D.planLength i + 1)) :
    j.val < (D.rawPlan i).stops.steps := by
  have hj := j.isLt
  have hp := (D.rawPlan i).stops.positive
  dsimp [planLength] at hj
  omega

def step (i : Fin D.ordinaryCount) (j : Fin (D.planLength i + 1)) : Fin D.ordinaryCount :=
  D.ordinary.symm ⟨(D.rawPlan i).stopCluster j.val,
    (D.rawPlan i).stops.ordinary_stop j.val (D.position_lt_steps i j)⟩

@[simp] theorem step_node (i : Fin D.ordinaryCount) (j : Fin (D.planLength i + 1)) :
    (D.ordinary (D.step i j)).val = (D.rawPlan i).stopCluster j.val := by simp [step]

theorem step_first (i : Fin D.ordinaryCount) : D.step i 0 = i := by
  apply D.ordinary.injective
  apply Subtype.ext
  rw [D.step_node]
  exact (D.rawPlan i).first_cluster

theorem step_increasing (i : Fin D.ordinaryCount) : StrictMono (D.step i) := by
  intro a b hab
  have hinc := (D.rawPlan i).stops.increasing a.val b.val hab (D.position_lt_steps i b)
  by_contra hnot
  have hl := D.sorted (le_of_not_gt hnot)
  dsimp only at hl
  rw [D.step_node, D.step_node] at hl
  exact not_lt_of_ge hl hinc

def shortcut (i : Fin D.ordinaryCount) (origin current : Fin (D.planLength i + 1))
    (_before : origin ≤ current) : F.Link :=
  ⟨(D.rawPlan i).pathData.tree, (D.rawPlan i).stops.position origin.val,
    (D.rawPlan i).stops.position (current.val+1)⟩

theorem shortcut_left (i : Fin D.ordinaryCount) (origin current : Fin (D.planLength i + 1))
    (before : origin ≤ current) :
    (F.clusterLinkSystem cluster).left (D.shortcut i origin current before) =
      (D.ordinary (D.step i origin)).val := by
  rw [D.step_node]
  rfl

theorem shortcut_right (i : Fin D.ordinaryCount) (origin current : Fin (D.planLength i + 1))
    (before : origin ≤ current) :
    (F.clusterLinkSystem cluster).right (D.shortcut i origin current before) =
      if next : current.val+1 < D.planLength i+1
      then (D.ordinary (D.step i ⟨current.val+1,next⟩)).val
      else (D.rawPlan i).stopCluster (D.rawPlan i).stops.steps := by
  by_cases hn : current.val+1 < D.planLength i+1
  · rw [dif_pos hn, D.step_node]
    rfl
  · rw [dif_neg hn]
    have hb := D.position_lt_steps i current
    have hp := (D.rawPlan i).stops.positive
    have he : current.val+1 = (D.rawPlan i).stops.steps := by
      dsimp [planLength] at hn
      omega
    change (D.rawPlan i).stopCluster (current.val+1) = _
    rw [he]

theorem shortcut_affordable (i : Fin D.ordinaryCount)
    (origin current : Fin (D.planLength i + 1)) (before : origin ≤ current) :
    F.bottleneck price (D.shortcut i origin current before) ≤
      (F.activityNN bucket cluster price hp (D.ordinary (D.step i current)).val : ℝ) := by
  rw [D.step_node]
  exact (D.rawPlan i).stops.spoke origin.val current.val before (D.position_lt_steps i current)

def plans : LayerPlans (F.clusterLinkSystem cluster) D.ordinaryCount where
  node i := (D.ordinary i).val
  length := D.planLength
  step := D.step
  increasing := D.step_increasing
  first := D.step_first
  exitStop i := (D.rawPlan i).stopCluster (D.rawPlan i).stops.steps
  exitTarget i := (D.previous (D.planTarget i)).val
  exitWalk i := (D.planExit i).walk
  exit_short i := (D.planExit i).short
  preselected := D.preselected
  exit_supported i := (D.planExit i).supported
  price := F.bottleneck price
  price_nonneg e := walkBottleneck_nonneg _ _
  activity i := (F.activityNN bucket cluster price hp (D.ordinary i).val : ℝ)
  activity_nonneg i := (F.activityNN bucket cluster price hp (D.ordinary i).val).property
  shortcut := D.shortcut
  shortcut_left := D.shortcut_left
  shortcut_right := D.shortcut_right
  shortcut_affordable := D.shortcut_affordable

@[simp] theorem plans_node (i : Fin D.ordinaryCount) : D.plans.node i = (D.ordinary i).val := rfl

@[simp] theorem plans_exitTarget (i : Fin D.ordinaryCount) :
    D.plans.exitTarget i = (D.previous (D.planTarget i)).val := rfl

theorem plans_exitTarget_layer (i : Fin D.ordinaryCount) :
    F.AtLayer bucket cluster root d (D.plans.exitTarget i) := (D.previous (D.planTarget i)).property

theorem shortcut_in_bucket (i : Fin D.ordinaryCount)
    (origin current : Fin (D.planLength i + 1)) (before : origin ≤ current) :
    (D.shortcut i origin current before).1 ∈ bucket := (D.rawPlan i).pathData.in_bucket

theorem shortcut_previous_or_strict (i : Fin D.ordinaryCount)
    (origin current : Fin (D.planLength i + 1)) (before : origin ≤ current) :
    F.AtLayer bucket cluster root d
      (cluster (F.target (D.shortcut i origin current before))) ∨
    F.bottleneck price (D.shortcut i origin current before) <
      price (F.target (D.shortcut i origin current before)) := by
  have hs := (D.rawPlan i).stops.spoke origin.val current.val before (D.position_lt_steps i current)
  by_cases hn : current.val+1 < (D.rawPlan i).stops.steps
  · exact Or.inr (hs.trans_lt ((D.rawPlan i).stops.next_high current.val hn))
  · have hb := D.position_lt_steps i current
    have he : current.val+1 = (D.rawPlan i).stops.steps := by omega
    rcases (D.rawPlan i).stops.exit_high with htarget | hhigh
    · left
      change F.AtLayer bucket cluster root d
        (cluster (F.occurrence (D.rawPlan i).pathData.tree ((D.rawPlan i).stops.position (current.val+1))))
      rw [he, htarget]
      exact (D.rawPlan i).pathData.target_layer
    · right
      have hc : (D.rawPlan i).stops.steps-1 = current.val := by omega
      rw [hc, ← he] at hhigh
      exact hs.trans_lt hhigh

theorem exceptional_link_strict (i : Fin D.exceptionalCount) :
    F.bottleneck price (D.exceptionalExit i).link < price (F.source (D.exceptionalExit i).link) :=
  (D.exceptionalExit i).affordable.trans_lt (D.exceptionalExit i).source_high

theorem preselected_in_bucket (e : F.Link) (he : e ∈ D.preselected) : e.1 ∈ bucket := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact (D.exceptionalExit i).in_bucket

theorem preselected_strict (e : F.Link) (he : e ∈ D.preselected) :
    F.bottleneck price e < price (F.source e) := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact D.exceptional_link_strict i

theorem exceptional_link_injective : Function.Injective (fun i => (D.exceptionalExit i).link) := by
  intro i j hij
  apply D.exceptional.injective
  apply Subtype.ext
  calc
    (D.exceptional i).val = cluster (F.source (D.exceptionalExit i).link) :=
      (D.exceptionalExit i).source_cluster.symm
    _ = cluster (F.source (D.exceptionalExit j).link) := congrArg (fun e => cluster (F.source e)) hij
    _ = _ := (D.exceptionalExit j).source_cluster

theorem preselected_cost_le :
    (∑ e ∈ D.preselected, F.bottleneck price e) ≤
      ∑ i : Fin D.exceptionalCount, (F.activityNN bucket cluster price hp (D.exceptional i).val : ℝ) := by
  unfold preselected
  rw [Finset.sum_image]
  · exact Finset.sum_le_sum (fun i _ => (D.exceptionalExit i).affordable)
  · intro i hi j hj hij
    exact D.exceptional_link_injective hij

theorem plans_node_injective : Function.Injective D.plans.node := by
  intro i j hij
  apply D.ordinary.injective
  exact Subtype.ext hij

theorem previous_node_injective : Function.Injective (fun i => (D.previous i).val) := by
  intro i j hij
  exact D.previous.injective (Subtype.ext hij)

theorem ordinary_or_exceptional (c : K) (hc : F.AtLayer bucket cluster root (d+1) c) :
    (∃ i : Fin D.ordinaryCount, D.plans.node i = c) ∨
      ∃ i : Fin D.exceptionalCount, (D.exceptional i).val = c := by
  by_cases he : F.ExceptionalInLayer bucket cluster price hp root d c
  · right
    exact ⟨D.exceptional.symm ⟨c,he⟩,by simp⟩
  · left
    refine ⟨D.ordinary.symm ⟨c,hc,he⟩,?_⟩
    simp

def layerSplit : F.LayerVertex bucket cluster root (d+1) ≃
    (F.OrdinaryVertex bucket cluster price hp root d ⊕ F.ExceptionalVertex bucket cluster price hp root d) where
  toFun c := if he : F.ExceptionalInLayer bucket cluster price hp root d c.val
    then Sum.inr ⟨c.val,he⟩ else Sum.inl ⟨c.val,c.property,he⟩
  invFun c := match c with
    | Sum.inl o => ⟨o.val,o.property.1⟩
    | Sum.inr e => ⟨e.val,e.property.1⟩
  left_inv c := by dsimp only; split_ifs <;> rfl
  right_inv c := by
    rcases c with o | e
    · simp [o.property.2]
    · simp [e.property]

def layerIndexEquiv : (Fin D.ordinaryCount ⊕ Fin D.exceptionalCount) ≃
    F.LayerVertex bucket cluster root (d+1) :=
  (Equiv.sumCongr D.ordinary D.exceptional).trans
    (layerSplit (F := F) (bucket := bucket) (cluster := cluster) (price := price)
      (hp := hp) (root := root) (d := d)).symm

theorem layer_activity_sum :
    (∑ i : Fin D.ordinaryCount, D.plans.activity i) +
      (∑ i : Fin D.exceptionalCount, (F.activityNN bucket cluster price hp (D.exceptional i).val : ℝ)) =
      ∑ c : F.LayerVertex bucket cluster root (d+1), (F.activityNN bucket cluster price hp c.val : ℝ) := by
  have h := D.layerIndexEquiv.sum_comp
    (fun c : F.LayerVertex bucket cluster root (d+1) => (F.activityNN bucket cluster price hp c.val : ℝ))
  simpa [layerIndexEquiv, layerSplit, plans] using h

#print axioms geometricLayerData
#print axioms plans

end GeometricLayerData
end TreeFamily
end
end BuyAtBulkTight.Spanner
