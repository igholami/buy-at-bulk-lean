import BuyAtBulkTight.Spanner.BallCover
import BuyAtBulkTight.Spanner.PlanAssemblyPacket
import BuyAtBulkTight.Spanner.PlanCosts
import BuyAtBulkTight.Spanner.LayerNetwork

set_option autoImplicit false

/-! Concrete packet networks for the balls chosen by the bucket cover.
Every layer, shortcut and exceptional exit comes from the current tree
projection. Original tree indices remain unchanged by the covering. -/

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace TreeFamily
variable {C K : Type} [Fintype K] [DecidableEq K] (F : TreeFamily C) (cluster : C → K)

def effectiveLength (W : ℝ) (length : F.Link → ℝ) (allowance : C → ℝ) (e : F.Link) : ℝ :=
  2*W + length e - allowance (F.source e) - allowance (F.target e)

def bucketStretch (gamma : ℝ) (N : ℕ) : ℝ :=
  16*(1 + Real.log N / Real.log gamma) + 8*(Real.log N / Real.log Real.goldenRatio)

def weightedBucketStretch (gamma : ℝ) (N : ℕ) : ℝ :=
  16*(1 + Real.log N / Real.log gamma) +
    8*(1025/1024 : ℝ)*(Real.log N / Real.log 2)

structure BucketRouteCertificate (bucket : Finset (Fin F.count))
    (price allowance : C → ℝ) (length : F.Link → ℝ) (hp : ∀ c, 0 ≤ price c)
    (W gamma : ℝ) (left right : (t : Fin F.count) → Fin (F.occCount t)) where
  selected : Finset F.Link
  in_bucket : ∀ e ∈ selected, e.1 ∈ bucket
  route : ∀ t ∈ bucket, SelectedLinkWalk (F.clusterLinkSystem cluster)
    (cluster (F.occurrence t (left t))) (cluster (F.occurrence t (right t)))
  supported : ∀ t ht, (route t ht).UsesOnly selected
  buying : (∑ e ∈ selected, F.bottleneck price e) ≤
    gamma * ∑ c : K, (F.activityNN bucket cluster price hp c : ℝ)
  cost : ∀ t ht, (route t ht).cost (F.effectiveLength W length allowance) ≤
    W * bucketStretch gamma (Fintype.card K)

structure WeightedBucketRouteCertificate (bucket : Finset (Fin F.count))
    (price allowance : C → ℝ) (length : F.Link → ℝ) (hp : ∀ c, 0 ≤ price c)
    (W gamma : ℝ) (left right : (t : Fin F.count) → Fin (F.occCount t))
    (weight : Fin F.count → ℝ) where
  selected : Finset F.Link
  in_bucket : ∀ e ∈ selected, e.1 ∈ bucket
  route : ∀ t ∈ bucket, SelectedLinkWalk (F.clusterLinkSystem cluster)
    (cluster (F.occurrence t (left t))) (cluster (F.occurrence t (right t)))
  supported : ∀ t ht, (route t ht).UsesOnly selected
  buying : (∑ e ∈ selected, F.bottleneck price e) ≤
    gamma * ∑ c : K, (F.activityNN bucket cluster price hp c : ℝ)
  cost : (∑ t : {t // t ∈ bucket}, weight t.val *
      (route t.val t.property).cost (F.effectiveLength W length allowance)) ≤
    ∑ t ∈ bucket, weight t * W * weightedBucketStretch gamma (Fintype.card K)

def geometricNetwork (bucket : Finset (Fin F.count)) (price : C → ℝ)
    (hp : ∀ c, 0 ≤ price c) (root : K) (mass : K → ℝ) (hm : ∀ c, 0 < mass c) :
    LayerNetwork (F.clusterLinkSystem cluster) K where
  Level d := F.LayerVertex bucket cluster root d
  finite _ := inferInstance
  node _ c := c.val
  ordinaryCount d := (F.geometricLayerData bucket cluster price hp root d).ordinaryCount
  exceptionalCount d := (F.geometricLayerData bucket cluster price hp root d).exceptionalCount
  previousCount d := (F.geometricLayerData bucket cluster price hp root d).previousCount
  layer d := (F.geometricLayerData bucket cluster price hp root d).packetLayer
  source d := (F.geometricLayerData bucket cluster price hp root d).layerIndexEquiv
  previous d := (F.geometricLayerData bucket cluster price hp root d).previous
  source_node d := (F.geometricLayerData bucket cluster price hp root d).packetLayer_node
  previous_node d := (F.geometricLayerData bucket cluster price hp root d).packetLayer_previous
  label _ c := c.val
  mass _ c := mass c.val
  positive _ c := hm c.val

def rootLevel (bucket : Finset (Fin F.count)) (root : K) : F.LayerVertex bucket cluster root 0 :=
  ⟨root,(F.atLayer_zero_iff bucket cluster root root).mpr rfl⟩

theorem rootLevel_unique (bucket : Finset (Fin F.count)) (root : K)
    (c : F.LayerVertex bucket cluster root 0) : c = F.rootLevel cluster bucket root := by
  apply Subtype.ext
  exact (F.atLayer_zero_iff bucket cluster root c.val).mp c.property

theorem geometricNetwork_routeBounds (bucket : Finset (Fin F.count)) (price : C → ℝ)
    (hp : ∀ c, 0 ≤ price c) (root : K) (mass : K → ℝ) (hm : ∀ c, 0 < mass c)
    (effective : F.Link → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (full : ∀ e : F.Link, e.1 ∈ bucket → effective e ≤ 8*W)
    (strict : ∀ e : F.Link, e.1 ∈ bucket →
      (F.bottleneck price e < price (F.source e) ∨
       F.bottleneck price e < price (F.target e)) → effective e ≤ 4*W) (d : ℕ) :
    LayerRouteBounds ((F.geometricNetwork cluster bucket price hp root mass hm).layer d).plans
      effective (4*W) (8*W) := by
  let D := F.geometricLayerData bucket cluster price hp root d
  have h := D.routeBounds effective (4*W) (by positivity)
    (fun e he => (full e he).trans_eq (by ring)) strict
  have he : 2*(4*W) = 8*W := by ring
  rw [he] at h
  exact h

theorem geometricNetwork_exceptionalBound (bucket : Finset (Fin F.count)) (price : C → ℝ)
    (hp : ∀ c, 0 ≤ price c) (root : K) (mass : K → ℝ) (hm : ∀ c, 0 < mass c)
    (effective : F.Link → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (strict : ∀ e : F.Link, e.1 ∈ bucket →
      (F.bottleneck price e < price (F.source e) ∨
       F.bottleneck price e < price (F.target e)) → effective e ≤ 4*W)
    (d : ℕ) (i : Fin ((F.geometricNetwork cluster bucket price hp root mass hm).exceptionalCount d)) :
    (((F.geometricNetwork cluster bucket price hp root mass hm).layer d).exceptionalExit i).cost effective ≤ 8*W := by
  let D := F.geometricLayerData bucket cluster price hp root d
  have h := D.exceptional_cost_le effective (4*W) (by positivity)
    (fun e he => strict e (D.preselected_in_bucket e he) (Or.inl (D.preselected_strict e he))) i
  exact h.trans (by linarith)

namespace CoverState
variable {F cluster} (S : F.CoverState cluster)

def layerBallMap (root : K) (radius : ℕ) :
    ((d : Fin (radius+1)) × F.LayerVertex S.trees cluster root d.val) →
      {c : K // c ∈ S.ball root radius} := fun point =>
  ⟨point.2.val,(S.mem_ball_iff root radius point.2.val).mpr
    ⟨point.2.property.1,by rw [point.2.property.2]; exact Nat.le_of_lt_succ point.1.isLt⟩⟩

theorem layerBallMap_bijective (root : K) (radius : ℕ) :
    Function.Bijective (S.layerBallMap root radius) := by
  constructor
  · rintro ⟨di,ci⟩ ⟨dj,cj⟩ h
    have hc : ci.val = cj.val := congrArg Subtype.val h
    have hd : di = dj := by
      apply Fin.ext
      calc
        di.val = S.projection.dist root ci.val := ci.property.2.symm
        _ = S.projection.dist root cj.val := congrArg (S.projection.dist root) hc
        _ = dj.val := cj.property.2
    subst dj
    congr 1
    exact Subtype.ext hc
  · intro c
    obtain ⟨hr,hd⟩ := (S.mem_ball_iff root radius c.val).mp c.property
    refine ⟨⟨⟨S.projection.dist root c.val,Nat.lt_succ_of_le hd⟩,⟨c.val,hr,rfl⟩⟩,?_⟩
    rfl

def layerBallEquiv (root : K) (radius : ℕ) :
    ((d : Fin (radius+1)) × F.LayerVertex S.trees cluster root d.val) ≃
      {c : K // c ∈ S.ball root radius} :=
  Equiv.ofBijective (S.layerBallMap root radius) (S.layerBallMap_bijective root radius)

@[simp] theorem layerBallEquiv_val (root : K) (radius : ℕ)
    (point : (d : Fin (radius+1)) × F.LayerVertex S.trees cluster root d.val) :
    (S.layerBallEquiv root radius point).val = point.2.val := rfl

theorem sum_layers_eq_ball {M : Type*} [AddCommMonoid M]
    (root : K) (radius : ℕ) (weight : K → M) :
    (∑ d : Fin (radius+1), ∑ c : F.LayerVertex S.trees cluster root d.val, weight c.val) =
      ∑ c ∈ S.ball root radius, weight c := by
  have h := (S.layerBallEquiv root radius).sum_comp
    (fun c : {c : K // c ∈ S.ball root radius} => weight c.val)
  rw [Fintype.sum_sigma] at h
  simpa only [layerBallEquiv_val, Finset.sum_coe_sort] using h

end CoverState

#print axioms geometricNetwork
#print axioms CoverState.layerBallEquiv

end TreeFamily
end
end BuyAtBulkTight.Spanner
