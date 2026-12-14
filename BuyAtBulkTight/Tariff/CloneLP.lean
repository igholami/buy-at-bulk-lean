import BuyAtBulkTight.Tariff.CloneGraph
import BuyAtBulkTight.Tariff.ProductLaw
import BuyAtBulkTight.Rounding.FinitePathLP

/-!
# Feasible path flows on the actual clone graph

A complete independent choice of one copy per original vertex lifts every
simple path to a simple clone path.  Multiplying the original path weight
by the product probability constructs a finite feasible path distribution.
The proof gives exact commodity marginals at every copy.  Singleton fibers
at the private terminals keep the endpoints fixed in all lifted paths.

This construction proves finite path feasibility.  It does not claim that
enumerating its product space is a polynomial-time compact-flow algorithm.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace BuyAtBulkTight.Tariff

open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {J : V → Type*} [∀ v, Fintype (J v)] [∀ v, DecidableEq (J v)]

def fixedLiftPath (anchor σ : ∀ v, J v) {s t : V}
    (hs : Subsingleton (J s)) (ht : Subsingleton (J t)) (p : G.Path s t) :
    (cloneGraph G J).Path ⟨s, anchor s⟩ ⟨t, anchor t⟩ := by
  let q := liftPath G J σ p
  let es : Sigma.mk s (σ s) = Sigma.mk s (anchor s) := congrArg (Sigma.mk s) (hs.elim _ _)
  let et : Sigma.mk t (σ t) = Sigma.mk t (anchor t) := congrArg (Sigma.mk t) (ht.elim _ _)
  exact ⟨q.val.copy es et, (SimpleGraph.Walk.isPath_copy _ es et).mpr q.property⟩

theorem fixedLiftPath_mem (anchor σ : ∀ v, J v) {s t v : V}
    (hs : Subsingleton (J s)) (ht : Subsingleton (J t)) (p : G.Path s t) (j : J v) :
    Sigma.mk v j ∈ (fixedLiftPath anchor σ hs ht p).val.support ↔
      v ∈ p.val.support ∧ σ v = j := by
  unfold fixedLiftPath
  rw [SimpleGraph.Walk.support_copy]
  exact liftPath_mem G J p

variable {I : Type*} {P : I → Type*} (lp : FinitePathLP G I P)
  (anchor : ∀ v, J v) (source_singleton : ∀ i, Subsingleton (J (lp.source i)))
  (target_singleton : ∀ i, Subsingleton (J (lp.target i)))
  (q : I → ∀ v, J v → ℝ)

def clonePaths (i : I) : Finset (P i × (∀ v, J v)) := (lp.paths i).product Finset.univ

def clonePath (i : I) (a : P i × (∀ v, J v)) :
    (cloneGraph G J).Path ⟨lp.source i, anchor (lp.source i)⟩
      ⟨lp.target i, anchor (lp.target i)⟩ :=
  fixedLiftPath anchor a.2 (source_singleton i) (target_singleton i) (lp.path i a.1)

def cloneFlow (i : I) (a : P i × (∀ v, J v)) : ℝ := lp.flow i a.1 * productWeight (q i) a.2

theorem cloneFlow_nonneg (hq : ∀ i v j, 0 ≤ q i v j) (i : I) (a : P i × (∀ v, J v)) :
    0 ≤ cloneFlow lp q i a :=
  mul_nonneg (lp.flow_nonneg i a.1) (productWeight_nonneg (hq i) a.2)

theorem cloneFlow_unit (hq : ∀ i v, ∑ j, q i v j = 1) (i : I) :
    (∑ a ∈ clonePaths (J := J) lp i, cloneFlow lp q i a) = 1 := by
  unfold clonePaths cloneFlow
  erw [Finset.sum_product]
  simp only [← Finset.mul_sum, sum_productWeight (hq i), mul_one]
  exact lp.unit i

/-- Exact copy marginals: all independent choices at other vertices sum
to one, including choices at vertices outside the path. -/
theorem cloneFlow_load (hq : ∀ i v, ∑ j, q i v j = 1) (i : I) (v : V) (j : J v) :
    resourceLoad (clonePaths (J := J) lp i) (cloneFlow lp q i)
      (fun a => (clonePath lp anchor source_singleton target_singleton i a).val.support.toFinset)
      ⟨v, j⟩ =
    q i v j * resourceLoad (lp.paths i) (lp.flow i)
      (fun p => (lp.path i p).val.support.toFinset) v := by
  classical
  unfold resourceLoad clonePaths cloneFlow
  erw [Finset.sum_product]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [clonePath, List.mem_toFinset, fixedLiftPath_mem]
  by_cases hv : v ∈ (lp.path i p).val.support
  · simp only [hv, true_and, ite_eq_left]
    calc
      (∑ σ, if σ v = j then lp.flow i p * productWeight (q i) σ else 0) =
          lp.flow i p * ∑ σ, if σ v = j then productWeight (q i) σ else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        split_ifs <;> simp
      _ = _ := by
        have hm : (∑ σ : (∀ v, J v), if σ v = j then productWeight (q i) σ else 0) = q i v j :=
          productWeight_marginal (hq i) v j
        rw [hm]
        ring
  · simp [hv]

/-- A real feasible node-resource path LP on the clone graph.  Its node
opening constraints follow from the proved exact marginals.  Tariff
rounding subsequently supplies any desired nonnegative affine prices. -/
def clonedLP (hq0 : ∀ i v j, 0 ≤ q i v j) (hq1 : ∀ i v, ∑ j, q i v j = 1)
    (opening : Sigma J → ℝ) (ho0 : ∀ a, 0 ≤ opening a) (ho1 : ∀ a, opening a ≤ 1)
    (capacity : ∀ i v j, q i v j * resourceLoad (lp.paths i) (lp.flow i)
      (fun p => (lp.path i p).val.support.toFinset) v ≤ opening ⟨v,j⟩) :
    FinitePathLP (cloneGraph G J) I (fun i => P i × (∀ v, J v)) where
  source i := ⟨lp.source i, anchor (lp.source i)⟩
  target i := ⟨lp.target i, anchor (lp.target i)⟩
  paths := clonePaths lp
  path := clonePath lp anchor source_singleton target_singleton
  flow := cloneFlow lp q
  buying := fun _ => 0
  length := fun _ => 0
  opening := opening
  buying_nonneg := fun _ => le_rfl
  length_nonneg := fun _ => le_rfl
  opening_nonneg := ho0
  opening_le_one := ho1
  flow_nonneg := cloneFlow_nonneg lp q hq0
  unit := cloneFlow_unit lp q hq1
  capacity i a := by
    rw [cloneFlow_load lp anchor source_singleton target_singleton q hq1]
    exact capacity i a.1 a.2
  source_buying := fun _ => rfl
  source_length := fun _ => rfl
  target_buying := fun _ => rfl
  target_length := fun _ => rfl

end BuyAtBulkTight.Tariff
