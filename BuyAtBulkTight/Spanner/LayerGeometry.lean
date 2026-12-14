import BuyAtBulkTight.Spanner.CliqueProjection
import BuyAtBulkTight.Spanner.TreePlans
import BuyAtBulkTight.Spanner.ExceptionalExits

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open SimpleGraph

theorem first_hit_prefix {V : Type*} {G : SimpleGraph V} (P : V → Prop)
    {s t : V} (q : G.Walk s t) (ht : P t) :
    ∃ z : V, ∃ pre : G.Walk s z, ∃ post : G.Walk z t,
      q = pre.append post ∧ P z ∧ ∀ v ∈ pre.support, v ≠ z → ¬ P v := by
  classical
  induction q with
  | nil =>
    exact ⟨_,.nil,.nil,rfl,ht,by intro v hv hne; simpa using hne (by simpa using hv)⟩
  | @cons s x t edge tail ih =>
    by_cases hs : P s
    · refine ⟨s,.nil,.cons edge tail,rfl,hs,?_⟩
      intro v hv hne
      have he : v = s := by simpa using hv
      exact False.elim (hne he)
    · obtain ⟨z,pre,post,he,hz,hbefore⟩ := ih ht
      refine ⟨z,.cons edge pre,post,?_,hz,?_⟩
      · simp only [Walk.cons_append, ← he]
      · intro v hv hne
        rcases List.mem_cons.mp hv with hv | hv
        · simpa [hv] using hs
        · exact hbefore v hv hne

namespace TreeFamily
variable {C K : Type} (F : TreeFamily C)

structure LayerPrefix (bucket : Finset (Fin F.count)) (cluster : C → K)
    (root : K) (d : ℕ) (c : K) where
  tree : Fin F.count
  in_bucket : tree ∈ bucket
  source : Fin (F.occCount tree)
  target : Fin (F.occCount tree)
  source_cluster : cluster (F.occurrence tree source) = c
  source_layer : F.AtLayer bucket cluster root (d+1) c
  walk : (F.graph tree).Walk source target
  isPath : walk.IsPath
  target_layer : F.AtLayer bucket cluster root d (cluster (F.occurrence tree target))
  before_target : ∀ z ∈ walk.support, z ≠ target →
    F.AtLayer bucket cluster root (d+1) (cluster (F.occurrence tree z))

theorem layerPrefix_exists (bucket : Finset (Fin F.count)) (cluster : C → K)
    (root : K) (d : ℕ) (c : K) (hc : F.AtLayer bucket cluster root (d+1) c) :
    Nonempty (F.LayerPrefix bucket cluster root d c) := by
  classical
  obtain ⟨t,ht,x,y,hx,hy⟩ := F.layer_tree_witness bucket cluster root d c hc
  let q := uniqueTreePath (F.isTree t) x y
  obtain ⟨z,pre,post,he,hz,hbefore⟩ := first_hit_prefix
    (fun v => F.AtLayer bucket cluster root d (cluster (F.occurrence t v))) q hy
  have hpath : (pre.append post).IsPath := he ▸ uniqueTreePath_isPath (F.isTree t) x y
  refine ⟨⟨t,ht,x,z,hx,hc,pre,hpath.of_append_left,hz,?_⟩⟩
  intro v hv hne
  have hxl : F.AtLayer bucket cluster root (d+1) (cluster (F.occurrence t x)) := hx ▸ hc
  rcases F.tree_in_two_layers bucket cluster root d t ht x y hxl hy v with hvprev | hvcur
  · exact False.elim (hbefore v hv hne hvprev)
  · exact hvcur

noncomputable def layerPrefix (bucket : Finset (Fin F.count)) (cluster : C → K)
    (root : K) (d : ℕ) (c : K) (hc : F.AtLayer bucket cluster root (d+1) c) :
    F.LayerPrefix bucket cluster root d c := Classical.choice (F.layerPrefix_exists bucket cluster root d c hc)

def ExceptionalInLayer [DecidableEq K] (bucket : Finset (Fin F.count))
    (cluster : C → K) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
    (root : K) (d : ℕ) (c : K) : Prop :=
  F.AtLayer bucket cluster root (d+1) c ∧
    ∃ t ∈ bucket, ∃ x y : Fin (F.occCount t),
      cluster (F.occurrence t x) = c ∧
      F.AtLayer bucket cluster root d (cluster (F.occurrence t y)) ∧
      (F.activityNN bucket cluster price hp c : ℝ) < price (F.occurrence t x)

def OrdinaryInLayer [DecidableEq K] (bucket : Finset (Fin F.count))
    (cluster : C → K) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
    (root : K) (d : ℕ) (c : K) : Prop :=
  F.AtLayer bucket cluster root (d+1) c ∧
    ¬ F.ExceptionalInLayer bucket cluster price hp root d c

theorem ordinary_low_in_tree [DecidableEq K] (bucket : Finset (Fin F.count))
    (cluster : C → K) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
    (root : K) (d : ℕ) (t : Fin F.count) (ht : t ∈ bucket)
    (y : Fin (F.occCount t))
    (hy : F.AtLayer bucket cluster root d (cluster (F.occurrence t y)))
    (x : Fin (F.occCount t))
    (hx : F.OrdinaryInLayer bucket cluster price hp root d (cluster (F.occurrence t x))) :
    price (F.occurrence t x) ≤
      (F.activityNN bucket cluster price hp (cluster (F.occurrence t x)) : ℝ) := by
  by_contra h
  exact hx.2 ⟨hx.1,t,ht,x,y,rfl,hy,lt_of_not_ge h⟩

structure LayerExceptionalExit [DecidableEq K] (bucket : Finset (Fin F.count))
    (cluster : C → K) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
    (root : K) (d : ℕ) (c : K) where
  link : F.Link
  in_bucket : link.1 ∈ bucket
  source_cluster : cluster (F.source link) = c
  target_layer : F.AtLayer bucket cluster root d (cluster (F.target link))
  affordable : F.bottleneck price link ≤ (F.activityNN bucket cluster price hp c : ℝ)
  source_high : (F.activityNN bucket cluster price hp c : ℝ) < price (F.source link)

theorem layerExceptionalExit_exists [DecidableEq K] (bucket : Finset (Fin F.count))
    (cluster : C → K) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
    (root : K) (d : ℕ) (c : K)
    (hc : F.ExceptionalInLayer bucket cluster price hp root d c) :
    Nonempty (F.LayerExceptionalExit bucket cluster price hp root d c) := by
  obtain ⟨hlayer,t,ht,x,y,hx,hy,hhigh⟩ := hc
  let a : ℝ := F.activityNN bucket cluster price hp c
  have ha : 0 ≤ a := (F.activityNN bucket cluster price hp c).property
  obtain ⟨z,pre,post,he,hz,hcheap⟩ := affordable_last_high_suffix
    (price ∘ F.occurrence t) a ha (uniqueTreePath (F.isTree t) x y) hhigh
  have hsame : cluster (F.occurrence t z) = c := by
    have hx' : (F.activityNN bucket cluster price hp (cluster (F.occurrence t x)) : ℝ) <
        price (F.occurrence t x) := by simpa [hx] using hhigh
    have hz' : (F.activityNN bucket cluster price hp (cluster (F.occurrence t x)) : ℝ) <
        price (F.occurrence t z) := by simpa [hx, a] using hz
    exact (F.high_price_same_cluster bucket cluster price hp t ht x z hx' hz').trans hx
  refine ⟨⟨⟨t,z,y⟩,ht,hsame,hy,?_,hz⟩⟩
  exact (uniqueTreePath_bottleneck_le (F.isTree t) (price ∘ F.occurrence t) post).trans hcheap

end TreeFamily
end BuyAtBulkTight.Spanner
