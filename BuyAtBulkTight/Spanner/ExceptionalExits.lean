import BuyAtBulkTight.Spanner.TreeFamily
import BuyAtBulkTight.Spanner.BottleneckMetric

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open SimpleGraph
open scoped NNReal
variable {V C K : Type} {G : SimpleGraph V}

theorem affordable_last_high_suffix (price : V → ℝ) (a : ℝ) (ha : 0 ≤ a)
    {s t : V} (q : G.Walk s t) (hs : a < price s) :
    ∃ (z : V) (pre : G.Walk s z) (post : G.Walk z t),
      q = pre.append post ∧ a < price z ∧ walkBottleneck price post ≤ a := by
  obtain ⟨z,p,r,he,hz,hp⟩ := affordable_prefix_exists price a ha
    (fun v => a < price v) q.reverse hs (fun v hv => le_of_not_gt hv)
  refine ⟨z,r.reverse,p.reverse,?_,hz,?_⟩
  · have hh := congrArg Walk.reverse he
    simpa only [Walk.reverse_reverse, Walk.reverse_append] using hh
  · simpa only [walkBottleneck_reverse] using hp

namespace TreeFamily
variable (F : TreeFamily C)

theorem high_price_same_cluster [DecidableEq K] (bucket : Finset (Fin F.count))
    (cluster : C → K) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
    (t : Fin F.count) (ht : t ∈ bucket) (x z : Fin (F.occCount t))
    (hx : (F.activityNN bucket cluster price hp (cluster (F.occurrence t x)) : ℝ)
      < price (F.occurrence t x))
    (hz : (F.activityNN bucket cluster price hp (cluster (F.occurrence t x)) : ℝ)
      < price (F.occurrence t z)) :
    cluster (F.occurrence t z) = cluster (F.occurrence t x) := by
  by_contra hne
  let e : F.Link := ⟨t,x,z⟩
  have hm : e ∈ F.crossingPairs bucket cluster (cluster (F.occurrence t x)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,rfl,hne⟩
  have hh : F.thresholdNN price hp e ≤
      F.activityNN bucket cluster price hp (cluster (F.occurrence t x)) :=
    Finset.le_sup hm
  have hreal : min (price (F.occurrence t x)) (price (F.occurrence t z)) ≤
      (F.activityNN bucket cluster price hp (cluster (F.occurrence t x)) : ℝ) := hh
  exact (not_lt_of_ge hreal) (lt_min hx hz)

/-- The exit link is an actual pair of occurrences in the witnessing tree.
Its affordable bottleneck is obtained from the last high occurrence on the
path to the preceding layer. -/
theorem exceptional_exit_exists [DecidableEq K] (bucket : Finset (Fin F.count))
    (cluster : C → K) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
    (t : Fin F.count) (ht : t ∈ bucket) (x y : Fin (F.occCount t))
    (hx : (F.activityNN bucket cluster price hp (cluster (F.occurrence t x)) : ℝ)
      < price (F.occurrence t x)) :
    ∃ z : Fin (F.occCount t),
      cluster (F.occurrence t z) = cluster (F.occurrence t x) ∧
      F.bottleneck price ⟨t,z,y⟩ ≤
        (F.activityNN bucket cluster price hp (cluster (F.occurrence t x)) : ℝ) := by
  let a : ℝ := F.activityNN bucket cluster price hp (cluster (F.occurrence t x))
  have ha : 0 ≤ a := (F.activityNN bucket cluster price hp _).property
  obtain ⟨z,pre,post,he,hz,hcheap⟩ := affordable_last_high_suffix
    (price ∘ F.occurrence t) a ha (uniqueTreePath (F.isTree t) x y) hx
  refine ⟨z,F.high_price_same_cluster bucket cluster price hp t ht x z hx hz,?_⟩
  exact (uniqueTreePath_bottleneck_le (F.isTree t) (price ∘ F.occurrence t) post).trans hcheap

end TreeFamily
end BuyAtBulkTight.Spanner
