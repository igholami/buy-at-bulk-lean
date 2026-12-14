import BuyAtBulkTight.Spanner.StarPartition
import BuyAtBulkTight.Spanner.TreeSpannerSpec

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
variable {K E : Type} [DecidableEq K]

structure StarConnections (links : LinkSystem K E) (leaves : Finset K) (center : K → K) where
  selected : Finset E
  spoke : (v : leaves) → SelectedLinkWalk links v.val (center v.val)
  short : ∀ v, (spoke v).length ≤ 1
  supported : ∀ v, (spoke v).UsesOnly selected

namespace StarConnections
variable {links : LinkSystem K E} {leaves : Finset K} {center : K → K}

def toCenter (S : StarConnections links leaves center) (v : K) :
    SelectedLinkWalk links v (mergeMap leaves center v) :=
  if hv : v ∈ leaves then (S.spoke ⟨v,hv⟩).cast rfl (by simp [mergeMap,hv])
  else (SelectedLinkWalk.nil v).cast rfl (by simp [mergeMap,hv])

theorem toCenter_short (S : StarConnections links leaves center) (v : K) :
    (S.toCenter v).length ≤ 1 := by
  unfold toCenter
  split
  · simpa only [SelectedLinkWalk.length_cast] using S.short _
  · simp [SelectedLinkWalk.length]

theorem toCenter_supported (S : StarConnections links leaves center) (v : K) :
    (S.toCenter v).UsesOnly S.selected := by
  unfold toCenter
  split
  · simpa only [SelectedLinkWalk.UsesOnly,SelectedLinkWalk.used_cast] using S.supported _
  · simp [SelectedLinkWalk.UsesOnly,SelectedLinkWalk.used]

def connection (S : StarConnections links leaves center) (v w : K)
    (h : mergeMap leaves center v = mergeMap leaves center w) : SelectedLinkWalk links v w :=
  ((S.toCenter v).cast rfl h).append (S.toCenter w).reverse

theorem connection_short (S : StarConnections links leaves center) (v w : K)
    (h : mergeMap leaves center v = mergeMap leaves center w) :
    (S.connection v w h).length ≤ 2 := by
  simp only [connection,SelectedLinkWalk.length_append,SelectedLinkWalk.length_cast,
    SelectedLinkWalk.length_reverse]
  have h1 := S.toCenter_short v
  have h2 := S.toCenter_short w
  omega

theorem connection_supported (S : StarConnections links leaves center) (v w : K)
    (h : mergeMap leaves center v = mergeMap leaves center w) :
    (S.connection v w h).UsesOnly S.selected := by
  apply SelectedLinkWalk.usesOnly_append
  · simpa only [SelectedLinkWalk.UsesOnly,SelectedLinkWalk.used_cast] using S.toCenter_supported v
  · exact SelectedLinkWalk.usesOnly_reverse (S.toCenter_supported w)

end StarConnections

namespace TreeFamily
variable {C : Type} [Fintype C] [DecidableEq C] [Fintype K] (F : TreeFamily C)

theorem selected_star_connections (bucket : Finset (Fin F.count)) (cluster : C → K)
    (price : C → ℝ) (hp : ∀ c, 0 ≤ price c) (leaves : Finset K)
    (hsep : ∀ v ∈ leaves, firstNeighbor (F.candidateOrder bucket cluster price hp) v ∉ leaves) :
    ∃ S : StarConnections (F.projectedLinks cluster) leaves
        (firstNeighbor (F.candidateOrder bucket cluster price hp)),
      S.selected ⊆ F.candidateLinks bucket cluster price hp ∧
      (∑ e ∈ S.selected, F.bottleneck price e) ≤
        ∑ v ∈ leaves, firstActivity (F.candidateOrder bucket cluster price hp)
          (fun p => F.candidateWeight bucket cluster price hp p) v := by
  classical
  let order := F.candidateOrder bucket cluster price hp
  let center := firstNeighbor order
  have hwitness : ∀ v : leaves,
      ∃ e ∈ F.candidateLinks bucket cluster price hp,
        ((cluster (F.source e) = v.val ∧ cluster (F.target e) = center v.val) ∨
         (cluster (F.target e) = v.val ∧ cluster (F.source e) = center v.val)) ∧
        F.bottleneck price e ≤ firstActivity order
          (fun p => F.candidateWeight bucket cluster price hp p) v.val := by
    intro v
    apply F.chosen_tree_link bucket cluster price hp v.val
    intro he
    exact hsep v.val v.property (he.symm ▸ v.property)
  choose edge member endpoints affordable using hwitness
  let selected : Finset F.Link := Finset.univ.image edge
  have hselected : ∀ v, edge v ∈ selected :=
    fun v => Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
  have hspoke : ∀ v : leaves,
      ∃ walk : SelectedLinkWalk (F.projectedLinks cluster) v.val (center v.val),
        walk.length ≤ 1 ∧ walk.UsesOnly selected := by
    intro v
    rcases endpoints v with hf | hb
    · let walk := (SelectedLinkWalk.forward (links := F.projectedLinks cluster)
        (edge v) (.nil _)).cast hf.1 hf.2
      refine ⟨walk,?_,?_⟩
      · exact (SelectedLinkWalk.length_cast (links := F.projectedLinks cluster) hf.1 hf.2
          (SelectedLinkWalk.forward (edge v) (.nil _))).le
      · intro e he
        have hu : walk.used = [edge v] := SelectedLinkWalk.used_cast
          (links := F.projectedLinks cluster) hf.1 hf.2 (SelectedLinkWalk.forward (edge v) (.nil _))
        rw [hu] at he
        have heq : e = edge v := by simpa only [SelectedLinkWalk.used,List.mem_singleton] using he
        exact heq.symm ▸ hselected v
    · let walk := (SelectedLinkWalk.backward (links := F.projectedLinks cluster)
        (edge v) (.nil _)).cast hb.1 hb.2
      refine ⟨walk,?_,?_⟩
      · exact (SelectedLinkWalk.length_cast (links := F.projectedLinks cluster) hb.1 hb.2
          (SelectedLinkWalk.backward (edge v) (.nil _))).le
      · intro e he
        have hu : walk.used = [edge v] := SelectedLinkWalk.used_cast
          (links := F.projectedLinks cluster) hb.1 hb.2 (SelectedLinkWalk.backward (edge v) (.nil _))
        rw [hu] at he
        have heq : e = edge v := by simpa only [SelectedLinkWalk.used,List.mem_singleton] using he
        exact heq.symm ▸ hselected v
  choose spoke short supported using hspoke
  let S : StarConnections (F.projectedLinks cluster) leaves center :=
    ⟨selected,spoke,short,supported⟩
  refine ⟨S,?_,?_⟩
  · intro e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact member v
  · have hsum : (∑ e ∈ selected, F.bottleneck price e) ≤
        ∑ v : leaves, F.bottleneck price (edge v) :=
      Finset.sum_image_le_of_nonneg (fun e _ => walkBottleneck_nonneg _ _)
    have hprice := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => affordable v)
    exact hsum.trans (by simpa only [Finset.sum_coe_sort] using hprice)

end TreeFamily
end BuyAtBulkTight.Spanner
