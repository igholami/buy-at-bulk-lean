import BuyAtBulkTight.Rounding.FinitePathLP

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Renaming vertices of a finite real path LP

A graph isomorphism maps the actual simple paths. Path indices and their
flows are retained. Resource incidence, opening, budgets, and path costs
are transported exactly, and arbitrary output paths can be mapped back.
-/

noncomputable section
namespace BuyAtBulkTight.Rounding
open SimpleGraph BuyAtBulkTight.Packing
open scoped BigOperators

namespace Reindex
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (iso : G ≃g H)

theorem support_map_iff {s t : V} (p : G.Walk s t) (w : W) :
    w ∈ (p.map iso.toHom).support ↔ iso.symm w ∈ p.support := by
  rw [Walk.support_map]
  change w ∈ p.support.map iso ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa using hv
  · intro hv
    exact ⟨iso.symm w, hv, iso.apply_symm_apply w⟩

@[simp] theorem support_map_apply {s t : V} (p : G.Walk s t) (v : V) :
    iso v ∈ (p.map iso.toHom).support ↔ v ∈ p.support := by
  rw [support_map_iff]
  simp

@[simp] theorem edges_map_apply {s t : V} (p : G.Walk s t) (e : Sym2 V) :
    Sym2.map iso e ∈ (p.map iso.toHom).edges ↔ e ∈ p.edges := by
  rw [Walk.edges_map]
  change Sym2.map iso e ∈ p.edges.map (Sym2.map iso) ↔ _
  exact List.mem_map_of_injective (Sym2.map.injective iso.injective)

theorem walkCost_map {s t : V} (p : G.Walk s t) (weight : W → ℝ) :
    walkCost weight (p.map iso.toHom) = walkCost (fun v => weight (iso v)) p := by
  simp only [walkCost, Walk.support_map, listCost, List.map_map]
  rfl

theorem walkCost_pullback {s t : V} (p : G.Walk s t) (weight : V → ℝ) :
    walkCost (fun w => weight (iso.symm w)) (p.map iso.toHom) = walkCost weight p := by
  rw [walkCost_map]
  simp only [RelIso.symm_apply_apply]

/-- An equivalence gives an isomorphism to the graph whose adjacency is
pulled back along the inverse equivalence. -/
def graphIso (e : V ≃ W) (G : SimpleGraph V) : G ≃g G.comap e.symm :=
  (SimpleGraph.Iso.comap e.symm G).symm

end Reindex

namespace FinitePathLP
variable {V W I : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {P : I → Type*}
    (lp : FinitePathLP G I P) (iso : G ≃g H)

def reindex : FinitePathLP H I P where
  source i := iso (lp.source i)
  target i := iso (lp.target i)
  paths := lp.paths
  path i p := (lp.path i p).map iso.toHom iso.injective
  flow := lp.flow
  buying w := lp.buying (iso.symm w)
  length w := lp.length (iso.symm w)
  opening w := lp.opening (iso.symm w)
  buying_nonneg w := lp.buying_nonneg _
  length_nonneg w := lp.length_nonneg _
  opening_nonneg w := lp.opening_nonneg _
  opening_le_one w := lp.opening_le_one _
  flow_nonneg := lp.flow_nonneg
  unit := lp.unit
  capacity i w := by
    have hc := lp.capacity i (iso.symm w)
    simpa only [resourceLoad, Path.map, List.mem_toFinset, Reindex.support_map_iff] using hc
  source_buying i := by simpa using lp.source_buying i
  source_length i := by simpa using lp.source_length i
  target_buying i := by simpa using lp.target_buying i
  target_length i := by simpa using lp.target_length i

@[simp] theorem reindex_source (i : I) : (lp.reindex iso).source i = iso (lp.source i) := rfl
@[simp] theorem reindex_target (i : I) : (lp.reindex iso).target i = iso (lp.target i) := rfl
@[simp] theorem reindex_paths (i : I) : (lp.reindex iso).paths i = lp.paths i := rfl
@[simp] theorem reindex_flow (i : I) (p : P i) : (lp.reindex iso).flow i p = lp.flow i p := rfl

@[simp] theorem reindex_buying (w : W) : (lp.reindex iso).buying w = lp.buying (iso.symm w) := rfl
@[simp] theorem reindex_length (w : W) : (lp.reindex iso).length w = lp.length (iso.symm w) := rfl
@[simp] theorem reindex_opening (w : W) : (lp.reindex iso).opening w = lp.opening (iso.symm w) := rfl

@[simp] theorem reindex_opening_apply (v : V) : (lp.reindex iso).opening (iso v) = lp.opening v := by
  simp only [reindex_opening, RelIso.symm_apply_apply]

theorem reindex_path_support (i : I) (p : P i) (w : W) :
    w ∈ ((lp.reindex iso).path i p).val.support ↔ iso.symm w ∈ (lp.path i p).val.support :=
  Reindex.support_map_iff iso (lp.path i p).val w

@[simp] theorem reindex_path_support_apply (i : I) (p : P i) (v : V) :
    iso v ∈ ((lp.reindex iso).path i p).val.support ↔ v ∈ (lp.path i p).val.support :=
  Reindex.support_map_apply iso (lp.path i p).val v

/-- Exact commodity throughput at every renamed vertex. -/
theorem reindex_resourceLoad (i : I) (w : W) :
    resourceLoad ((lp.reindex iso).paths i) ((lp.reindex iso).flow i)
      (fun p => ((lp.reindex iso).path i p).val.support.toFinset) w =
    resourceLoad (lp.paths i) (lp.flow i) (fun p => (lp.path i p).val.support.toFinset) (iso.symm w) := by
  simp only [resourceLoad, reindex_paths, reindex_flow, List.mem_toFinset, reindex_path_support]

@[simp] theorem reindex_resourceLoad_apply (i : I) (v : V) :
    resourceLoad ((lp.reindex iso).paths i) ((lp.reindex iso).flow i)
      (fun p => ((lp.reindex iso).path i p).val.support.toFinset) (iso v) =
    resourceLoad (lp.paths i) (lp.flow i) (fun p => (lp.path i p).val.support.toFinset) v := by
  rw [reindex_resourceLoad]
  simp

@[simp] theorem reindex_pathBuying (i : I) (p : P i) :
    (lp.reindex iso).pathBuying i p = lp.pathBuying i p :=
  Reindex.walkCost_pullback iso (lp.path i p).val lp.buying

@[simp] theorem reindex_pathLength (i : I) (p : P i) :
    (lp.reindex iso).pathLength i p = lp.pathLength i p :=
  Reindex.walkCost_pullback iso (lp.path i p).val lp.length

@[simp] theorem reindex_fractionalLength (i : I) :
    (lp.reindex iso).fractionalLength i = lp.fractionalLength i := by
  simp only [fractionalLength, reindex_paths, reindex_flow, reindex_pathLength]

@[simp] theorem reindex_buyingBudget : (lp.reindex iso).buyingBudget = lp.buyingBudget :=
  iso.toEquiv.symm.sum_comp (fun v => lp.buying v * lp.opening v)

/-- Map an arbitrary integral path back to the original graph. -/
def pullPath (i : I) (p : H.Path ((lp.reindex iso).source i) ((lp.reindex iso).target i)) :
    G.Path (lp.source i) (lp.target i) :=
  ⟨(p.val.map iso.symm.toHom).copy (iso.symm_apply_apply (lp.source i))
      (iso.symm_apply_apply (lp.target i)), by
    simp only [Walk.isPath_copy]
    exact p.property.map iso.symm.injective⟩

@[simp] theorem pullPath_support (i : I)
    (p : H.Path ((lp.reindex iso).source i) ((lp.reindex iso).target i)) (v : V) :
    v ∈ (lp.pullPath iso i p).val.support ↔ iso v ∈ p.val.support := by
  change v ∈ ((p.val.map iso.symm.toHom).copy _ _).support ↔ _
  erw [Walk.support_copy, Reindex.support_map_iff]
  rfl

@[simp] theorem pullPath_edges (i : I)
    (p : H.Path ((lp.reindex iso).source i) ((lp.reindex iso).target i)) (e : Sym2 V) :
    e ∈ (lp.pullPath iso i p).val.edges ↔ Sym2.map iso e ∈ p.val.edges := by
  change e ∈ ((p.val.map iso.symm.toHom).copy _ _).edges ↔ _
  erw [Walk.edges_copy, Walk.edges_map]
  constructor
  · intro he
    obtain ⟨d, hd, hde⟩ := List.mem_map.mp he
    have hm : Sym2.map iso e = d := by
      rw [← hde, Sym2.map_map]
      change Sym2.map (fun x => iso (iso.symm x)) d = d
      simp only [RelIso.apply_symm_apply]
      exact congrFun Sym2.map_id d
    rwa [hm]
  · intro he
    apply List.mem_map.mpr
    refine ⟨Sym2.map iso e, he, ?_⟩
    rw [Sym2.map_map]
    change Sym2.map (fun x => iso.symm (iso x)) e = e
    simp only [RelIso.symm_apply_apply]
    exact congrFun Sym2.map_id e

theorem pullPath_cost (i : I)
    (p : H.Path ((lp.reindex iso).source i) ((lp.reindex iso).target i)) (weight : V → ℝ) :
    walkCost weight (lp.pullPath iso i p).val = walkCost (fun w => weight (iso.symm w)) p.val := by
  change walkCost weight ((p.val.map iso.symm.toHom).copy _ _) = _
  erw [walkCost_copy, Reindex.walkCost_map]

#print axioms reindex
#print axioms reindex_resourceLoad_apply
#print axioms pullPath_support
#print axioms pullPath_edges

end FinitePathLP
end BuyAtBulkTight.Rounding
