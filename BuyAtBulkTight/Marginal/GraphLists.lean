import BuyAtBulkTight.Marginal.GraphResources
import BuyAtBulkTight.Marginal.PriceIndependence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Marginal lists for the complete original node-and-edge natural LP.
Each element is an original-graph simple-path routing. -/
noncomputable section
namespace BuyAtBulkTight.Marginal
open BuyAtBulk BuyAtBulk.NodeReduction BuyAtBulkTight.Rounding
open BuyAtBulkTight.Rounding.GraphBridge GraphResources
local instance (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _

theorem natural_lp_objective_marginals (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (hh : 0 < D.requestCount) :
    ∃ outputs : List D.toInstance.IntegralRouting, outputs ≠ [] ∧
      outputs.length ≤ 4*1024^2*(1024+1)*(2*Fintype.card (NodeReduction.Vertex D))^2 ∧
      (∀ routing ∈ outputs, OriginalSourceSupported D f routing) ∧
      ∀ a : Fin D.resourceCount,
        listMean outputs (fun routing => buyingEvent D routing a) ≤
          69*roundingHeight D.requestCount*(f.opening a : ℝ) ∧
        listMean outputs (fun routing => routedLoad D routing a) ≤
          69*roundingHeight D.requestCount*fractionalLoad D f a := by
  have hd : ∀ i, (0:ℝ) < D.demand i := by intro i; exact_mod_cast D.demand_pos i
  let L := independentObjectiveList (nodeInput D f hf) hh (resourceNodes D)
    (fun i => leaf_not_resource D i false) (fun i => leaf_not_resource D i true)
    (fun i => (D.demand i : ℝ)) hd
  obtain ⟨hn,hlen,hs,hmean⟩ := independentObjectiveList_spec (nodeInput D f hf) hh
    (resourceNodes D) (fun i => leaf_not_resource D i false)
    (fun i => leaf_not_resource D i true) (fun i => (D.demand i : ℝ)) hd
  refine ⟨L.map (projectOutput D f hf),?_,?_,?_,?_⟩
  · intro he
    have he' := congrArg List.length he
    simp only [List.length_map,List.length_nil] at he'
    exact hn (List.length_eq_zero_iff.mp he')
  · simpa only [List.length_map] using hlen
  · intro routing hr
    obtain ⟨out,hout,rfl⟩ := List.mem_map.mp hr
    exact projectOutput_sourceSupported D f hf out (hs out hout)
  · intro a
    obtain ⟨hb,ht⟩ := hmean (resourceVertex D a) (resource_mem D a)
    rw [nodeInput_opening] at hb
    rw [nodeInput_traffic] at ht
    constructor
    · rw [listMean_map]
      exact (listMean_mono L _ _ (fun out => project_buying_event D f hf out a)).trans hb
    · rw [listMean_map]
      simpa only [project_traffic] using ht

theorem natural_lp_prescribed_marginals (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (hh : 0 < D.requestCount) :
    ∃ outputs : List D.toInstance.IntegralRouting, outputs ≠ [] ∧
      outputs.length ≤ 4*1024^2*(1024+1)*(Fintype.card (NodeReduction.Vertex D))^2 ∧
      (∀ routing ∈ outputs, OriginalSourceSupported D f routing ∧
        ∀ i, (D.toInstance.pathLength (routing.path i) : ℝ) ≤
          121*roundingHeight D.requestCount*D.toInstance.fractionalLength f i) ∧
      ∀ a : Fin D.resourceCount,
        listMean outputs (fun routing => buyingEvent D routing a) ≤
          121*roundingHeight D.requestCount*(f.opening a : ℝ) := by
  let L := independentPrescribedList (nodeInput D f hf) hh (resourceNodes D)
    (fun i => leaf_not_resource D i false) (fun i => leaf_not_resource D i true)
  obtain ⟨hn,hlen,hs,hmean⟩ := independentPrescribedList_spec (nodeInput D f hf) hh (resourceNodes D)
    (fun i => leaf_not_resource D i false) (fun i => leaf_not_resource D i true)
  refine ⟨L.map (projectOutput D f hf),?_,?_,?_,?_⟩
  · intro he
    have he' := congrArg List.length he
    simp only [List.length_map,List.length_nil] at he'
    exact hn (List.length_eq_zero_iff.mp he')
  · simpa only [List.length_map] using hlen
  · intro routing hr
    obtain ⟨out,hout,rfl⟩ := List.mem_map.mp hr
    refine ⟨projectOutput_sourceSupported D f hf out (hs out hout).1,?_⟩
    intro i
    rw [projectOutput_length]
    simpa only [nodeInput_length] using (hs out hout).2 i
  · intro a
    have hb := hmean (resourceVertex D a) (resource_mem D a)
    rw [nodeInput_opening] at hb
    rw [listMean_map]
    exact (listMean_mono L _ _ (fun out => project_buying_event D f hf out a)).trans hb

#print axioms natural_lp_objective_marginals
#print axioms natural_lp_prescribed_marginals
end BuyAtBulkTight.Marginal
