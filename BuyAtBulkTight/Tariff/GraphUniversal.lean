import BuyAtBulkTight.Tariff.GraphLayers

/-! Universal tariff rounding in the original node-and-edge graph model. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphLayers
open BuyAtBulk BuyAtBulk.NodeReduction BuyAtBulkTight.Rounding
open BuyAtBulkTight.Rounding.GraphBridge BuyAtBulkTight.Marginal.GraphResources
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance (D : GraphData) : DecidableEq D.Vertex := Classical.decEq _

variable (D : GraphData) (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f)

abbrev SplitRouting := ∀ i, (splitGraph D).Path ((splitInput D f hf).source i) ((splitInput D f hf).target i)

def projectRouting (paths : SplitRouting D f hf) : D.toInstance.IntegralRouting where
  path i := D.encode i (NodeReduction.projectPath D i ((nodeInput D f hf).pullPath (splitIso D) i (paths i)))
  allowed_path i := D.allowed_encode i _

theorem project_resource_mem (paths : SplitRouting D f hf) (i : Fin D.requestCount)
    (a : Fin D.resourceCount) :
    a ∈ D.toInstance.uses ((projectRouting D f hf paths).path i) ↔
      Sum.inl (D.location a) ∈ (paths i).val.support := by
  change a ∈ D.toInstance.uses (D.encode i (NodeReduction.projectPath D i
    ((nodeInput D f hf).pullPath (splitIso D) i (paths i)))) ↔ _
  rw [GraphData.uses_encode,projectPath_resources,reduced_resource_mem]
  rw [FinitePathLP.pullPath_support,splitIso_resource]

theorem project_traffic (paths : SplitRouting D f hf) (a : Fin D.resourceCount) :
    routedLoad D (projectRouting D f hf paths) a =
      LayerCloning.originalTraffic (splitInput D f hf) (demand D) paths (D.location a) := by
  unfold routedLoad LayerCloning.originalTraffic
  apply Finset.sum_congr rfl
  intro i _
  by_cases hm : a ∈ D.toInstance.uses ((projectRouting D f hf paths).path i)
  · have hm' := (project_resource_mem D f hf paths i a).mp hm
    simp only [ite_eq_left hm,ite_eq_left hm',mul_one,demand]
  · have hm' : Sum.inl (D.location a) ∉ (paths i).val.support :=
      fun h => hm ((project_resource_mem D f hf paths i a).mpr h)
    simp only [ite_eq_right hm,ite_eq_right hm',mul_zero]

/-- One polynomial-size uniform family controls every original node and
edge resource for every admissible tariff.  The layer benchmark is
computed directly from the original natural LP's resource throughputs. -/
theorem universal_graph_routing_family (hh : 0 < D.requestCount) :
    ∃ (n : ℕ) (hn : 0 < n) (routes : Fin n → D.toInstance.IntegralRouting),
      n ≤ 4*1024^2*(1024+1)*
        (2*(Fintype.card (Ordinary D)*(D.requestCount+1)+2*D.requestCount))^2 ∧
      (∀ (a : Fin D.resourceCount) (C : ℝ → ℝ), C 0 = 0 →
        MonotoneOn C (Set.Icc 0 (∑ i, demand D i)) →
        ConcaveOn ℝ (Set.Icc 0 (∑ i, demand D i)) C →
        (uniformLaw n hn).expect (fun ω => C (routedLoad D (routes ω) a)) ≤
          (69 * roundingHeight D.requestCount) * (resourceLayers D f hf a).payment C) ∧
      (∀ (a : Fin D.resourceCount) (C : ℝ → ℝ), C 0 = 0 →
        MonotoneOn C (Set.Icc 0 (∑ i, demand D i)) →
        SubadditiveOn (∑ i, demand D i) C →
        (uniformLaw n hn).expect (fun ω => C (routedLoad D (routes ω) a)) ≤
          (138 * roundingHeight D.requestCount) * (resourceLayers D f hf a).payment C) := by
  obtain ⟨n,hn,paths,size,concave,subadditive⟩ :=
    LayerCloning.universal_routing_family (splitInput D f hf) hh (demand D) (demand_pos D)
      (fun i => ⟨(i,false),split_source D f hf i⟩)
      (fun i => ⟨(i,true),split_target D f hf i⟩)
  refine ⟨n,hn,fun ω => projectRouting D f hf (paths ω),?_,?_,?_⟩
  · simpa only [Terminals,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm D.requestCount 2] using size
  · intro a C h0 mono hc
    have b := concave (D.location a) C h0 mono hc
    rw [split_layers] at b
    simpa only [project_traffic] using b
  · intro a C h0 mono hs
    have b := subadditive (D.location a) C h0 mono hs
    rw [split_layers] at b
    simpa only [project_traffic] using b

#print axioms universal_graph_routing_family
end BuyAtBulkTight.Tariff.GraphLayers
