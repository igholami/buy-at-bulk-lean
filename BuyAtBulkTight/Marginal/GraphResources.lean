import BuyAtBulkTight.Marginal.PrescribedLengths
import BuyAtBulkTight.Rounding.NaturalLPTheorems

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace BuyAtBulkTight.Marginal.GraphResources
open BuyAtBulk BuyAtBulk.NodeReduction BuyAtBulkTight.Rounding
open BuyAtBulkTight.Rounding.GraphBridge BuyAtBulkTight.Packing
open scoped BigOperators
local instance (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _

def resourceNodes (D : GraphData) : Finset (NodeReduction.Vertex D) :=
  Finset.univ.image (resourceVertex D)

theorem resource_mem (D : GraphData) (a : Fin D.resourceCount) :
    resourceVertex D a ∈ resourceNodes D := Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩

theorem leaf_not_resource (D : GraphData) (i : Fin D.requestCount) (side : Bool) :
    Vertex.leaf i side ∉ resourceNodes D := by
  intro hmem
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hmem
  exact resourceVertex_ne_leaf D a i side ha

theorem nodeInput_opening (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (a : Fin D.resourceCount) :
    (nodeInput D f hf).opening (resourceVertex D a) = (f.opening a : ℝ) := by
  change (nodeOpening D (liftSolution D f) (resourceVertex D a) : ℝ) = _
  rw [nodeOpening_resource]
  rfl

theorem nodeInput_throughput (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    nodeThroughput (nodeInput D f hf) i (resourceVertex D a) =
      (D.toInstance.resourceFlow f i a : ℝ) := by
  classical
  have he : (∑ path : (graph D).Path (.leaf i false) (.leaf i true),
      if resourceVertex D a ∈ path.val.support then
        (liftSolution D f).flow i ((reduced D).encode i path) else 0) =
      D.toInstance.resourceFlow f i a := by
    calc
      _ = ∑ path : (graph D).Path (.leaf i false) (.leaf i true),
          if a ∈ (reduced D).pathResources ⟨i,path⟩ then
            (liftSolution D f).flow i ((reduced D).encode i path) else 0 := by
        apply Finset.sum_congr rfl
        intro path _
        by_cases hm : resourceVertex D a ∈ path.val.support
        · have ha := (reduced_resource_mem D i path a).mpr hm
          simp only [ite_eq_left hm,ite_eq_left ha]
        · have ha : a ∉ (reduced D).pathResources ⟨i,path⟩ :=
            fun ha => hm ((reduced_resource_mem D i path a).mp ha)
          simp only [ite_eq_right hm,ite_eq_right ha]
      _ = (reduced D).toInstance.resourceFlow (liftSolution D f) i a :=
        typed_resourceFlow (reduced D) _ (liftSolution_feasible D f hf) i a
      _ = D.toInstance.resourceFlow f i a :=
        transport_resourceFlow D.toInstance _ (reduced D).toInstance.allowed
          (reduced D).toInstance.uses (liftCode D) (liftCode_uses D) f i a
  change (∑ path : (graph D).Path (.leaf i false) (.leaf i true),
      if resourceVertex D a ∈ path.val.support.toFinset then
        ((liftSolution D f).flow i ((reduced D).encode i path) : ℝ) else 0) = _
  have hc := congrArg (fun q : ℚ => (q : ℝ)) he
  simpa only [Rat.cast_sum,apply_ite,Rat.cast_zero,List.mem_toFinset] using hc

def fractionalLoad (D : GraphData) (f : D.toInstance.FractionalSolution) (a : Fin D.resourceCount) : ℝ :=
  ∑ i, (D.demand i : ℝ) * (D.toInstance.resourceFlow f i a : ℝ)

theorem nodeInput_traffic (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (a : Fin D.resourceCount) :
    fractionalTraffic (nodeInput D f hf) (fun i => (D.demand i : ℝ)) (resourceVertex D a) =
      fractionalLoad D f a := by
  simp only [fractionalTraffic,nodeInput_throughput,fractionalLoad]

def buyingEvent (D : GraphData) (routing : D.toInstance.IntegralRouting) (a : Fin D.resourceCount) : ℝ :=
  if a ∈ D.toInstance.usedResources routing then 1 else 0

def routedLoad (D : GraphData) (routing : D.toInstance.IntegralRouting) (a : Fin D.resourceCount) : ℝ :=
  ∑ i, (D.demand i : ℝ) * if a ∈ D.toInstance.uses (routing.path i) then 1 else 0

theorem project_resource_mem (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (out : IntegralOutput (nodeInput D f hf))
    (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    a ∈ D.toInstance.uses ((projectOutput D f hf out).path i) ↔
      resourceVertex D a ∈ (out.path i).val.support := by
  change a ∈ D.toInstance.uses (projectCode D ((reduced D).encode i (out.path i))) ↔ _
  erw [projectCode_uses,GraphData.uses_encode,reduced_resource_mem]

theorem project_buying_event (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (out : IntegralOutput (nodeInput D f hf))
    (a : Fin D.resourceCount) :
    buyingEvent D (projectOutput D f hf out) a ≤ buyIndicator out (resourceVertex D a) := by
  classical
  by_cases ha : a ∈ D.toInstance.usedResources (projectOutput D f hf out)
  · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ha
    have hm := out.supported i _ ((project_resource_mem D f hf out i a).mp hi)
    simp [buyingEvent,ha,buyIndicator,hm]
  · simpa only [buyingEvent,ite_eq_right ha] using buyIndicator_nonneg out (resourceVertex D a)

theorem project_traffic (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (out : IntegralOutput (nodeInput D f hf))
    (a : Fin D.resourceCount) :
    routedLoad D (projectOutput D f hf out) a = traffic out (fun i => (D.demand i : ℝ)) (resourceVertex D a) := by
  unfold routedLoad traffic
  apply Finset.sum_congr rfl
  intro i _
  unfold pathIndicator
  by_cases hm : a ∈ D.toInstance.uses ((projectOutput D f hf out).path i)
  · have ha := (project_resource_mem D f hf out i a).mp hm
    simp only [ite_eq_left hm,ite_eq_left ha]
  · have ha : resourceVertex D a ∉ (out.path i).val.support :=
      fun ha => hm ((project_resource_mem D f hf out i a).mpr ha)
    simp only [ite_eq_right hm,ite_eq_right ha]

end BuyAtBulkTight.Marginal.GraphResources

namespace BuyAtBulkTight.Marginal
theorem listMean_mono {O : Type*} (L : List O) (f g : O → ℝ) (hfg : ∀ o, f o ≤ g o) :
    listMean L f ≤ listMean L g := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L.length)
  induction L with
  | nil => exact le_rfl
  | cons o L ih => exact add_le_add (hfg o) ih
end BuyAtBulkTight.Marginal
