import BuyAtBulkTight.Tariff.GraphUniversal
import BuyAtBulkTight.Tariff.MenuRounding

/-! Prescribed menus on original node and edge resources. -/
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

def zeroMenu : IndexedMenu where
  count := 1
  positive := by omega
  menu := ⟨fun _ => 0,fun _ => 0,fun _ => le_rfl,fun _ => le_rfl⟩

@[simp] theorem zeroMenu_value (u : ℝ) : zeroMenu.value u = 0 := by
  simp [IndexedMenu.value,FiniteMenu.value,FiniteMenu.line,zeroMenu]

def extendedMenu (D : GraphData) (menu : Fin D.resourceCount → IndexedMenu) (v : Ordinary D) : IndexedMenu :=
  if hv : ∃ a, D.location a = v then menu (Classical.choose hv) else zeroMenu

@[simp] theorem extendedMenu_at (D : GraphData) (menu : Fin D.resourceCount → IndexedMenu)
    (a : Fin D.resourceCount) : extendedMenu D menu (D.location a) = menu a := by
  have ha : ∃ b, D.location b = D.location a := ⟨a,rfl⟩
  rw [extendedMenu,dif_pos ha]
  congr 1
  exact D.location_injective (Classical.choose_spec ha)

theorem extendedMenu_off (D : GraphData) (menu : Fin D.resourceCount → IndexedMenu)
    (v : Ordinary D) (hv : ¬ ∃ a, D.location a = v) : extendedMenu D menu v = zeroMenu :=
  dif_neg hv

theorem ordinary_sum (D : GraphData) (g : Ordinary D → ℝ)
    (zero : ∀ v, (¬ ∃ a, D.location a = v) → g v = 0) :
    (∑ v : Ordinary D, g v) = ∑ a, g (D.location a) := by
  classical
  let S := Finset.univ.image D.location
  calc
    _ = ∑ v ∈ S, g v := (Finset.sum_subset (Finset.subset_univ S) (by
      intro v _ hv
      apply zero v
      rintro ⟨a,ha⟩
      exact hv (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩))).symm
    _ = _ := Finset.sum_image (fun _ _ _ _ he => D.location_injective he)

theorem extended_payment (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (menu : Fin D.resourceCount → IndexedMenu) :
    (∑ v : Ordinary D, (LayerCloning.layers (splitInput D f hf) (demand D) (demand_pos D) v).payment
      (extendedMenu D menu v).value) = ∑ a, (resourceLayers D f hf a).payment (menu a).value := by
  rw [ordinary_sum D _ (by
    intro v hv
    rw [extendedMenu_off D menu v hv]
    simp [ThroughputLayers.payment])]
  apply Finset.sum_congr rfl
  intro a _
  rw [extendedMenu_at,split_layers]

/-- Every feasible original natural-LP routing can be rounded for
prescribed finite menus at exactly `68.4 H` times its layer payment. -/
theorem finite_menu_graph_routing (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (hh : 0 < D.requestCount)
    (menu : Fin D.resourceCount → IndexedMenu) :
    ∃ routing : D.toInstance.IntegralRouting,
      (∑ a, (menu a).value (routedLoad D routing a)) ≤
        (342/5 : ℝ) * roundingHeight D.requestCount *
          ∑ a, (resourceLayers D f hf a).payment (menu a).value := by
  obtain ⟨paths,cost⟩ := MenuRounding.menu_routing_exists (splitInput D f hf) hh
    (demand D) (demand_pos D) (extendedMenu D menu)
    (fun i => ⟨(i,false),split_source D f hf i⟩)
    (fun i => ⟨(i,true),split_target D f hf i⟩)
  rw [extended_payment] at cost
  rw [ordinary_sum D _ (by
    intro v hv
    rw [extendedMenu_off D menu v hv,zeroMenu_value])] at cost
  refine ⟨projectRouting D f hf paths,?_⟩
  simpa only [extendedMenu_at,project_traffic] using cost

#print axioms finite_menu_graph_routing
end BuyAtBulkTight.Tariff.GraphLayers
