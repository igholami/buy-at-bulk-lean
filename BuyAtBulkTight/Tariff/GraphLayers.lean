import BuyAtBulkTight.Tariff.UniversalRoutings
import BuyAtBulkTight.Marginal.GraphResources
import BuyAtBulkTight.Rounding.Reindex

/-! Exact throughput-layer benchmarks for original node and edge resources. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphLayers
open BuyAtBulk BuyAtBulk.NodeReduction BuyAtBulkTight.Rounding
open BuyAtBulkTight.Rounding.GraphBridge BuyAtBulkTight.Marginal.GraphResources
open scoped BigOperators
local instance (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance (D : GraphData) : DecidableEq D.Vertex := Classical.decEq _

abbrev Ordinary (D : GraphData) := D.Vertex ⊕ Sym2 D.Vertex
abbrev Terminals (D : GraphData) := Fin D.requestCount × Bool

def vertexEquiv (D : GraphData) : NodeReduction.Vertex D ≃ Ordinary D ⊕ Terminals D where
  toFun
    | .original v => .inl (.inl v)
    | .edge e => .inl (.inr e)
    | .leaf i side => .inr (i,side)
  invFun
    | .inl (.inl v) => .original v
    | .inl (.inr e) => .edge e
    | .inr (i,side) => .leaf i side
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (v | e) | ⟨i,side⟩ <;> rfl

abbrev splitGraph (D : GraphData) := (graph D).comap (vertexEquiv D).symm
def splitIso (D : GraphData) : graph D ≃g splitGraph D := Reindex.graphIso (vertexEquiv D) (graph D)

@[simp] theorem splitIso_resource (D : GraphData) (a : Fin D.resourceCount) :
    splitIso D (resourceVertex D a) = Sum.inl (D.location a) := by
  change vertexEquiv D (resourceVertex D a) = _
  cases ha : D.location a <;> simp [resourceVertex,ha,vertexEquiv]

@[simp] theorem splitIso_leaf (D : GraphData) (i : Fin D.requestCount) (side : Bool) :
    splitIso D (.leaf i side) = Sum.inr (i,side) := rfl

def splitInput (D : GraphData) (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f) :=
  (nodeInput D f hf).reindex (splitIso D)

theorem split_source (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (i : Fin D.requestCount) :
    (splitInput D f hf).source i = Sum.inr (i,false) := rfl

theorem split_target (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (i : Fin D.requestCount) :
    (splitInput D f hf).target i = Sum.inr (i,true) := rfl

def demand (D : GraphData) (i : Fin D.requestCount) : ℝ := D.demand i
theorem demand_pos (D : GraphData) (i : Fin D.requestCount) : 0 < demand D i := by
  unfold demand
  exact_mod_cast D.demand_pos i

theorem throughput_nonneg (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    (0 : ℝ) ≤ D.toInstance.resourceFlow f i a := by
  have h : 0 ≤ D.toInstance.resourceFlow f i a := by
    unfold Instance.resourceFlow
    apply Finset.sum_nonneg
    intro p _
    split_ifs
    · exact hf.2.1 i p
    · exact le_rfl
  exact_mod_cast h

theorem throughput_le_one (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    (D.toInstance.resourceFlow f i a : ℝ) ≤ 1 := by
  have h := (hf.2.2.2.2 i a).trans (hf.1 a).2
  exact_mod_cast h

def resourceLayers (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (a : Fin D.resourceCount) : ThroughputLayers D.requestCount :=
  sortedLayers (fun i => (D.toInstance.resourceFlow f i a : ℝ)) (demand D)
    (fun i => throughput_nonneg D f hf i a) (fun i => throughput_le_one D f hf i a) (demand_pos D)

theorem split_throughput (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (i : Fin D.requestCount) (a : Fin D.resourceCount) :
    LayerCloning.throughput (splitInput D f hf) i (Sum.inl (D.location a)) =
      (D.toInstance.resourceFlow f i a : ℝ) := by
  rw [← splitIso_resource]
  change LayerCloning.throughput ((nodeInput D f hf).reindex (splitIso D)) i _ = _
  unfold LayerCloning.throughput
  rw [FinitePathLP.reindex_resourceLoad_apply]
  exact nodeInput_throughput D f hf i a

theorem split_layers (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (a : Fin D.resourceCount) :
    LayerCloning.layers (splitInput D f hf) (demand D) (demand_pos D) (D.location a) =
      resourceLayers D f hf a := by
  unfold LayerCloning.layers resourceLayers
  simp only [split_throughput]

end BuyAtBulkTight.Tariff.GraphLayers
