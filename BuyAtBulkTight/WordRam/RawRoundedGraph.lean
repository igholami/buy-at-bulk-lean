import BuyAtBulkTight.WordRam.RawRoundedInstance
import BuyAtBulk.Model.GraphInstance

/-!
# The actual graph after binary-input rounding

The graph, terminals, resource locations, and request set are copied exactly.
Only the three coefficient arrays change, to the values decoded from the
raw-input machine outputs.  No canonicalization of input fractions is used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace BuyAtBulkTight.WordRam
open BuyAtBulk BuyAtBulk.EdgeOnlyGap
open scoped BigOperators

structure RawGraphInput (D : GraphData) where
  buying : Fin D.resourceCount → BinaryRatio
  length : Fin D.resourceCount → BinaryRatio
  demand : Fin D.requestCount → BinaryRatio
  buying_value : ∀ a, (buying a).value = D.buying a
  length_value : ∀ a, (length a).value = D.length a
  demand_value : ∀ i, (demand i).value = D.demand i

def RawGraphInput.toInstance {D : GraphData} (data : RawGraphInput D) :
    RawInstanceInput D.toInstance where
  buying := data.buying
  length := data.length
  demand := data.demand
  buying_value := data.buying_value
  length_value := data.length_value
  demand_value := data.demand_value

def RawGraphInput.bitCount {D : GraphData} (data : RawGraphInput D) : ℕ :=
  (∑ a, (data.buying a).bitCount) + (∑ a, (data.length a).bitCount) +
    ∑ i, (data.demand i).bitCount

def roundRawGraph (D : GraphData) (data : RawGraphInput D) : GraphData where
  Vertex := D.Vertex
  vertexFintype := D.vertexFintype
  graph := D.graph
  resourceCount := D.resourceCount
  requestCount := D.requestCount
  source := D.source
  target := D.target
  location := D.location
  location_injective := D.location_injective
  location_valid := D.location_valid
  buying := fun a => (data.buying a).rounded.value
  length := fun a => (data.length a).rounded.value
  demand := fun i => (data.demand i).rounded.value
  buying_nonneg := fun a => (data.buying a).rounded_nonneg
  length_nonneg := fun a => (data.length a).rounded_nonneg
  demand_pos := fun i => (data.demand i).rounded_pos (by
    rw [data.demand_value]
    exact D.demand_pos i)

@[simp] theorem roundRawGraph_graph (D : GraphData) (data : RawGraphInput D) :
    (roundRawGraph D data).graph = D.graph := rfl

@[simp] theorem roundRawGraph_decode (D : GraphData) (data : RawGraphInput D)
    (p : Fin D.toInstance.pathCount) : (roundRawGraph D data).decode p = D.decode p := rfl

@[simp] theorem roundRawGraph_pathResources (D : GraphData) (data : RawGraphInput D)
    (p : D.TaggedPath) : (roundRawGraph D data).pathResources p = D.pathResources p := by
  classical
  ext a
  simp only [GraphData.pathResources, roundRawGraph, Finset.mem_filter, Finset.mem_univ, true_and]
  cases D.location a <;> rfl

@[simp] theorem roundRawGraph_uses (D : GraphData) (data : RawGraphInput D)
    (p : Fin D.toInstance.pathCount) :
    (roundRawGraph D data).toInstance.uses p = D.toInstance.uses p := by
  change (roundRawGraph D data).pathResources ((roundRawGraph D data).decode p) = _
  rw [roundRawGraph_pathResources, roundRawGraph_decode]

@[simp] theorem roundRawGraph_toInstance (D : GraphData) (data : RawGraphInput D) :
    (roundRawGraph D data).toInstance = roundRawInstance D.toInstance data.toInstance := by
  unfold GraphData.toInstance roundRawInstance RawGraphInput.toInstance roundRawGraph
  congr 1
  funext p
  exact roundRawGraph_uses D data p

/-- The same opening and simple-path coordinates on the rounded graph. -/
def roundRawGraphSolution (D : GraphData) (data : RawGraphInput D)
    (f : D.toInstance.FractionalSolution) : (roundRawGraph D data).toInstance.FractionalSolution :=
  ⟨f.opening, f.flow⟩

@[simp] theorem roundRawGraph_feasible (D : GraphData) (data : RawGraphInput D)
    (f : D.toInstance.FractionalSolution) :
    (roundRawGraph D data).toInstance.Feasible (roundRawGraphSolution D data f) ↔
      D.toInstance.Feasible f := by
  unfold Instance.Feasible Instance.resourceFlow
  simp only [roundRawGraphSolution, roundRawGraph_pathResources, roundRawGraph_decode]
  rfl

@[simp] theorem roundRawGraph_realFeasible (D : GraphData) (data : RawGraphInput D)
    (f : RealFractionalSolution D.toInstance) :
    RealFeasible (roundRawGraph D data).toInstance f ↔ RealFeasible D.toInstance f := by
  unfold RealFeasible
  simp only [roundRawGraph_pathResources, roundRawGraph_decode]
  rfl

theorem roundRawGraph_realObjective_eq (D : GraphData) (data : RawGraphInput D)
    (f : RealFractionalSolution D.toInstance) :
    realLPObjective (roundRawGraph D data).toInstance f =
      realLPObjective (roundRawInstance D.toInstance data.toInstance) f := by
  unfold realLPObjective Instance.pathLength
  simp only [roundRawGraph_pathResources, roundRawGraph_decode]
  rfl

theorem roundRawGraph_realObjective_bounds (D : GraphData) (data : RawGraphInput D)
    (f : RealFractionalSolution D.toInstance) (feasible : RealFeasible D.toInstance f) :
    realLPObjective D.toInstance f ≤ realLPObjective (roundRawGraph D data).toInstance f ∧
      realLPObjective (roundRawGraph D data).toInstance f ≤
        (inputFactor : ℝ) ^ 2 * realLPObjective D.toInstance f := by
  rw [roundRawGraph_realObjective_eq]
  exact roundRawInstance_realObjective_bounds D.toInstance data.toInstance f feasible

theorem roundRawGraph_codes (D : GraphData) (data : RawGraphInput D) :
    (∀ a, (roundRawGraph D data).buying a = (Dyadic.decode18 (data.buying a).code).value) ∧
    (∀ a, (roundRawGraph D data).length a = (Dyadic.decode18 (data.length a).code).value) ∧
    (∀ i, (roundRawGraph D data).demand i = (Dyadic.decode18 (data.demand i).code).value) :=
  roundRawInstance_codes D.toInstance data.toInstance

theorem RawGraphInput.coefficient_bits {D : GraphData} (data : RawGraphInput D)
    (inputBits problemSize : ℕ) (size : data.bitCount ≤ inputBits) :
    (∀ a, (data.buying a).code.size ≤ wordLength inputBits problemSize + 25) ∧
    (∀ a, (data.length a).code.size ≤ wordLength inputBits problemSize + 25) ∧
    (∀ i, (data.demand i).code.size ≤ wordLength inputBits problemSize + 25) := by
  have buyingBound : ∀ a, (data.buying a).bitCount ≤ data.bitCount := by
    intro a
    have single := Finset.single_le_sum (fun b (_ : b ∈ Finset.univ) =>
      Nat.zero_le (data.buying b).bitCount) (Finset.mem_univ a)
    exact single.trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  have lengthBound : ∀ a, (data.length a).bitCount ≤ data.bitCount := by
    intro a
    have single := Finset.single_le_sum (fun b (_ : b ∈ Finset.univ) =>
      Nat.zero_le (data.length b).bitCount) (Finset.mem_univ a)
    exact single.trans (Nat.le_add_left _ _ |>.trans (Nat.le_add_right _ _))
  have demandBound : ∀ i, (data.demand i).bitCount ≤ data.bitCount := by
    intro i
    have single := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
      Nat.zero_le (data.demand j).bitCount) (Finset.mem_univ i)
    exact single.trans (Nat.le_add_left _ _)
  exact ⟨fun a => (data.buying a).code_bits inputBits problemSize ((buyingBound a).trans size),
    fun a => (data.length a).code_bits inputBits problemSize ((lengthBound a).trans size),
    fun i => (data.demand i).code_bits inputBits problemSize ((demandBound i).trans size)⟩

#print axioms roundRawGraph_realObjective_bounds
#print axioms roundRawGraph_feasible
#print axioms roundRawGraph_codes
#print axioms RawGraphInput.coefficient_bits

end BuyAtBulkTight.WordRam
