import BuyAtBulkTight.Tariff.ClonePackingHeaders

/-! One actual ordinary-clone packing iteration. Its values are copied from
the already computed layer/node memory, and all original graph coordinates
survive the writes to the separate packed arrays. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.ClonePacking
open OAI.Optimization.LinearProgramming RAM RAM.Block
open CloneAssembly GraphCoordinates

def block : Block := .seq headerBlock CopyPair.block

structure Stable (V h B : ℕ) (source current : Memory ℚ) : Prop where
  safe : Bounded B current
  original : ∀ k, 6 ≤ k → k < GraphClone.workspaceEnd V h → current.data k = source.data k

theorem coordinate_correct {V h T B : ℕ} {z : Fin V → Fin h → ℚ} {source m : Memory ℚ}
    (values : GraphClone.Output z source) (stable : Stable V h B source m)
    (v : Fin V) (i : Fin h) (j : Fin (h+1)) (A : ℕ)
    (current : m.index 0 = v.val) (vertices : m.index 1 = V) (commodities : m.index 2 = h)
    (commodity : m.index 3 = i.val) (copy : m.index 4 = j.val)
    (nodeBase : m.index 16 = nodesBase V h T) (proportionBase : m.index 17 = qBase V h T)
    (cloneCount : m.index 18 = clones V h T)
    (bounds : V ≤ A ∧ h+1 ≤ A ∧ nodesBase V h T ≤ A ∧ qBase V h T ≤ A ∧ clones V h T ≤ A) :
    ∃ cost final, Eval (Bounded B) block m cost final ∧ cost ≤ headerBound A+4 ∧
      final.data (qAddress V h T i (ordinaryClone (T := T) v j)) = RationalCopies.proportion (z v) i (copyAt j) ∧
      final.data (CloneAssembly.nodeAddress V h T i (ordinaryClone (T := T) v j)) = RationalCopies.proportion (z v) i (copyAt j)*z v i ∧
      (∀ k, 1 ≤ k → k ≠ qAddress V h T i (ordinaryClone (T := T) v j) →
        k ≠ CloneAssembly.nodeAddress V h T i (ordinaryClone (T := T) v j) → final.data k = m.data k) ∧
      (∀ k, k < 6 → final.index k = m.index k) ∧
      (∀ k, 9 ≤ k → k < 20 → k ≠ 12 → final.index k = m.index k) ∧
      Stable V h B source final := by
  have inputs : v.val ≤ A ∧ V ≤ A ∧ h ≤ A ∧ i.val ≤ A ∧ j.val ≤ A ∧
      nodesBase V h T ≤ A ∧ qBase V h T ≤ A ∧ clones V h T ≤ A := by
    have hv := v.isLt
    have hi := i.isLt
    have hj := j.isLt
    omega
  obtain ⟨headCost, middle, headRun, headCount, data, readQ, writeQ, readNode, writeNode, low, params, _⟩ :=
    header_correct m B V h T v i j A stable.safe current vertices commodities commodity copy
      nodeBase proportionBase cloneCount inputs
  have qLow : 1 ≤ middle.index 7 := by
    rw [writeQ]
    have before := (q_range i (ordinaryClone (T := T) v j)).1
    have start := source_low V h
    dsimp only [ordinaryClone] at before
    unfold qBase origin nodesBase at before
    omega
  have nodeSourceLow : 1 ≤ middle.index 8 := by
    rw [readNode]
    unfold GraphCoordinates.nodeAddress GraphCoordinates.nodeBase GraphLayers.sortedBase
    omega
  have nodeDifferent : middle.index 8 ≠ middle.index 7 := by
    rw [readNode, writeQ]
    have before := (ordinary_data_before v i j).2
    have after := (q_range i (ordinaryClone (T := T) v j)).1
    dsimp only [ordinaryClone] at after
    unfold qBase origin nodesBase at after
    omega
  have separate : middle.index 7 ≠ middle.index 12 := by
    rw [writeQ, writeNode]
    exact (node_q_different i i (ordinaryClone (T := T) v j) (ordinaryClone (T := T) v j)).symm
  have copyRun := CopyPair.block_correct middle B headRun.safe_end nodeSourceLow nodeDifferent
  have outputs := CopyPair.output middle qLow separate
  have qValue : middle.data (middle.index 6) = RationalCopies.proportion (z v) i (copyAt j) := by
    rw [readQ, data, stable.original _ ?_ (ordinary_data_before v i j).1]
    · exact values.proportions v i j
    · unfold GraphLayers.copyBase LayerSegment.proportionBase GraphLayers.sortedBase
      omega
  have nodeValue : middle.data (middle.index 8) = RationalCopies.proportion (z v) i (copyAt j)*z v i := by
    rw [readNode, data, stable.original _ ?_ (ordinary_data_before v i j).2]
    · exact values.nodes v i j
    · unfold GraphCoordinates.nodeAddress GraphCoordinates.nodeBase GraphLayers.sortedBase
      omega
  have frame (k : ℕ) (positive : 1 ≤ k)
      (notQ : k ≠ qAddress V h T i (ordinaryClone (T := T) v j))
      (notNode : k ≠ CloneAssembly.nodeAddress V h T i (ordinaryClone (T := T) v j)) :
      (CopyPair.result middle).data k = m.data k := by
    rw [CopyPair.frame middle k positive (by simpa only [writeQ, ordinaryClone] using notQ)
      (by simpa only [writeNode, ordinaryClone] using notNode), data]
  refine ⟨headCost+4, CopyPair.result middle, headRun.seq copyRun, by omega, ?_, ?_, frame,
    low, params, copyRun.safe_end, ?_⟩
  · simpa only [writeQ, qValue, ordinaryClone] using outputs.1
  · simpa only [writeNode, nodeValue, ordinaryClone] using outputs.2
  · intro k lowK before
    have nodeAfter := (node_range i (ordinaryClone (T := T) v j)).1
    have qAfter := (q_range i (ordinaryClone (T := T) v j)).1
    have qAfterNode := nodes_before_q V h T
    have sourceNode := source_before_nodes V h T
    rw [frame k (by omega) (by
      unfold qBase origin at qAfter
      omega) (by omega)]
    exact stable.original k lowK before

end BuyAtBulkTight.Tariff.RationalMachine.ClonePacking

#print axioms BuyAtBulkTight.Tariff.RationalMachine.ClonePacking.coordinate_correct
