import BuyAtBulkTight.Tariff.ClonePackingCoordinate

/-! The full ordinary-clone packing loop. Its iteration order follows the
physical source layout, while the written output is in commodity-major order.
Both arrays retain every previously written coordinate. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.ClonePacking
open OAI.Optimization.LinearProgramming RAM RAM.Block
open CloneAssembly GraphCoordinates

def count (V h : ℕ) : ℕ := V*h*(h+1)
def step : Block := .seq block RectCounter.block

structure Invariant {V h : ℕ} (T : ℕ) (z : Fin V → Fin h → ℚ) (B : ℕ)
    (source initial : Memory ℚ) (remaining : ℕ) (s : Memory ℚ) : Prop where
  stable : Stable V h B source s
  remaining_le : remaining ≤ count V h
  vertex_le : s.index 0 ≤ V
  row_lt : s.index 3 < h
  copy_lt : s.index 4 < h+1
  vertices : s.index 1 = V
  commodities : s.index 2 = h
  copy_count : s.index 9 = h+1
  row_count : s.index 11 = h
  nodes_base : s.index 16 = nodesBase V h T
  q_base : s.index 17 = qBase V h T
  clone_count : s.index 18 = clones V h T
  saved_count : s.index 5 = initial.index 5
  saved_terminal_base : s.index 19 = initial.index 19
  cursor : RectCounter.rank h (h+1) (s.index 0) (s.index 3) (s.index 4) = count V h-remaining
  data_frame : ∀ k, 1 ≤ k → (k < nodesBase V h T ∨ flowBase V h T ≤ k) → s.data k = initial.data k
  output : ∀ (v : Fin V) (i : Fin h) (j : Fin (h+1)),
    RectCounter.rank h (h+1) v i j < count V h-remaining →
      s.data (qAddress V h T i (ordinaryClone (T := T) v j)) = RationalCopies.proportion (z v) i (copyAt j) ∧
      s.data (CloneAssembly.nodeAddress V h T i (ordinaryClone (T := T) v j)) = RationalCopies.proportion (z v) i (copyAt j)*z v i

theorem Invariant.next {V h T B n A : ℕ} {z : Fin V → Fin h → ℚ} {source initial s : Memory ℚ}
    (values : GraphClone.Output z source)
    (bounds : V ≤ A ∧ h+1 ≤ A ∧ nodesBase V h T ≤ A ∧ qBase V h T ≤ A ∧ clones V h T ≤ A)
    (inv : Invariant T z B source initial (n+1) s) :
    ∃ cost final, Eval (Bounded B) step s cost final ∧ cost ≤ headerBound A+11 ∧
      Invariant T z B source initial n final := by
  have rankLess : RectCounter.rank h (h+1) (s.index 0) (s.index 3) (s.index 4) < V*h*(h+1) := by
    rw [inv.cursor]
    change count V h-(n+1) < count V h
    have := inv.remaining_le
    omega
  have vertexLess := RectCounter.vertex_lt_of_rank_lt rankLess
  let v : Fin V := ⟨s.index 0,vertexLess⟩
  let i : Fin h := ⟨s.index 3,inv.row_lt⟩
  let j : Fin (h+1) := ⟨s.index 4,inv.copy_lt⟩
  have currentKey : RectCounter.rank h (h+1) v i j = count V h-(n+1) := inv.cursor
  have nextCount : count V h-n = count V h-(n+1)+1 := by have := inv.remaining_le; omega
  obtain ⟨packCost, middle, packRun, packCount, qWritten, nodeWritten, frame, low, params, stable⟩ :=
    coordinate_correct values inv.stable v i j A rfl inv.vertices inv.commodities rfl rfl
      inv.nodes_base inv.q_base inv.clone_count bounds
  have zeroMid : middle.index 0 = s.index 0 := low 0 (by decide)
  have rowMid : middle.index 3 = s.index 3 := low 3 (by decide)
  have colMid : middle.index 4 = s.index 4 := low 4 (by decide)
  have rowsMid : middle.index 11 = h := (params 11 (by decide) (by decide) (by decide)).trans inv.row_count
  have colsMid : middle.index 9 = h+1 := (params 9 (by decide) (by decide) (by decide)).trans inv.copy_count
  have rowLess : middle.index 3 < middle.index 11 := by rw [rowMid,rowsMid]; exact inv.row_lt
  have colLess : middle.index 4 < middle.index 9 := by rw [colMid,colsMid]; exact inv.copy_lt
  have rowPositive : 0 < middle.index 11 := by omega
  have colPositive : 0 < middle.index 9 := by omega
  obtain ⟨advanceCost, advanceRun, advanceCount⟩ := RectCounter.block_correct middle B packRun.safe_end
  have counters := RectCounter.counters middle rowPositive colPositive rowLess colLess
  have rankChange := RectCounter.rank_next middle rowPositive colPositive rowLess colLess
  rw [rowsMid,colsMid,zeroMid,rowMid,colMid,inv.cursor,←nextCount] at rankChange
  have advanceFrame (k : ℕ) (ne0 : k ≠ 0) (ne3 : k ≠ 3) (ne4 : k ≠ 4) :
      (RectCounter.result middle).index k = middle.index k := RectCounter.frame middle k ne0 ne3 ne4
  refine ⟨packCost+advanceCost, RectCounter.result middle, packRun.seq advanceRun, by omega,
    ⟨advanceRun.safe_end, ?_⟩, by have := inv.remaining_le; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, rankChange, ?_, ?_⟩
  · simpa only [RectCounter.data] using stable.original
  · have bound := counters.1
    rw [zeroMid] at bound
    omega
  · simpa only [rowsMid] using counters.2.1
  · simpa only [colsMid] using counters.2.2
  · exact (advanceFrame 1 (by decide) (by decide) (by decide)).trans ((low 1 (by decide)).trans inv.vertices)
  · exact (advanceFrame 2 (by decide) (by decide) (by decide)).trans ((low 2 (by decide)).trans inv.commodities)
  · exact (advanceFrame 9 (by decide) (by decide) (by decide)).trans colsMid
  · exact (advanceFrame 11 (by decide) (by decide) (by decide)).trans rowsMid
  · exact (advanceFrame 16 (by decide) (by decide) (by decide)).trans
      ((params 16 (by decide) (by decide) (by decide)).trans inv.nodes_base)
  · exact (advanceFrame 17 (by decide) (by decide) (by decide)).trans
      ((params 17 (by decide) (by decide) (by decide)).trans inv.q_base)
  · exact (advanceFrame 18 (by decide) (by decide) (by decide)).trans
      ((params 18 (by decide) (by decide) (by decide)).trans inv.clone_count)
  · exact (advanceFrame 5 (by decide) (by decide) (by decide)).trans ((low 5 (by decide)).trans inv.saved_count)
  · exact (advanceFrame 19 (by decide) (by decide) (by decide)).trans
      ((params 19 (by decide) (by decide) (by decide)).trans inv.saved_terminal_base)
  · intro k positive outside
    have qRange := q_range i (ordinaryClone (T := T) v j)
    have nodeRange := node_range i (ordinaryClone (T := T) v j)
    have separate := nodes_before_q V h T
    have originBefore : origin V h T ≤ flowBase V h T := by unfold flowBase qBase; omega
    have nodeStart : nodesBase V h T ≤ qBase V h T := by unfold qBase origin; omega
    rw [RectCounter.data, frame k positive (by omega) (by omega)]
    exact inv.data_frame k positive outside
  · intro a b c within
    rw [RectCounter.data]
    by_cases same : RectCounter.rank h (h+1) a b c = RectCounter.rank h (h+1) v i j
    · obtain ⟨va, ib, jc⟩ := RectCounter.rank_injective b.isLt c.isLt i.isLt j.isLt same
      have av : a = v := Fin.ext va
      have bi : b = i := Fin.ext ib
      have cj : c = j := Fin.ext jc
      rw [av,bi,cj]
      exact ⟨qWritten,nodeWritten⟩
    · have previous : RectCounter.rank h (h+1) a b c < count V h-(n+1) := by
        rw [currentKey] at same
        omega
      have qDifferent : qAddress V h T b (ordinaryClone (T := T) a c) ≠ qAddress V h T i (ordinaryClone (T := T) v j) := by
        intro equal
        obtain ⟨bi,ac⟩ := qAddress_injective equal
        obtain ⟨av,cj⟩ := ordinaryClone_injective ac
        apply same
        rw [av,bi,cj]
      have nodeDifferent : CloneAssembly.nodeAddress V h T b (ordinaryClone (T := T) a c) ≠
          CloneAssembly.nodeAddress V h T i (ordinaryClone (T := T) v j) := by
        intro equal
        obtain ⟨bi,ac⟩ := nodeAddress_injective equal
        obtain ⟨av,cj⟩ := ordinaryClone_injective ac
        apply same
        rw [av,bi,cj]
      have nodeLow : 1 ≤ CloneAssembly.nodeAddress V h T b (ordinaryClone (T := T) a c) := by
        have lowBase := source_low V h
        have lowNode := (node_range b (ordinaryClone (T := T) a c)).1
        unfold nodesBase at lowNode
        omega
      have qLow : 1 ≤ qAddress V h T b (ordinaryClone (T := T) a c) := by
        have lowBase := source_low V h
        have lowQ := (q_range b (ordinaryClone (T := T) a c)).1
        unfold qBase origin nodesBase at lowQ
        omega
      rw [frame _ qLow qDifferent (node_q_different i b (ordinaryClone (T := T) v j) (ordinaryClone (T := T) a c)).symm,
        frame _ nodeLow (node_q_different b i (ordinaryClone (T := T) a c) (ordinaryClone (T := T) v j)) nodeDifferent]
      exact inv.output a b c previous

end BuyAtBulkTight.Tariff.RationalMachine.ClonePacking

#print axioms BuyAtBulkTight.Tariff.RationalMachine.ClonePacking.Invariant.next
