import BuyAtBulkTight.Tariff.GraphCoordinateGrid

/-! A materialized coordinate and its rectangular counter advance form one
real loop iteration. Previously written coordinates remain in the memory. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates
open OAI.Optimization.LinearProgramming RAM RAM.Block

def gridStep (mode : Mode) : Block := .seq (coordinateBlock mode) RectCounter.block

theorem GridInvariant.next {V h : ℕ} {z : Fin V → Fin h → ℚ} {mode : Mode} {B n : ℕ}
    {source initial s : Memory ℚ} (sources : Sources z B source) (old : Stable V h B source initial)
    (inv : GridInvariant mode z B initial (n+1) s) :
    ∃ cost final, Eval (Bounded (workBits B)) (gridStep mode) s cost final ∧
      cost ≤ coordinateBound V h+7 ∧ GridInvariant mode z B initial n final := by
  have rankLess : RectCounter.rank (rows mode h) (h+1) (s.index 0) (s.index 3) (s.index 4) <
      V*rows mode h*(h+1) := by
    rw [inv.cursor]
    have := inv.remaining_le
    change entries mode V h-(n+1) < entries mode V h
    omega
  have vertexLess := RectCounter.vertex_lt_of_rank_lt rankLess
  let v : Fin V := ⟨s.index 0,vertexLess⟩
  let i : Fin (rows mode h) := ⟨s.index 3,inv.row_lt⟩
  let j : Fin (h+1) := ⟨s.index 4,inv.copy_lt⟩
  have currentKey : RectCounter.rank (rows mode h) (h+1) v i j = entries mode V h-(n+1) := inv.cursor
  have nextCount : entries mode V h-n = entries mode V h-(n+1)+1 := by have := inv.remaining_le; omega
  obtain ⟨coordinateCost, middle, coordinateRun, coordinateCount, written, frame, low, nine, eleven⟩ :=
    coordinateBlock_correct sources (inv.stable old) mode v i j rfl inv.vertices inv.commodities rfl rfl
  have zeroMid : middle.index 0 = s.index 0 := low 0 (by decide)
  have rowMid : middle.index 3 = s.index 3 := low 3 (by decide)
  have colMid : middle.index 4 = s.index 4 := low 4 (by decide)
  have rowsMid : middle.index 11 = rows mode h := eleven.trans inv.row_count
  have colsMid : middle.index 9 = h+1 := nine.trans inv.copy_count
  have rowLess : middle.index 3 < middle.index 11 := by rw [rowMid, rowsMid]; exact inv.row_lt
  have colLess : middle.index 4 < middle.index 9 := by rw [colMid, colsMid]; exact inv.copy_lt
  have rowPositive : 0 < middle.index 11 := by omega
  have colPositive : 0 < middle.index 9 := by omega
  obtain ⟨advanceCost, advanceRun, advanceCount⟩ := RectCounter.block_correct middle (workBits B) coordinateRun.safe_end
  have counters := RectCounter.counters middle rowPositive colPositive rowLess colLess
  have rankChange := RectCounter.rank_next middle rowPositive colPositive rowLess colLess
  rw [rowsMid, colsMid, zeroMid, rowMid, colMid, inv.cursor, ← nextCount] at rankChange
  refine ⟨coordinateCost+advanceCost, RectCounter.result middle, coordinateRun.seq advanceRun,
    by omega, advanceRun.safe_end, by have := inv.remaining_le; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rankChange, ?_, ?_⟩
  · have bound := counters.1
    rw [zeroMid] at bound
    omega
  · simpa only [rowsMid] using counters.2.1
  · simpa only [colsMid] using counters.2.2
  · exact (RectCounter.frame middle 1 (by decide) (by decide) (by decide)).trans
      ((low 1 (by decide)).trans inv.vertices)
  · exact (RectCounter.frame middle 2 (by decide) (by decide) (by decide)).trans
      ((low 2 (by decide)).trans inv.commodities)
  · exact (RectCounter.frame middle 9 (by decide) (by decide) (by decide)).trans colsMid
  · exact (RectCounter.frame middle 11 (by decide) (by decide) (by decide)).trans rowsMid
  · intro k hlow outside
    rw [RectCounter.data, frame k hlow (by
      have bound := address_range mode v i j
      omega)]
    exact inv.data_frame k hlow outside
  · intro a b c within
    rw [RectCounter.data]
    by_cases same : RectCounter.rank (rows mode h) (h+1) a b c = RectCounter.rank (rows mode h) (h+1) v i j
    · obtain ⟨va, ib, jc⟩ := RectCounter.rank_injective b.isLt c.isLt i.isLt j.isLt same
      have av : a = v := Fin.ext va
      have bi : b = i := Fin.ext ib
      have cj : c = j := Fin.ext jc
      rw [av, bi, cj]
      exact written
    · have previous : RectCounter.rank (rows mode h) (h+1) a b c < entries mode V h-(n+1) := by
        rw [currentKey] at same
        omega
      have different : address mode V h a b c ≠ address mode V h v i j := by
        unfold address
        exact fun equal => same (Nat.add_left_cancel equal)
      rw [frame _ ((base_low mode V h).trans (address_range mode a b c).1) different]
      exact inv.output a b c previous

end BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates

#print axioms BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates.GridInvariant.next
