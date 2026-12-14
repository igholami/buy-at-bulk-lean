import BuyAtBulkTight.Tariff.GraphLayerLayout

/-! One executed graph vertex: generate addresses, sort its throughputs,
write all copy proportions, and advance the outer vertex counter. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.GraphLayers
open OAI.Optimization.LinearProgramming RAM RAM.Block

def step : Block := .seq headerBlock (.seq LayerSegment.block (.op (.incr 0 0)))
def stepBound (V h : ℕ) : ℕ := headerBound (V+h)+LayerSegment.instructionBound h+1

theorem Invariant.next {V h : ℕ} {z : Fin V → Fin h → ℚ} {B n : ℕ}
    {initial s : Memory ℚ} (encoding : Encoding z B initial)
    (inv : Invariant z B initial (n+1) s) :
    ∃ cost final, Eval (Bounded (9+12*B)) step s cost final ∧ cost ≤ stepBound V h ∧
      Invariant z B initial n final := by
  have less : V-(n+1) < V := by have := inv.remaining_le; omega
  have next_count : V-n = V-(n+1)+1 := by have := inv.remaining_le; omega
  let v : Fin V := ⟨V-(n+1),less⟩
  obtain ⟨headerCost, ready, headerRun, headerCount, data, size, source, flags,
    sorted, one, lowFrame, highFrame⟩ := header_correct s (9+12*B) V h v inv.safe
      inv.current inv.vertices inv.commodities (by exact v.isLt.le)
  have originals (i : Fin h) : ready.data (sourceBase h v+i.val) = z v i :=
    (congrFun data _).trans (inv.originals encoding v i)
  have zeroFlags (i : Fin h) : ready.index (flagBase h v+i.val) = 0 := by
    rw [highFrame _ (by dsimp [flagBase]; omega), inv.flag_frame _ (by dsimp [v]; omega)]
    exact encoding.flags v i
  have sentinel : ready.data (sortedBase V h v+h) = 0 := by
    rw [data, inv.data_frame _ (by dsimp [sortedBase]; omega) (Or.inr (by dsimp [v]; omega))]
    exact encoding.sentinels v
  have table : LayerSegment.Table (z v) B (sourceBase h v) (flagBase h v) (sortedBase V h v) ready :=
    ⟨⟨by dsimp [sourceBase]; omega, by dsimp [flagBase]; omega,
      source_end v, size, one, source, flags, sorted, originals, zeroFlags, headerRun.safe_end,
      by omega⟩, by dsimp [sourceBase]; omega, sentinel, encoding.value_bits v, encoding.zero_bits⟩
  obtain ⟨segmentCost, middle, segmentRun, segmentCount, proportions, endpoints,
    scalarFrame, segmentLow, segmentHigh⟩ := LayerSegment.block_correct table
  have advance := increment middle segmentRun.safe_end 0 0
  have current : middle.index 0 = V-(n+1) :=
    (segmentLow 0 (by decide)).trans ((lowFrame 0 (by decide)).trans inv.current)
  have nextBoundary : sortedBase V h (V-n) = sortedBase V h v+(h+1)^2 := by
    rw [next_count]
    exact sortedBase_succ V h v
  have nextFlag : flagBase h (V-n) = flagBase h v+h := by
    rw [next_count]
    exact flagBase_succ h v
  refine ⟨headerCost+(segmentCost+1), middle.putIndex 0 (middle.index 0+1),
    headerRun.seq (segmentRun.seq advance), by unfold stepBound; omega,
    advance.safe_end, by have := inv.remaining_le; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Memory.putIndex, Function.update_self, current, next_count]
  · change middle.index 1 = V
    exact (segmentLow 1 (by decide)).trans ((lowFrame 1 (by decide)).trans inv.vertices)
  · change middle.index 2 = h
    exact (segmentLow 2 (by decide)).trans ((lowFrame 2 (by decide)).trans inv.commodities)
  · intro j low outside
    change middle.data j = initial.data j
    have first := sortedBase_mono V h (show 0 ≤ v.val by omega)
    have grow := sortedBase_mono V h (show v.val ≤ V-n by dsimp [v]; omega)
    rw [scalarFrame j low (by rw [← nextBoundary]; omega), data]
    exact inv.data_frame j low (by change j < sortedBase V h 0 ∨ sortedBase V h v ≤ j; omega)
  · intro j after
    have high : 128 ≤ j := by
      have base : 128 ≤ flagBase h (V-n) := by unfold flagBase; omega
      exact base.trans after
    have ne : j ≠ 0 := by omega
    rw [show (middle.putIndex 0 (middle.index 0+1)).index j = middle.index j from
      Function.update_of_ne ne _ _]
    rw [segmentHigh j (by omega) (Or.inr (by rw [← nextFlag]; exact after)), highFrame j high]
    exact inv.flag_frame j (by change flagBase h v ≤ j; rw [nextFlag] at after; omega)
  · intro old within i j
    change middle.data (copyBase V h old+i.val*(h+1)+LayerArray.copyOffset j) = _
    by_cases same : old.val = v.val
    · have eq : old = v := Fin.ext same
      subst old
      exact proportions i j
    · have before : old.val < v.val := by dsimp [v] at *; omega
      have entry := (copy_entry_lt_next old.val i j).trans_le (sortedBase_mono V h before)
      rw [scalarFrame _ (by dsimp [copyBase, LayerSegment.proportionBase, sortedBase]; omega)
        (Or.inl entry), data]
      exact inv.proportions old before i j
  · intro old within k hk
    change middle.data (sortedBase V h old+k) = _
    by_cases same : old.val = v.val
    · have eq : old = v := Fin.ext same
      subst old
      exact endpoints k hk
    · have before : old.val < v.val := by dsimp [v] at *; omega
      have entry := (sorted_entry_lt_next V h old.val k hk).trans_le (sortedBase_mono V h before)
      rw [scalarFrame _ (by dsimp [sortedBase]; omega) (Or.inl entry), data]
      exact inv.endpoints old before k hk

end BuyAtBulkTight.Tariff.RationalMachine.GraphLayers

#print axioms BuyAtBulkTight.Tariff.RationalMachine.GraphLayers.Invariant.next
