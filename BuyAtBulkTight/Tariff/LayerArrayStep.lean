import BuyAtBulkTight.Tariff.LayerRowFinish

/-! Construct one complete row of the proportion matrix in the same memory:
dummy coordinate, ordinary coordinates, and both row-pointer updates. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.LayerArray
open OAI.Optimization.LinearProgramming RAM RAM.Block

def row : Block := .seq prepare (.seq LayerRow.loop finish)

theorem row_end_le (h done out : ℕ) (less : done < h) :
    out+done*(h+1)+1+h ≤ out+h*(h+1) := by
  have mult := Nat.mul_le_mul_right (h+1) less
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at mult
  omega

theorem Invariant.next {h : ℕ} {z : Fin h → ℚ} {B source sorted out n : ℕ}
    {initial s : Memory ℚ} (table : Table z B source sorted out initial)
    (inv : Invariant z B source sorted out initial (n+1) s) :
    ∃ cost final, Eval (Bounded (9+12*B)) row s cost final ∧ cost ≤ 18*h+14 ∧
      Invariant z B source sorted out initial n final := by
  have done_lt : h-(n+1) < h := by have := inv.remaining_le; omega
  have next_count : h-n = h-(n+1)+1 := by have := inv.remaining_le; omega
  let current : Fin h := ⟨h-(n+1), done_lt⟩
  obtain ⟨prepCost, prepCount, prepRun⟩ := prepare_correct s B inv.safe
  have rowTable := inv.rowTable table done_lt prepRun.safe_end
  obtain ⟨rowCost, middle, rowRun, rowCount, rowInv⟩ := LayerRow.loop_correct rowTable
  have finishRun := finish_correct middle (9+12*B) rowRun.safe_end
  have rowEnd : s.index 9+1+h ≤ out+h*(h+1) := by
    rw [inv.output_pointer]
    exact row_end_le h _ out done_lt
  have oldFrame (j : ℕ) (low : 6 ≤ j) (before : j < s.index 9) :
      middle.data j = s.data j := by
    rw [rowInv.data_frame j low (Or.inl (by omega))]
    exact prepared_frame s j low (by omega)
  have dummy : middle.data (s.index 9) = RationalCopies.proportion z current none := by
    rw [rowInv.data_frame _ (by rw [inv.output_pointer]; have := table.output_low; omega)
      (Or.inl (by omega))]
    exact prepared_dummy z current s (by
      rw [inv.source_pointer]
      exact (inv.original_read table current).trans (table.original current))
  have ordinary (j : Fin h) :
      middle.data (s.index 9+1+j.val) = RationalCopies.proportion z current (some j) := by
    have value := rowInv.output j.val (by simpa only [Nat.sub_zero] using j.isLt)
    simpa only [LayerRow.entry_fin, current] using value
  refine ⟨prepCost+(rowCost+2), finished middle,
    prepRun.seq (rowRun.seq finishRun), by omega,
    finishRun.safe_end, by have := inv.remaining_le; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finished_six, rowInv.source_pointer, next_count]
    omega
  · rw [finished_frame _ 9 (by decide) (by decide), rowInv.output_pointer,
      Nat.sub_zero, inv.output_pointer, next_count, Nat.add_mul, Nat.one_mul]
    omega
  · rw [finished_fifteen, rowInv.index_frame 15 (by decide),
      prepared_index_frame _ 15 (by decide), inv.counter, next_count]
  · exact (finished_frame middle 11 (by decide) (by decide)).trans
      ((rowInv.index_frame 11 (by decide)).trans
        ((prepared_index_frame s 11 (by decide)).trans inv.size))
  · exact (finished_frame middle 13 (by decide) (by decide)).trans
      ((rowInv.index_frame 13 (by decide)).trans
        ((prepared_index_frame s 13 (by decide)).trans inv.sorted_header))
  · intro j low
    exact (finished_frame middle j (by omega) (by omega)).trans
      ((rowInv.index_frame j (by omega)).trans
        ((prepared_index_frame s j (Or.inr (by omega))).trans (inv.index_frame j low)))
  · intro j low outside
    change middle.data j = initial.data j
    have dummy_ne : j ≠ s.index 9 := by
      rcases outside with before | after
      · rw [inv.output_pointer]; omega
      · omega
    have ordinary_out : j < s.index 9+1 ∨ s.index 9+1+h ≤ j := by
      rcases outside with before | after
      · left; rw [inv.output_pointer]; omega
      · right; omega
    exact (rowInv.data_frame j low ordinary_out).trans
      ((prepared_frame s j low dummy_ne).trans (inv.data_frame j low outside))
  · intro i within j
    change middle.data (out+i.val*(h+1)+copyOffset j) = _
    by_cases same : i.val = h-(n+1)
    · have equal : i = current := Fin.ext same
      subst i
      cases j with
      | none =>
          simpa only [copyOffset, Nat.add_zero, inv.output_pointer, current] using dummy
      | some j =>
          simpa only [copyOffset, inv.output_pointer, current, Nat.add_assoc, Nat.add_left_comm,
            Nat.add_comm] using ordinary j
    · have old : i.val < h-(n+1) := by omega
      have before : out+i.val*(h+1)+copyOffset j < s.index 9 := by
        rw [inv.output_pointer]
        simpa only [Nat.add_assoc] using Nat.add_lt_add_left (row_entry_lt_current old j) out
      exact (oldFrame _ (by have := table.output_low; omega) before).trans (inv.output i old j)

end BuyAtBulkTight.Tariff.RationalMachine.LayerArray

#print axioms BuyAtBulkTight.Tariff.RationalMachine.LayerArray.Invariant.next
