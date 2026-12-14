import BuyAtBulkTight.Tariff.RationalSortMemory
import BuyAtBulkTight.Tariff.RationalSortOutput

/-! One real iteration of the sorting program: scan the actual remaining
entries, mark the returned index, write its value, and advance the output.
All three pieces execute in the same memory. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.MaxScan
open OAI.Optimization.LinearProgramming RAM RAM.Block

def sortStep : Block := .seq body (.seq markBest appendOutputBlock)

theorem sortStep_correct {h : ℕ} {z : Fin h → ℚ} {B source flags out : ℕ}
    {initial s : Memory ℚ} {state : SortState z}
    (table : SortTable z B source flags out initial)
    (inv : SortMemoryInvariant B flags out initial state s)
    (positive : 0 < (available state.used h).length) :
    ∃ best, ∃ chosen : best ∈ selected z state.used h, ∃ cost final,
      Eval (Bounded B) sortStep s cost final ∧ cost ≤ 20*h+15 ∧
      SortMemoryInvariant B flags out initial (state.advance best chosen) final := by
  obtain ⟨best, choice⟩ := state.choose_exists positive
  have chosen : best ∈ selected z state.used h := by rw [choice]; rfl
  obtain ⟨scanCost, scanned, scanRun, scanCount, scan⟩ := body_correct (inv.scanTable table)
  have middle := inv.after_scan table scan
  have size : scanned.index 10 = h := (middle.parameters 10 (by decide) (by decide)).trans table.size
  have one : scanned.index 14 = 1 := (middle.parameters 14 (by decide) (by decide)).trans table.one
  have code : scanned.index 6 = best.val := by
    simpa only [Nat.sub_zero, choice, bestCode, Option.map_some, Option.getD_some] using scan.code
  have scalar : scanned.data 0 = z best := by
    simpa only [Nat.sub_zero, choice, bestValue, Option.map_some, Option.getD_some] using scan.value
  have endPointer : scanned.index 5 = flags+h := by simpa only [Nat.sub_zero] using scan.flag_pointer
  obtain ⟨markCost, marked, markRun, markCount, markData, markValue, markFrame⟩ :=
    markBest_correct scanned B h flags best.val middle.safe size code best.isLt.le endPointer one
  have stored := appendOutput_correct marked B markRun.safe_end
  have pointer : marked.index 8 = out+state.output.length := by
    rw [markFrame 8 (by decide) (by decide) (by decide) (by decide) (by
      have low := table.flags_low; omega)]
    exact middle.pointer
  have counter : marked.index 9 = state.output.length := by
    rw [markFrame 9 (by decide) (by decide) (by decide) (by decide) (by
      have low := table.flags_low; omega)]
    exact middle.counter
  have countLess : state.output.length < h := by
    have length := state.length
    omega
  refine ⟨best, chosen, scanCost+(markCost+3), appended marked,
    scanRun.seq (markRun.seq stored), by omega, stored.safe_end,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j low high
    rw [appended_index_frame marked j (by omega) (by omega),
      markFrame j (by omega) (by omega) (by omega) (by omega) (by
        have flagsLow := table.flags_low; omega)]
    exact middle.parameters j low high
  · rw [(appended_pointers marked).2, counter]
    simp only [SortState.advance, List.length_append, List.length_singleton]
  · rw [(appended_pointers marked).1, pointer]
    simp only [SortState.advance, List.length_append, List.length_singleton, Nat.add_assoc]
  · intro i
    have eight : flags+i.val ≠ 8 := by have low := table.flags_low; omega
    have nine : flags+i.val ≠ 9 := by have low := table.flags_low; omega
    rw [appended_index_frame marked _ eight nine]
    by_cases same : i = best
    · subst i
      simpa only [SortState.advance, Function.update_self, ↓reduceIte] using markValue
    · have different : flags+i.val ≠ flags+best.val := by
        intro equal
        exact same (Fin.ext (Nat.add_left_cancel equal))
      rw [markFrame _ (by have low := table.flags_low; omega)
        (by have low := table.flags_low; omega) (by have low := table.flags_low; omega)
        (by have low := table.flags_low; omega) different]
      simpa only [SortState.advance, Function.update_of_ne same] using middle.flags i
  · intro j low outside
    have different : j ≠ marked.index 8 := by rw [pointer]; omega
    rw [appended_data_frame marked j different]
    exact (congrFun markData j).trans (middle.data_frame j low outside)
  · intro j within
    have bound : j < state.output.length+1 := by
      simpa only [SortState.advance, List.length_append, List.length_singleton] using within
    change (appended marked).data (out+j) = (state.output ++ [z best])[j]
    by_cases old : j < state.output.length
    · rw [List.getElem_append_left old]
      have different : out+j ≠ marked.index 8 := by rw [pointer]; omega
      rw [appended_data_frame marked _ different]
      exact (congrFun markData _).trans (middle.output j old)
    · have last : j = state.output.length := by omega
      subst j
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      rw [← pointer, appended_output]
      exact (congrFun markData 0).trans scalar

  · intro j low
    rw [appended_index_frame marked j (by omega) (by omega),
      markFrame j (by omega) (by omega) (by omega) (by omega) (by
        have flagsLow := table.flags_low; omega)]
    exact middle.low_indices j low

  · intro j high outside
    rw [appended_index_frame marked j (by omega) (by omega),
      markFrame j (by omega) (by omega) (by omega) (by omega) (by
        have := best.isLt; omega)]
    exact middle.high_indices j high outside

end BuyAtBulkTight.Tariff.RationalMachine.MaxScan

#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.sortStep_correct
