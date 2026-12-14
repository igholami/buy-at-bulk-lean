import BuyAtBulkTight.Execution.CompactReadMachine
import BuyAtBulkTight.Execution.CompactReportingInvariant
import BuyAtBulkTight.Execution.StandalonePathReporter
import BuyAtBulkTight.External.WordRAM.Std.ListFacts

/-!
# Executed output-sensitive reporting from compact interval descriptors

The loop reads one label, emits it, and advances to one past its true last occurrence.
Both calls operate on the base array and descriptor arrays. The expanded sequence occurs
only in the specification and the proof of graph-path correctness.
-/

namespace BuyAtBulkTight.Execution.CompactIntervals

open WordRAM WordRAM.Sep
open BuyAtBulkTight.Execution.OccurrenceKeys
open BuyAtBulkTight.Execution.LastOccurrence
open BuyAtBulkTight.Execution.IntervalOccurrence

def reportStepCost (base : List Nat) (ds : List Interval) : Nat :=
  ds.length * (24 * Nat.clog 2 (base.length + 1) + 380) + 120

wram_def compactReport (reader finder : Nat) (a, n, ls, hs, dirs, count, length, index, out) {
  cursor := 0
  written := 0
  while cursor < length {
    label := reader(a, n, ls, hs, dirs, count, cursor)
    mem[out + written] := label
    cursor := finder(index, n, ls, hs, dirs, count, length, label)
    written := written + 1
    label := 0
  }
  return written
}

def compactReportSpec (w : Nat) : Spec (List Nat × List Interval × List Nat × Nat) where
  pre := fun (base, ds, old, maximum) args =>
    ⨆ (a : Nat) (ls : Nat) (hs : Nat) (dirs : Nat) (index : Nat) (out : Nat),
    ⌜args = [a, base.length, ls, hs, dirs, ds.length, total ds, index, out] ∧
      old.length = (indexedErase (expand base ds)).length ∧
      (∀ d ∈ ds, d.Valid base) ∧ (∀ v ∈ base, v ≤ maximum) ∧
      (maximum + 1) * (base.length + 1) < 2 ^ w ∧ 2 < 2 ^ w ∧
      out + old.length < 2 ^ w⌝ *
      Assn.list a base * Assn.list ls (lows ds) * Assn.list hs (highs ds) *
      Assn.list dirs (directions ds) * Assn.list index (sorted base) * Assn.list out old
  post := fun (base, ds, _, _) args value =>
    ⨆ (a : Nat) (ls : Nat) (hs : Nat) (dirs : Nat) (index : Nat) (out : Nat),
    ⌜args = [a, base.length, ls, hs, dirs, ds.length, total ds, index, out] ∧
      value = (indexedErase (expand base ds)).length⌝ *
      Assn.list a base * Assn.list ls (lows ds) * Assn.list hs (highs ds) *
      Assn.list dirs (directions ds) * Assn.list index (sorted base) *
      Assn.list out (indexedErase (expand base ds))

theorem compactReport_meets {w : Nat} {program : Program} {proc reader finder : Nat}
    (hp : program.procs[proc]? = some (compactReport reader finder))
    (hreader : program.procs[reader]? = some compactRead)
    (hfinder : Meets w program finder ((compactLastSpec w).withCost
      fun x _ => x.2.1.length * scanCost x.1 + 30)) :
    Meets w program proc ((compactReportSpec w).withCost
      fun x _ => (indexedErase (expand x.1 x.2.1)).length * reportStepCost x.1 x.2.1 + 30) := by
  have hread := compactRead_meets (w := w) hreader
  sep_enter ⟨base, ds, old, maximum⟩
  have hinitial := prefix_initial (expand base ds)
  sep_run
  sep_while (fun q : Nat × Nat => (⟨
      [a, base.length, ls, hs, dirs, ds.length, total ds, index, out, q.1, q.2, 0],
      q.1 ≤ total ds ∧ PrefixValid (expand base ds) q.1 q.2,
      (reportStepCost base ds : Int) * (remaining (expand base ds) q.1).length + 10,
      [Assn.list a base, Assn.list ls (lows ds), Assn.list hs (highs ds),
        Assn.list dirs (directions ds), Assn.list index (sorted base),
        Assn.list out ((indexedErase (expand base ds)).take q.2 ++ old.drop q.2)]⟩ : SInv))
    (fun q => (remaining (expand base ds) q.1).length) from (0, 0) with ⟨i, k⟩
  · have hi : i < (expand base ds).length := by simpa using hcond
    obtain ⟨hk, hvalue, hprefix⟩ := prefix_step hinv_1 hi
    have hnext := next_spec (expand base ds) i hi
    have hremaining := remaining_step hi
    have hlabel : (expand base ds).getD i 0 ≤ maximum := by
      rw [List.getD_eq_getElem _ _ hi]
      exact expand_labels_bound h_1 h_2 _ (List.getElem_mem hi)
    have hqueryWord := (Nat.mul_le_mul_right (base.length + 1) (Nat.succ_le_succ hlabel)).trans_lt h_3
    have hlength : ((indexedErase (expand base ds)).take k ++ old.drop k).length = old.length := by
      simp only [List.length_append, List.length_take, List.length_drop, h]
      omega
    sep_run
    all_goals
      have hcursor : cursor = next (expand base ds) i := by
        simpa only [next, hlabel_1] using h_6.eq_index
    · exact WordRAM.Std.set_take_append_drop hk h.ge (hvalue.trans hlabel_1.symm)
    · rw [hcursor, hremaining, List.length_cons]
      simp only [reportStepCost, scanCost, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring_nf <;> omega
    · rw [hcursor]
      simpa using hnext.2.1
    · rw [hcursor]
      exact hprefix
    · rw [hcursor, hremaining, List.length_cons]
      omega
  · have hdone := prefix_done hinv_1 (by simpa using hcond)
    have hempty := remaining_done (by simpa using hcond : (expand base ds).length ≤ i)
    have hbuffer : (indexedErase (expand base ds)).take k ++ old.drop k =
        indexedErase (expand base ds) := by
      rw [hdone, List.take_length, List.drop_of_length_le (by omega), List.append_nil]
    sep_run
  · simp only [remaining_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring_nf <;> omega

end BuyAtBulkTight.Execution.CompactIntervals
