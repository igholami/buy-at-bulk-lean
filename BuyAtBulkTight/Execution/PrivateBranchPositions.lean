import BuyAtBulkTight.Execution.PrivateParentArrays
import BuyAtBulkTight.External.WordRAM.Std.Array

/-!
# Constant-time positions for shorter shared prefixes

The query reads the start word written for a maximal branch and adds the requested
prefix length. Its label theorem refers to the literal concatenated branch array.
Thus a shorter prefix has an actual physical endpoint in the existing chain,
without traversing or copying that prefix again.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open BuyAtBulkTight.Execution.CompactIntervals
open WordRAM WordRAM.Sep

def branchEndpoint (first : Nat) (ds : List Interval) (index amount : Nat) : Nat :=
  (branchStarts first ds).getD index 0 + amount - 1

theorem total_take_le (ds : List Interval) (i : Nat) : total (ds.take i) ≤ total ds := by
  have hh := congrArg List.length (expand_split [] ds i)
  simp only [expand_length, List.length_append] at hh
  omega

theorem branchEndpoint_sum_le (first : Nat) {ds : List Interval} {index amount : Nat}
    (hi : index < ds.length) (ha : amount ≤ ds[index].length) :
    (branchStarts first ds).getD index 0 + amount ≤ first + total ds := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), branchStarts_getElem first hi]
  have hs := total_take_step hi
  have ht := total_take_le ds (index + 1)
  omega

theorem branchEndpoint_bounds (first : Nat) {ds : List Interval} {index amount : Nat}
    (hi : index < ds.length) (hpos : 0 < amount) (ha : amount ≤ ds[index].length) :
    first ≤ branchEndpoint first ds index amount ∧ branchEndpoint first ds index amount < first + total ds := by
  have hh := branchEndpoint_sum_le first hi ha
  unfold branchEndpoint at *
  rw [List.getD_eq_getElem _ _ (by simpa using hi), branchStarts_getElem first hi] at *
  omega

theorem branchEndpoint_label (before source : List Nat) {ds : List Interval} {index amount : Nat}
    (hi : index < ds.length) (hpos : 0 < amount) (ha : amount ≤ ds[index].length) :
    (before ++ expand source ds).getD (branchEndpoint before.length ds index amount) 0 =
      (view source ds[index]).getD (amount - 1) 0 := by
  have hb := branchEndpoint_bounds before.length hi hpos ha
  rw [List.getD_append_right _ _ _ _ hb.1]
  have he : branchEndpoint before.length ds index amount - before.length =
      total (ds.take index) + amount - 1 := by
    unfold branchEndpoint
    rw [List.getD_eq_getElem _ _ (by simpa using hi), branchStarts_getElem _ hi]
    omega
  rw [he, read_interval hi (by omega) (by omega), view_getD (by omega)]
  congr 2
  omega

wram_def locatePrefix (starts, index, amount) {
  return mem[starts + index] + amount - 1
}

def prefixPositionSpec (w : Nat) : Spec (Nat × List Interval × Nat × Nat) where
  pre := fun (first, ds, index, amount) args => ⨆ starts : Nat,
    ⌜args = [starts, index, amount] ∧ index < ds.length ∧ 0 < amount ∧
      amount ≤ (ds.getD index default).length ∧ first + total ds < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list starts (branchStarts first ds)
  post := fun (first, ds, index, amount) args value => ⨆ starts : Nat,
    ⌜args = [starts, index, amount] ∧ value = branchEndpoint first ds index amount⌝ *
      Assn.list starts (branchStarts first ds)

theorem locatePrefix_meets {w : Nat} {program : Program} {proc : Nat}
    (hp : program.procs[proc]? = some locatePrefix) :
    Meets w program proc ((prefixPositionSpec w).withCost fun _ _ => 30) := by
  sep_enter ⟨first, ds, index, amount⟩ with hi hpos ha hroom hcap
  have hlen := branchStarts_length first ds
  have ha' : amount ≤ ds[index].length := by
    simpa only [List.getD_eq_getElem _ _ hi] using ha
  have hh := branchEndpoint_sum_le first hi ha'
  have hget : (branchStarts first ds).getD index 0 = (branchStarts first ds)[index] :=
    List.getD_eq_getElem _ _ (by omega)
  simp only [branchEndpoint, hget] at *
  sep_run
  rw [branchEndpoint, List.getD_eq_getElem (branchStarts first ds) 0 (by omega)]

def prefixPositionProgram : Program := ⟨[locatePrefix]⟩

theorem prefixPositionProgram_correct (w : Nat) :
    Meets w prefixPositionProgram 0 ((prefixPositionSpec w).withCost fun _ _ => 30) :=
  locatePrefix_meets (by simp [prefixPositionProgram])

end BuyAtBulkTight.Execution.PhysicalForest
