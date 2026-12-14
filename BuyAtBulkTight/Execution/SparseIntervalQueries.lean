import BuyAtBulkTight.Execution.OccurrenceKeys

/-!
# Actual interval queries in the sparse global index

The query computes the two encoded endpoints, calls the appropriate verified interval
search, and decodes its one-based answer by a remainder operation. The result is a
position in the original concatenated base array. This connects the executable queries
to original labels and positions, rather than leaving the key encoding as an assumption.
-/

namespace BuyAtBulkTight.Execution.OccurrenceKeys

open WordRAM WordRAM.Sep
open BuyAtBulkTight.Execution.IntervalOccurrence

wram_def queryInterval (intervalProc : Nat) (a, n, label, low, high) {
  stride := n + 1
  keyBase := label * stride
  lower := keyBase + low
  upper := keyBase + high
  answer := intervalProc(a, n, lower, upper)
  if answer == 0 { return 0 }
  return (answer - 1) % stride + 1
}

def positionSpec (w : Nat) (result : List Nat → Nat → Nat → Nat → Nat → Prop) :
    Spec (List Nat × Nat × Nat × Nat) where
  pre := fun (xs, label, low, high) args => ⨆ a : Nat,
    ⌜args = [a, xs.length, label, low, high] ∧ low ≤ high ∧ high ≤ xs.length ∧
      (label + 1) * (xs.length + 1) < 2 ^ w ∧ 2 < 2 ^ w⌝ * Assn.list a (sorted xs)
  post := fun (xs, label, low, high) args value => ⨆ a : Nat,
    ⌜args = [a, xs.length, label, low, high] ∧ result xs label low high value⌝ *
      Assn.list a (sorted xs)

theorem lastQuery_meets {w : Nat} {program : Program} {proc intervalProc search : Nat}
    (hp : program.procs[proc]? = some (queryInterval intervalProc))
    (hinterval : program.procs[intervalProc]? = some (lastInInterval search))
    (hsearch : program.procs[search]? = some WordRAM.Std.lowerBound) :
    Meets w program proc ((positionSpec w LastPosition).withCost
      fun x _ => 24 * Nat.clog 2 (x.1.length + 1) + 130) := by
  have hquery := lastInInterval_meets (w := w) hinterval hsearch
  sep_enter ⟨xs, label, low, high⟩
  have hs := sorted_pairwise xs
  have hstride : xs.length + 1 < 2 ^ w := by nlinarith
  have hlower := (key_lt_bound (size := xs.length) (label := label) (maximum := label)
    (position := low) le_rfl (by omega)).trans h_2
  have hupper := (key_lt_bound (size := xs.length) (label := label) (maximum := label)
    (position := high) le_rfl h_1).trans h_2
  unfold key at hlower hupper
  have hprefix : label * (xs.length + 1) < 2 ^ w := by omega
  sep_run
  · simp only [sorted_length]
    omega
  · have hr := decode_last (label := label) (low := low) (high := high) h_1
      (by simpa only [key, hlower_1, hupper_1, hstride_1] using h_4)
    simpa only [decode, hcond, ite_true] using hr
  · have hm := Nat.mod_lt (answer - 1) (by omega : 0 < stride)
    omega
  · simp only [sorted_length]
    omega
  · have hr := decode_last (label := label) (low := low) (high := high) h_1
      (by simpa only [key, hlower_1, hupper_1, hstride_1] using h_4)
    simpa only [decode, hcond, ite_false, hstride_1] using hr

theorem firstQuery_meets {w : Nat} {program : Program} {proc intervalProc search : Nat}
    (hp : program.procs[proc]? = some (queryInterval intervalProc))
    (hinterval : program.procs[intervalProc]? = some (firstInInterval search))
    (hsearch : program.procs[search]? = some WordRAM.Std.lowerBound) :
    Meets w program proc ((positionSpec w FirstPosition).withCost
      fun x _ => 24 * Nat.clog 2 (x.1.length + 1) + 130) := by
  have hquery := firstInInterval_meets (w := w) hinterval hsearch
  sep_enter ⟨xs, label, low, high⟩
  have hs := sorted_pairwise xs
  have hstride : xs.length + 1 < 2 ^ w := by nlinarith
  have hlower := (key_lt_bound (size := xs.length) (label := label) (maximum := label)
    (position := low) le_rfl (by omega)).trans h_2
  have hupper := (key_lt_bound (size := xs.length) (label := label) (maximum := label)
    (position := high) le_rfl h_1).trans h_2
  unfold key at hlower hupper
  have hprefix : label * (xs.length + 1) < 2 ^ w := by omega
  sep_run
  · simp only [sorted_length]
    omega
  · have hr := decode_first (label := label) (low := low) (high := high) h_1
      (by simpa only [key, hlower_1, hupper_1, hstride_1] using h_4)
    simpa only [decode, hcond, ite_true] using hr
  · have hm := Nat.mod_lt (answer - 1) (by omega : 0 < stride)
    omega
  · simp only [sorted_length]
    omega
  · have hr := decode_first (label := label) (low := low) (high := high) h_1
      (by simpa only [key, hlower_1, hupper_1, hstride_1] using h_4)
    simpa only [decode, hcond, ite_false, hstride_1] using hr

def queryProgram : Program :=
  ⟨[queryInterval 2, queryInterval 3, lastInInterval 4, firstInInterval 4, WordRAM.Std.lowerBound]⟩

theorem queryProgram_deterministic : queryProgram.IsDeterministic := by
  simp [queryProgram, Program.IsDeterministic, queryInterval, lastInInterval, firstInInterval,
    WordRAM.Std.lowerBound, Stmt.NoRand]

theorem queryProgram_correct (w : Nat) :
    Meets w queryProgram 0 ((positionSpec w LastPosition).withCost
      fun x _ => 24 * Nat.clog 2 (x.1.length + 1) + 130) ∧
    Meets w queryProgram 1 ((positionSpec w FirstPosition).withCost
      fun x _ => 24 * Nat.clog 2 (x.1.length + 1) + 130) := by
  exact ⟨lastQuery_meets (intervalProc := 2) (search := 4)
    (by simp [queryProgram]) (by simp [queryProgram]) (by simp [queryProgram]),
    firstQuery_meets (intervalProc := 3) (search := 4)
    (by simp [queryProgram]) (by simp [queryProgram]) (by simp [queryProgram])⟩

theorem queryProgram_meetsO (w : Nat) :
    MeetsO w queryProgram 0 (positionSpec w LastPosition)
      (fun x _ => Nat.log 2 x.1.length + 1) ∧
    MeetsO w queryProgram 1 (positionSpec w FirstPosition)
      (fun x _ => Nat.log 2 x.1.length + 1) := by
  have hbound : Dominated
      (fun xa : (List Nat × Nat × Nat × Nat) × List Nat =>
        24 * Nat.clog 2 (xa.1.1.length + 1) + 130)
      (fun xa => Nat.log 2 xa.1.1.length + 1) := by
    refine ⟨154, fun xa => ?_⟩
    have hh := WordRAM.Std.clog_succ_le_log_add_one xa.1.1.length
    dsimp only
    omega
  exact ⟨MeetsO.of_meets (queryProgram_correct w).1 hbound,
    MeetsO.of_meets (queryProgram_correct w).2 hbound⟩

end BuyAtBulkTight.Execution.OccurrenceKeys
