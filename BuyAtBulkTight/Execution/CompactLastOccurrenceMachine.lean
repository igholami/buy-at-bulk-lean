import BuyAtBulkTight.Execution.OrientedIntervalQueries

/-!
# Last occurrence in a compact sequence, without expanding it

A reverse scan of the descriptor arrays skips intervals containing no copy of the
requested label. The first positive interval reply determines the final occurrence in
the represented concatenation. Each interval uses the verified sparse binary search.
The procedure reads only the index and three descriptor arrays, and preserves all four.
-/

namespace BuyAtBulkTight.Execution.CompactIntervals

open WordRAM WordRAM.Sep
open BuyAtBulkTight.Execution.OccurrenceKeys
open BuyAtBulkTight.Execution.IntervalOccurrence

def lows (ds : List Interval) : List Nat := ds.map Interval.low
def highs (ds : List Interval) : List Nat := ds.map Interval.high
def directions (ds : List Interval) : List Nat := ds.map fun d => if d.backward then 1 else 0

def scanCost (base : List Nat) : Nat := 24 * Nat.clog 2 (base.length + 1) + 300

wram_def compactLast (query : Nat) (a, n, ls, hs, dirs, count, length, label) {
  finish := length
  i := count
  while i {
    i := i - 1
    low := mem[ls + i]
    high := mem[hs + i]
    direction := mem[dirs + i]
    finish := finish - (high - low)
    answer := query(a, n, label, low, high, direction)
    if answer { return finish + answer }
    low := 0
    high := 0
    direction := 0
    answer := 0
  }
  return 0
}

def compactLastSpec (w : Nat) : Spec (List Nat × List Interval × Nat) where
  pre := fun (base, ds, label) args => ⨆ (a : Nat) (ls : Nat) (hs : Nat) (dirs : Nat),
    ⌜args = [a, base.length, ls, hs, dirs, ds.length, total ds, label] ∧
      (∀ d ∈ ds, d.Valid base) ∧ (label + 1) * (base.length + 1) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list a (sorted base) * Assn.list ls (lows ds) *
      Assn.list hs (highs ds) * Assn.list dirs (directions ds)
  post := fun (base, ds, label) args value => ⨆ (a : Nat) (ls : Nat) (hs : Nat) (dirs : Nat),
    ⌜args = [a, base.length, ls, hs, dirs, ds.length, total ds, label] ∧
      LastLabel (expand base ds) label value⌝ *
      Assn.list a (sorted base) * Assn.list ls (lows ds) *
      Assn.list hs (highs ds) * Assn.list dirs (directions ds)

theorem compactLast_meets {w : Nat} {program : Program} {proc query : Nat}
    (hp : program.procs[proc]? = some (compactLast query))
    (hquery : Meets w program query ((localSpec w).withCost
      fun x _ => 24 * Nat.clog 2 (x.1.length + 1) + 190)) :
    Meets w program proc ((compactLastSpec w).withCost
      fun x _ => x.2.1.length * scanCost x.1 + 30) := by
  sep_enter ⟨base, ds, label⟩
  have hls : (lows ds).length = ds.length := by simp [lows]
  have hhs : (highs ds).length = ds.length := by simp [highs]
  have hdirs : (directions ds).length = ds.length := by simp [directions]
  sep_run
  sep_while (fun i : Nat => (⟨
      [a, base.length, ls, hs, dirs, ds.length, total ds, label,
        total (ds.take i), i, 0, 0, 0, 0],
      i ≤ ds.length ∧ label ∉ expand base (ds.drop i),
      (scanCost base : Int) * i + 5,
      [Assn.list a (sorted base), Assn.list ls (lows ds),
        Assn.list hs (highs ds), Assn.list dirs (directions ds)]⟩ : SInv))
    (fun i => i) from ds.length with i
  · have hi : i - 1 < ds.length := by omega
    have hd := h ds[i - 1] (List.getElem_mem hi)
    have hstep : total (ds.take i) = total (ds.take (i - 1)) + ds[i - 1].length := by
      simpa only [show i - 1 + 1 = i by omega] using total_take_step hi
    have hnone : label ∉ expand base (ds.drop ((i - 1) + 1)) := by
      simpa only [show i - 1 + 1 = i by omega] using hinv_1
    have hlo := hd.1
    have hhi := hd.2
    have hreadlow : (lows ds)[i - 1] = ds[i - 1].low := by simp [lows]
    have hreadhigh : (highs ds)[i - 1] = ds[i - 1].high := by simp [highs]
    have hreaddir : (directions ds)[i - 1] = if ds[i - 1].backward then 1 else 0 := by
      simp [directions]
    have hpref : total (ds.take i) ≤ total ds := by
      have hh := congrArg List.length (expand_split [] ds i)
      simp only [List.length_append, expand_length] at hh
      omega
    unfold Interval.length at hstep
    sep_run
    · have hab := h_3.bound
      simp only [view_length, Interval.length] at hab
      omega
    · have hm' := mul_le_mul_of_nonneg_left (show (1 : Int) ≤ i by omega)
        (Int.natCast_nonneg (scanCost base))
      simp only [mul_one] at hm'
      simp only [scanCost, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hm' ⊢
      omega
    · have he : finish = total (ds.take (i - 1)) := by omega
      rw [he]
      exact last_of_interval hi h_3 (by omega) hnone
    · rw [Nat.cast_sub (show 1 ≤ i by omega)]
      simp only [scanCost, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring_nf
      omega
    · rw [expand_drop_step base hi]
      have hc := lastLabel_zero_iff.mp (hcond_1 ▸ h_3)
      simpa only [List.mem_append, not_or] using And.intro hc hnone
  · sep_run
    apply lastLabel_zero_iff.mpr
    simpa using hinv_1
  · simp

/-- Fixed placements close every call through local orientation, decoding, and binary search. -/
def compactQueryProgram : Program :=
  ⟨[compactLast 1, localLast 2 3, queryInterval 4, queryInterval 5,
    lastInInterval 6, firstInInterval 6, WordRAM.Std.lowerBound]⟩

theorem compactQueryProgram_correct (w : Nat) :
    Meets w compactQueryProgram 0 ((compactLastSpec w).withCost
      fun x _ => x.2.1.length * scanCost x.1 + 30) := by
  apply compactLast_meets (query := 1) (by simp [compactQueryProgram])
  exact localLast_meets (lastProc := 2) (firstProc := 3) (by simp [compactQueryProgram])
    (lastQuery_meets (intervalProc := 4) (search := 6)
      (by simp [compactQueryProgram]) (by simp [compactQueryProgram]) (by simp [compactQueryProgram]))
    (firstQuery_meets (intervalProc := 5) (search := 6)
      (by simp [compactQueryProgram]) (by simp [compactQueryProgram]) (by simp [compactQueryProgram]))

theorem compactQueryProgram_deterministic : compactQueryProgram.IsDeterministic := by
  simp [compactQueryProgram, Program.IsDeterministic, compactLast, localLast, queryInterval,
    lastInInterval, firstInInterval, WordRAM.Std.lowerBound, Stmt.NoRand]

theorem compactQueryProgram_meetsO (w : Nat) :
    MeetsO w compactQueryProgram 0 (compactLastSpec w)
      (fun x _ => x.2.1.length * (Nat.log 2 x.1.length + 1) + 1) := by
  refine MeetsO.of_meets (compactQueryProgram_correct w) ⟨324, fun xa => ?_⟩
  have hh := WordRAM.Std.clog_succ_le_log_add_one xa.1.1.length
  have hm := Nat.mul_le_mul_left xa.1.2.1.length hh
  dsimp only
  unfold scanCost
  nlinarith

end BuyAtBulkTight.Execution.CompactIntervals
