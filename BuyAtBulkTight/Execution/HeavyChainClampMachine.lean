import BuyAtBulkTight.Execution.HeavyChainClampedDescriptors
import BuyAtBulkTight.Execution.HeavyChainIntersectionMachine
import BuyAtBulkTight.Execution.CompactLastOccurrenceMachine
import BuyAtBulkTight.External.WordRAM.Std.ListFacts

/-!
# Executed clamping and orientation of descriptor arrays

This pass reads the interleaved chain-query output and writes the three parallel arrays
consumed by the compact reporter. It computes their total represented length as part of
the same execution. Empty clipped intervals are retained, so exactly `m` slots are
written and the program uses one bounded loop rather than expanding any path.
-/

namespace BuyAtBulkTight.Execution.HeavyTree.Chain

open BuyAtBulkTight.Execution.CompactIntervals
open WordRAM WordRAM.Sep

def directionWord (backward : Bool) : Nat := if backward then 1 else 0

def inputIndex (backward : Bool) (n i : Nat) : Nat := if backward then n - 1 - i else i

theorem inputIndex_lt (backward : Bool) {n i : Nat} (hi : i < n) :
    inputIndex backward n i < n := by
  cases backward <;> simp only [inputIndex, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem index_formula (backward : Bool) (n i : Nat) :
    (1 - directionWord backward) * i + directionWord backward * (n - 1 - i) =
      inputIndex backward n i := by
  cases backward <;> simp [directionWord, inputIndex]

theorem ordered_getElem {ds : List Interval} (backward : Bool) {i : Nat} (hi : i < ds.length) :
    (ordered backward ds)[i]'(by cases backward <;> simpa [ordered] using hi) =
      ds[inputIndex backward ds.length i]'(inputIndex_lt backward hi) := by
  cases backward with
  | false => rfl
  | true =>
    simp only [ordered, ite_true, inputIndex, List.getElem_reverse]

theorem preparedDescriptors_getElem {ds : List Interval} (backward : Bool) (cut : Nat)
    {i : Nat} (hi : i < ds.length) :
    (preparedDescriptors backward cut ds)[i]'(by simpa using hi) =
      ⟨min (ds[inputIndex backward ds.length i]'(inputIndex_lt backward hi)).high
          (max cut (ds[inputIndex backward ds.length i]'(inputIndex_lt backward hi)).low),
        (ds[inputIndex backward ds.length i]'(inputIndex_lt backward hi)).high, backward⟩ := by
  simp only [preparedDescriptors, List.getElem_map, ordered_getElem backward hi, clamp]

wram_def writeClamped (source, n, cut, direction, lowOut, highOut, directionOut) {
  totalLength := 0
  for i in 0 .. n {
    index := (1 - direction) * i + direction * (n - 1 - i)
    low := mem[source + 3 * index]
    high := mem[source + 3 * index + 1]
    top := cut + (low - cut)
    clipped := high - (high - top)
    mem[lowOut + i] := clipped
    mem[highOut + i] := high
    mem[directionOut + i] := direction
    totalLength := totalLength + (high - clipped)
    index := 0
    low := 0
    high := 0
    top := 0
    clipped := 0
  }
  return totalLength
}

def clampSpec (w : Nat) : Spec (List Interval × Bool × Nat × List Nat × List Nat × List Nat) where
  pre := fun (ds, backward, cut, oldLow, oldHigh, oldDirection) args =>
    ⨆ (source : Nat) (lowOut : Nat) (highOut : Nat) (directionOut : Nat),
    ⌜args = [source, ds.length, cut, directionWord backward, lowOut, highOut, directionOut] ∧
      oldLow.length = ds.length ∧ oldHigh.length = ds.length ∧ oldDirection.length = ds.length ∧
      source + 3 * ds.length < 2 ^ w ∧ cut < 2 ^ w ∧
      (∀ d ∈ ds, d.low ≤ d.high ∧ d.high < 2 ^ w) ∧ total ds < 2 ^ w ∧ 3 < 2 ^ w⌝ *
      Assn.list source (encode ds) * Assn.list lowOut oldLow *
      Assn.list highOut oldHigh * Assn.list directionOut oldDirection
  post := fun (ds, backward, cut, _, _, _) args value =>
    ⨆ (source : Nat) (lowOut : Nat) (highOut : Nat) (directionOut : Nat),
    ⌜args = [source, ds.length, cut, directionWord backward, lowOut, highOut, directionOut] ∧
      value = total (preparedDescriptors backward cut ds)⌝ *
      Assn.list source (encode ds) * Assn.list lowOut (lows (preparedDescriptors backward cut ds)) *
      Assn.list highOut (highs (preparedDescriptors backward cut ds)) *
      Assn.list directionOut (directions (preparedDescriptors backward cut ds))

set_option maxHeartbeats 1000000 in
theorem writeClamped_meets {w : Nat} {program : Program} {proc : Nat}
    (hp : program.procs[proc]? = some writeClamped) :
    Meets w program proc ((clampSpec w).withCost fun x _ => 180 * x.1.length + 30) := by
  sep_enter ⟨ds, backward, cut, oldLow, oldHigh, oldDirection⟩ with
    hlenLow hlenHigh hlenDirection hroom hcut hvalues htotal hcap
  let result := preparedDescriptors backward cut ds
  have hlen : result.length = ds.length := preparedDescriptors_length _ _ _
  have hlenL : (lows result).length = ds.length := by simp [lows, hlen]
  have hlenH : (highs result).length = ds.length := by simp [highs, hlen]
  have hlenD : (directions result).length = ds.length := by simp [directions, hlen]
  have htotalResult : total result < 2 ^ w :=
    (total_preparedDescriptors_le (fun d hd => (hvalues d hd).1) backward cut).trans_lt htotal
  have hbit : directionWord backward ≤ 1 := by cases backward <;> simp [directionWord]
  sep_step
  sep_for fun i => ⟨[source, ds.length, cut, directionWord backward, lowOut, highOut,
      directionOut, total (result.take i), i, 0, 0, 0, 0, 0],
    i ≤ ds.length, 160 * (ds.length - i) + 2,
    [Assn.list source (encode ds),
      Assn.list lowOut ((lows result).take i ++ oldLow.drop i),
      Assn.list highOut ((highs result).take i ++ oldHigh.drop i),
      Assn.list directionOut ((directions result).take i ++ oldDirection.drop i)]⟩
  · let j := inputIndex backward ds.length i
    have hj : j < ds.length := inputIndex_lt backward hhi
    have hi0 : 3 * j < (encode ds).length := by rw [encode_length]; omega
    have hi1 : 3 * j + 1 < (encode ds).length := by rw [encode_length]; omega
    have hv := hvalues ds[j] (List.getElem_mem hj)
    have hformula : (1 - directionWord backward) * i +
        directionWord backward * (ds.length - 1 - i) = j := index_formula backward _ _
    have hindex : (1 - directionWord backward) * i +
        directionWord backward * (ds.length - 1 - i) < 2 ^ w := by omega
    have hproductLeft : (1 - directionWord backward) * i < 2 ^ w := by omega
    have hproductRight : directionWord backward * (ds.length - 1 - i) < 2 ^ w := by omega
    have hreadLow := encode_getElem_low hj
    have hreadHigh := encode_getElem_high hj
    have htop : cut + (ds[j].low - cut) < 2 ^ w := by rw [max_sub_formula]; omega
    have hclipped : ds[j].high - (ds[j].high - (cut + (ds[j].low - cut))) =
        min ds[j].high (max cut ds[j].low) := by rw [min_sub_formula, max_sub_formula]
    have hclipBound : ds[j].high - (ds[j].high - (cut + (ds[j].low - cut))) < 2 ^ w := by omega
    have hget : result[i]'(by omega) =
        ⟨min ds[j].high (max cut ds[j].low), ds[j].high, backward⟩ :=
      preparedDescriptors_getElem backward cut hhi
    have houtLow : (lows result)[i]'(by omega) = min ds[j].high (max cut ds[j].low) := by
      simp only [lows, List.getElem_map, hget]
    have houtHigh : (highs result)[i]'(by omega) = ds[j].high := by
      simp only [highs, List.getElem_map, hget]
    have houtDirection : (directions result)[i]'(by omega) = directionWord backward := by
      simp only [directions, List.getElem_map, hget, directionWord]
    have hsum : total (result.take i) +
        (ds[j].high - min ds[j].high (max cut ds[j].low)) = total (result.take (i + 1)) := by
      rw [total_take_step (show i < result.length by omega), hget]
      rfl
    have hsumBound : total (result.take i) +
        (ds[j].high - min ds[j].high (max cut ds[j].low)) < 2 ^ w := by
      rw [hsum]
      exact (total_take_le result _).trans_lt htotalResult
    have harrayLow : ((lows result).take i ++ oldLow.drop i).length = ds.length := by
      simp only [List.length_append, List.length_take, List.length_drop, hlenL, hlenLow]; omega
    have harrayHigh : ((highs result).take i ++ oldHigh.drop i).length = ds.length := by
      simp only [List.length_append, List.length_take, List.length_drop, hlenH, hlenHigh]; omega
    have harrayDirection : ((directions result).take i ++ oldDirection.drop i).length = ds.length := by
      simp only [List.length_append, List.length_take, List.length_drop, hlenD, hlenDirection]; omega
    have hsetLow := WordRAM.Std.set_take_append_drop (Y := oldLow)
      (show i < (lows result).length by omega) (by omega) houtLow
    have hsetHigh := WordRAM.Std.set_take_append_drop (Y := oldHigh)
      (show i < (highs result).length by omega) (by omega) houtHigh
    have hsetDirection := WordRAM.Std.set_take_append_drop (Y := oldDirection)
      (show i < (directions result).length by omega) (by omega) houtDirection
    sep_run
    all_goals simp_all only [hclipped, hsum, hsetLow, hsetHigh, hsetDirection]
  · sep_run
    all_goals first
      | exact WordRAM.Std.take_append_drop_eq (by omega) (by omega)
      | (rw [List.take_of_length_le (by omega)])

def clampProgram : Program := ⟨[writeClamped]⟩

theorem clampProgram_correct (w : Nat) :
    Meets w clampProgram 0 ((clampSpec w).withCost fun x _ => 180 * x.1.length + 30) :=
  writeClamped_meets (by simp [clampProgram])

theorem clampProgram_deterministic : clampProgram.IsDeterministic := by
  simp [clampProgram, Program.IsDeterministic, writeClamped, forRange, forUp, Stmt.NoRand]

end BuyAtBulkTight.Execution.HeavyTree.Chain
