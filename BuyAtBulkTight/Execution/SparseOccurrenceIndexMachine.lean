import BuyAtBulkTight.Execution.OccurrenceKeys
import BuyAtBulkTight.External.WordRAM.Std.Sort

/-!
# Executed construction of the sparse global occurrence index

The encoder makes one indexed pass over the base array. It then calls the verified
merge-sort implementation on the actual `A` keys, using an `A`-word buffer. The closed
program contains its encoder, merge, copy, and recursive sort procedures; no sorting
oracle or dense per-label table is supplied by its specification.
-/

namespace BuyAtBulkTight.Execution.OccurrenceKeys

open WordRAM WordRAM.Sep

wram_def encodeKeys (a, n, destination) {
  stride := n + 1
  for i in 0 .. n {
    mem[destination + i] := mem[a + i] * stride + i
  }
  return 0
}

def encodeSpec (w : Nat) : Spec (List Nat × List Nat × Nat) where
  pre := fun (xs, old, maximum) args => ⨆ (a : Nat) (destination : Nat),
    ⌜args = [a, xs.length, destination] ∧ old.length = xs.length ∧
      (∀ v ∈ xs, v ≤ maximum) ∧ (maximum + 1) * (xs.length + 1) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
        Assn.list a xs * Assn.list destination old
  post := fun (xs, _, _) args value => ⨆ (a : Nat) (destination : Nat),
    ⌜args = [a, xs.length, destination] ∧ value = 0⌝ *
      Assn.list a xs * Assn.list destination (raw xs)

theorem encodeKeys_meets {w : Nat} {program : Program} {proc : Nat}
    (hp : program.procs[proc]? = some encodeKeys) :
    Meets w program proc ((encodeSpec w).withCost fun x _ => 30 * x.1.length + 30) := by
  sep_enter ⟨xs, old, maximum⟩
  have hstride : xs.length + 1 < 2 ^ w := by nlinarith
  sep_step
  sep_for fun i => ⟨[a, xs.length, destination, xs.length + 1, i], i ≤ xs.length,
    12 * (xs.length - i) + 2,
    [Assn.list a xs, Assn.list destination ((raw xs).take i ++ old.drop i)]⟩
  · have hlabel := h_1 xs[i] (List.getElem_mem hhi)
    have hkey : xs[i] * (xs.length + 1) + i < 2 ^ w := by
      exact (key_lt_bound hlabel hhi.le).trans h_2
    have hmul : xs[i] * (xs.length + 1) < 2 ^ w := by omega
    have hlen : ((raw xs).take i ++ old.drop i).length = xs.length := by
      simp only [List.length_append, List.length_take, raw_length, List.length_drop, h]
      omega
    sep_run
    exact WordRAM.Std.set_take_append_drop (by simpa using hhi)
      (by simpa using h.ge) (by simpa only [raw_getElem hhi, key])
  · sep_run
    rw [List.take_of_length_le (by simp), List.drop_of_length_le (by omega), List.append_nil]

wram_def sortOccurrences (encoder sorter : Nat) (a, n, destination, temporary) {
  r := encoder(a, n, destination)
  r := sorter(destination, temporary, n)
  return 0
}

def sortedSpec (w : Nat) : Spec (List Nat × List Nat × List Nat × Nat) where
  pre := fun (xs, old, temporary, maximum) args => ⨆ (a : Nat) (destination : Nat) (buffer : Nat),
    ⌜args = [a, xs.length, destination, buffer] ∧ old.length = xs.length ∧
      temporary.length = xs.length ∧ (∀ v ∈ xs, v ≤ maximum) ∧
      (maximum + 1) * (xs.length + 1) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list a xs * Assn.list destination old * Assn.list buffer temporary
  post := fun (xs, _, _, _) args value => ⨆ (a : Nat) (destination : Nat) (buffer : Nat) (temporary : List Nat),
    ⌜args = [a, xs.length, destination, buffer] ∧ value = 0 ∧ temporary.length = xs.length⌝ *
      Assn.list a xs * Assn.list destination (sorted xs) * Assn.list buffer temporary

theorem sortOccurrences_meets {w : Nat} {program : Program} {proc encoder sorter : Nat}
    (hp : program.procs[proc]? = some (sortOccurrences encoder sorter))
    (hencoder : program.procs[encoder]? = some encodeKeys)
    (hsorter : Meets w program sorter ((WordRAM.Std.msortSpec w).withCost
      fun x _ => WordRAM.Std.msortCost 43 17 x.1.length)) :
    Meets w program proc ((sortedSpec w).withCost
      fun x _ => 30 * x.1.length + 50 + WordRAM.Std.msortCost 43 17 x.1.length) := by
  have henc := encodeKeys_meets (w := w) hencoder
  sep_enter ⟨xs, old, temporary, maximum⟩
  sep_run
  simp only [raw_length]
  omega

/-- The exact fixed placement contains all four implementation procedures. -/
def indexProgram : Program :=
  ⟨[sortOccurrences 1 2, encodeKeys, WordRAM.Std.msort 3 4 2, WordRAM.Std.merge, WordRAM.Std.copy]⟩

theorem indexProgram_deterministic : indexProgram.IsDeterministic := by
  simp [indexProgram, Program.IsDeterministic, sortOccurrences, encodeKeys,
    WordRAM.Std.msort, WordRAM.Std.merge, WordRAM.Std.copy, forRange, forUp, Stmt.NoRand]

theorem indexProgram_correct (w : Nat) :
    Meets w indexProgram 0 ((sortedSpec w).withCost
      fun x _ => 30 * x.1.length + 50 + WordRAM.Std.msortCost 43 17 x.1.length) := by
  have hm : Meets w indexProgram 3 ((WordRAM.Std.mergeSpec w).withCost
      fun x _ => 43 * (x.1.length + x.2.1.length + 1)) :=
    (WordRAM.Std.merge_meets (w := w) (p := indexProgram) (f := 3)
      (by simp [indexProgram])).withCost_mono (fun x args => by omega)
  have hc : Meets w indexProgram 4 ((WordRAM.Std.copySpec w).withCost
      fun x _ => 17 * (x.1.length + 1)) :=
    (WordRAM.Std.copy_meets (w := w) (p := indexProgram) (f := 4)
      (by simp [indexProgram])).withCost_mono (fun x args => by omega)
  have hs := WordRAM.Std.msort_meets (w := w) (p := indexProgram) (f := 2)
    (mg := 3) (cp := 4) (Km := 43) (Kc := 17) (by simp [indexProgram]) hm hc
  exact sortOccurrences_meets (encoder := 1) (sorter := 2)
    (by simp [indexProgram]) (by simp [indexProgram]) hs

theorem indexProgram_meetsO (w : Nat) :
    MeetsO w indexProgram 0 (sortedSpec w)
      (fun x _ => x.1.length * Nat.clog 2 x.1.length + x.1.length + 1) := by
  refine MeetsO.of_meets (indexProgram_correct w) ⟨520, fun xa => ?_⟩
  simp only [WordRAM.Std.msortCost]
  omega

end BuyAtBulkTight.Execution.OccurrenceKeys
