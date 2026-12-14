import BuyAtBulkTight.WordRam.CSRIndexProgram
import BuyAtBulkTight.WordRam.DartKeyProgram

/-! A closed constructor for the actual sorted-key, adjacency-interval,
and head arrays.  Sorting, searching, and decoding are all placed in the
fixed program, with their costs added explicitly. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def buildCSR (sorter intervals decoder : ℕ) (keys, count, vertices, temporary, lows, highs, heads) {
  result := sorter(keys, temporary, count)
  result := intervals(keys, count, vertices, lows, highs)
  result := decoder(keys, heads, count, vertices)
  return 0
}

def buildCSRSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (keys, oldTemporary, oldLows, oldHighs, oldHeads, vertices) args =>
    ⨆ (source : ℕ) (temporary : ℕ) (lows : ℕ) (highs : ℕ) (heads : ℕ),
    ⌜args = [source, keys.length, vertices, temporary, lows, highs, heads] ∧
      oldTemporary.length = keys.length ∧ oldLows.length = vertices ∧ oldHighs.length = vertices ∧
      oldHeads.length = keys.length ∧ 0 < vertices ∧ vertices * vertices < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list source keys * Assn.list temporary oldTemporary *
      Assn.list lows oldLows * Assn.list highs oldHighs * Assn.list heads oldHeads
  post := fun (keys, _, _, _, _, vertices) args value =>
    ⨆ (source : ℕ) (temporary : ℕ) (lows : ℕ) (highs : ℕ) (heads : ℕ) (newTemporary : List ℕ),
    ⌜args = [source, keys.length, vertices, temporary, lows, highs, heads] ∧ value = 0 ∧
      newTemporary.length = keys.length⌝ *
      Assn.list source keys.mergeSort * Assn.list temporary newTemporary *
      Assn.list lows (adjacencyLows vertices keys.mergeSort) *
      Assn.list highs (adjacencyHighs vertices keys.mergeSort) *
      Assn.list heads (keys.mergeSort.map fun key => key % vertices)

def buildCSRCost (vertices arcs : ℕ) : ℕ :=
  Std.msortCost 43 17 arcs + adjacencyIntervalCost vertices arcs + 30 * arcs + 150

theorem buildCSR_meets {w : ℕ} {program : Program} {entry sorter intervals lower search decoder : ℕ}
    (placed : program.procs[entry]? = some (buildCSR sorter intervals decoder))
    (sorterCorrect : Meets w program sorter
      ((Std.msortSpec w).withCost fun x _ => Std.msortCost 43 17 x.1.length))
    (intervalsPlaced : program.procs[intervals]? = some (makeAdjacencyIntervals lower))
    (lowerPlaced : program.procs[lower]? = some (exactLowerIndex search))
    (searchPlaced : program.procs[search]? = some Std.lowerBound)
    (decoderPlaced : program.procs[decoder]? = some decodeDartHeads) :
    Meets w program entry ((buildCSRSpec w).withCost fun x _ => buildCSRCost x.2.2.2.2.2 x.1.length) := by
  have decoderCorrect := decodeDartHeads_meets (w := w) decoderPlaced
  sep_enter ⟨keys, oldTemporary, oldLows, oldHighs, oldHeads, vertices⟩
  have intervalsCorrect := makeAdjacencyIntervals_meets (w := w) (vertices := vertices)
    intervalsPlaced lowerPlaced searchPlaced
  have sorted := (Std.mergeSort_sorted_perm keys).1
  have sortedLength : keys.mergeSort.length = keys.length := by simp
  sep_run
  all_goals first | omega | (simp only [List.length_mergeSort]; unfold buildCSRCost; push_cast; omega)

def csrBuildProgram : Program :=
  ⟨[buildCSR 1 4 7, Std.msort 2 3 1, Std.merge, Std.copy,
    makeAdjacencyIntervals 5, exactLowerIndex 6, Std.lowerBound, decodeDartHeads]⟩

theorem csrBuildProgram_meets (w : ℕ) :
    Meets w csrBuildProgram 0 ((buildCSRSpec w).withCost fun x _ => buildCSRCost x.2.2.2.2.2 x.1.length) := by
  have mergeCorrect : Meets w csrBuildProgram 2 ((Std.mergeSpec w).withCost
      fun x _ => 43 * (x.1.length + x.2.1.length + 1)) :=
    (Std.merge_meets (w := w) (by rfl)).withCost_mono (fun _ _ => by omega)
  have copyCorrect : Meets w csrBuildProgram 3 ((Std.copySpec w).withCost fun x _ => 17 * (x.1.length + 1)) :=
    (Std.copy_meets (w := w) (by rfl)).withCost_mono (fun _ _ => by omega)
  have sortCorrect := Std.msort_meets (w := w) (p := csrBuildProgram) (f := 1)
    (mg := 2) (cp := 3) (Km := 43) (Kc := 17) (by rfl) mergeCorrect copyCorrect
  exact buildCSR_meets (by rfl) sortCorrect (by rfl) (by rfl) (by rfl) (by rfl)

theorem csrBuildProgram_deterministic : csrBuildProgram.IsDeterministic := by
  simp [csrBuildProgram, Program.IsDeterministic, buildCSR, Std.msort, Std.merge, Std.copy,
    makeAdjacencyIntervals, exactLowerIndex, Std.lowerBound, decodeDartHeads, forRange, forUp, Stmt.NoRand]

#print axioms csrBuildProgram_meets

end BuyAtBulkTight.WordRam
