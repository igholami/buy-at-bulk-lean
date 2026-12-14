import BuyAtBulkTight.WordRam.SparseDartProgram
import BuyAtBulkTight.WordRam.CSRBuildProgram

/-! Complete request-specific sparse CSR construction from original edge
records.  This fixed program contains the actual incidence producer,
merge sort, adjacency searches, and head decoder. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def buildSparseCSR (producer builder : ℕ)
    (records, n, m, source, target, keys, temporary, lows, highs, heads) {
  count := 4 * m + 4
  vertices := n + m + 2
  result := producer(records, keys, n, m, source, target)
  result := builder(keys, count, vertices, temporary, lows, highs, heads)
  return 0
}

def buildSparseCSRSpec (w : ℕ) :
    Spec (ℕ × List (ℕ × ℕ) × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, edges, source, target, oldKeys, oldTemporary, oldLows, oldHighs, oldHeads) args =>
    ⨆ (records : ℕ) (keys : ℕ) (temporary : ℕ) (lows : ℕ) (highs : ℕ) (heads : ℕ),
    ⌜args = [records, n, edges.length, source, target, keys, temporary, lows, highs, heads] ∧
      oldKeys.length = 4 * edges.length + 4 ∧ oldTemporary.length = 4 * edges.length + 4 ∧
      oldLows.length = n + edges.length + 2 ∧ oldHighs.length = n + edges.length + 2 ∧
      oldHeads.length = 4 * edges.length + 4 ∧
      (∀ edge ∈ edges, edge.1 < n ∧ edge.2 < n) ∧ source < n ∧ target < n ∧
      (n + edges.length + 2) * (n + edges.length + 2) < 2 ^ w⌝ *
      Assn.list records (dartRecords edges) * Assn.list keys oldKeys * Assn.list temporary oldTemporary *
      Assn.list lows oldLows * Assn.list highs oldHighs * Assn.list heads oldHeads
  post := fun (n, edges, source, target, _, _, _, _, _) args value =>
    ⨆ (records : ℕ) (keys : ℕ) (temporary : ℕ) (lows : ℕ) (highs : ℕ) (heads : ℕ) (newTemporary : List ℕ),
    ⌜args = [records, n, edges.length, source, target, keys, temporary, lows, highs, heads] ∧ value = 0 ∧
      newTemporary.length = 4 * edges.length + 4⌝ *
      Assn.list records (dartRecords edges) * Assn.list keys (sparseDartKeys n edges source target).mergeSort *
      Assn.list temporary newTemporary *
      Assn.list lows (adjacencyLows (n + edges.length + 2) (sparseDartKeys n edges source target).mergeSort) *
      Assn.list highs (adjacencyHighs (n + edges.length + 2) (sparseDartKeys n edges source target).mergeSort) *
      Assn.list heads ((sparseDartKeys n edges source target).mergeSort.map fun key => key % (n + edges.length + 2))

def sparseCSRCost (vertices edges : ℕ) : ℕ :=
  1600 * edges + buildCSRCost (vertices + edges + 2) (4 * edges + 4) + 1900

theorem buildSparseCSR_meets {w : ℕ} {program : Program} {entry producer builder reader selector : ℕ}
    (placed : program.procs[entry]? = some (buildSparseCSR producer builder))
    (producerPlaced : program.procs[producer]? = some (makeSparseDartKeys reader))
    (readerPlaced : program.procs[reader]? = some (readSparseDartKey selector))
    (selectorPlaced : program.procs[selector]? = some selectDartKey)
    (builderCorrect : Meets w program builder
      ((buildCSRSpec w).withCost fun x _ => buildCSRCost x.2.2.2.2.2 x.1.length)) :
    Meets w program entry ((buildSparseCSRSpec w).withCost fun x _ => sparseCSRCost x.1 x.2.1.length) := by
  have producerCorrect := makeSparseDartKeys_meets (w := w) producerPlaced readerPlaced selectorPlaced
  sep_enter ⟨n, edges, source, target, oldKeys, oldTemporary, oldLows, oldHighs, oldHeads⟩
  have square : (n + edges.length + 2) * (n + edges.length + 2) < 2 ^ w := by assumption
  have wordBounds := sparseDart_word_bounds n edges.length w square
  have keyLength := sparseDartKeys_length n edges source target
  sep_run
  all_goals first | omega |
    (simp_all only [sparseDartKeys_length]; unfold sparseCSRCost; push_cast; omega)

def sparseCSRProgram : Program :=
  ⟨[buildSparseCSR 1 4, makeSparseDartKeys 2, readSparseDartKey 3, selectDartKey,
    buildCSR 5 8 11, Std.msort 6 7 5, Std.merge, Std.copy,
    makeAdjacencyIntervals 9, exactLowerIndex 10, Std.lowerBound, decodeDartHeads]⟩

theorem sparseCSRProgram_meets (w : ℕ) :
    Meets w sparseCSRProgram 0 ((buildSparseCSRSpec w).withCost fun x _ => sparseCSRCost x.1 x.2.1.length) := by
  have mergeCorrect : Meets w sparseCSRProgram 6 ((Std.mergeSpec w).withCost
      fun x _ => 43 * (x.1.length + x.2.1.length + 1)) :=
    (Std.merge_meets (w := w) (by rfl)).withCost_mono (fun _ _ => by omega)
  have copyCorrect : Meets w sparseCSRProgram 7 ((Std.copySpec w).withCost fun x _ => 17 * (x.1.length + 1)) :=
    (Std.copy_meets (w := w) (by rfl)).withCost_mono (fun _ _ => by omega)
  have sortCorrect := Std.msort_meets (w := w) (p := sparseCSRProgram) (f := 5)
    (mg := 6) (cp := 7) (Km := 43) (Kc := 17) (by rfl) mergeCorrect copyCorrect
  have builderCorrect : Meets w sparseCSRProgram 4
      ((buildCSRSpec w).withCost fun x _ => buildCSRCost x.2.2.2.2.2 x.1.length) :=
    buildCSR_meets (by rfl) sortCorrect (by rfl) (by rfl) (by rfl) (by rfl)
  exact buildSparseCSR_meets (by rfl) (by rfl) (by rfl) (by rfl) builderCorrect

theorem sparseCSRProgram_deterministic : sparseCSRProgram.IsDeterministic := by
  simp [sparseCSRProgram, Program.IsDeterministic, buildSparseCSR, makeSparseDartKeys, readSparseDartKey,
    selectDartKey, buildCSR, Std.msort, Std.merge, Std.copy, makeAdjacencyIntervals, exactLowerIndex,
    Std.lowerBound, decodeDartHeads, forRange, forUp, Stmt.NoRand]

#print axioms sparseCSRProgram_meets

end BuyAtBulkTight.WordRam
