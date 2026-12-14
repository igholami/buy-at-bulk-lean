import BuyAtBulkTight.WordRam.SparseDarts
import BuyAtBulkTight.WordRam.DartKeyProgram

/-! The actual request-specific subdivision producer.  It reads each
original two-word edge record and constructs only its four incidences and
the four terminal-leaf incidences, with explicit arithmetic vertex IDs. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def selectDartKey (vertices, a, b, c, d, part) {
  if part == 0 { return a * vertices + b }
  if part == 1 { return b * vertices + a }
  if part == 2 { return c * vertices + d }
  return d * vertices + c
}

def selectDartKeySpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (vertices, a, b, c, d, part) args =>
    ⌜args = [vertices, a, b, c, d, part] ∧ a < vertices ∧ b < vertices ∧
      c < vertices ∧ d < vertices ∧ vertices * vertices < 2 ^ w ∧ 2 < 2 ^ w⌝
  post := fun (vertices, a, b, c, d, part) args value =>
    ⌜args = [vertices, a, b, c, d, part] ∧
      value = dartKey vertices (fourDart a b c d part).1 (fourDart a b c d part).2⌝

theorem selectDartKey_meets {w : ℕ} {program : Program} {entry : ℕ}
    (placed : program.procs[entry]? = some selectDartKey) :
    Meets w program entry ((selectDartKeySpec w).withCost fun _ _ => 100) := by
  sep_enter ⟨vertices, a, b, c, d, part⟩
  have first := dartKey_lt vertices a b (by assumption) (by assumption)
  have reverseFirst := dartKey_lt vertices b a (by assumption) (by assumption)
  have second := dartKey_lt vertices c d (by assumption) (by assumption)
  have reverseSecond := dartKey_lt vertices d c (by assumption) (by assumption)
  unfold dartKey at first reverseFirst second reverseSecond
  sep_run
  all_goals first | omega | (simp_all only [fourDart, dartKey, ite_true, ite_false])

theorem sparseDart_word_bounds (n m w : ℕ) (square : (n + m + 2) * (n + m + 2) < 2 ^ w) :
    n + m + 2 < 2 ^ w ∧ 4 * m + 4 < 2 ^ w ∧ 4 < 2 ^ w := by
  constructor
  · nlinarith
  constructor <;> nlinarith

wram_def readSparseDartKey (selector : ℕ) (records, n, m, source, target, index) {
  vertices := n + m + 2
  part := index % 4
  if index < 4 * m {
    edge := index / 4
    left := mem[records + 2 * edge]
    right := mem[records + 2 * edge + 1]
    middle := n + edge
    value := selector(vertices, left, middle, right, middle, part)
    return value
  }
  value := selector(vertices, source, n + m, target, n + m + 1, part)
  return value
}

def readSparseDartKeySpec (w : ℕ) : Spec (ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (n, edges, source, target, index) args => ⨆ (records : ℕ),
    ⌜args = [records, n, edges.length, source, target, index] ∧
      (∀ edge ∈ edges, edge.1 < n ∧ edge.2 < n) ∧ source < n ∧ target < n ∧
      index < 4 * edges.length + 4 ∧ (n + edges.length + 2) * (n + edges.length + 2) < 2 ^ w⌝ *
      Assn.list records (dartRecords edges)
  post := fun (n, edges, source, target, index) args value => ⨆ (records : ℕ),
    ⌜args = [records, n, edges.length, source, target, index] ∧
      value = dartKey (n + edges.length + 2) (sparseDartAt n edges source target index).1
        (sparseDartAt n edges source target index).2⌝ * Assn.list records (dartRecords edges)

theorem readSparseDartKey_meets {w : ℕ} {program : Program} {entry selector : ℕ}
    (placed : program.procs[entry]? = some (readSparseDartKey selector))
    (selectorPlaced : program.procs[selector]? = some selectDartKey) :
    Meets w program entry ((readSparseDartKeySpec w).withCost fun _ _ => 250) := by
  have selectorCorrect := selectDartKey_meets (w := w) selectorPlaced
  sep_enter ⟨n, edges, source, target, index⟩
  have endpoints : ∀ edge ∈ edges, edge.1 < n ∧ edge.2 < n := by assumption
  have square : (n + edges.length + 2) * (n + edges.length + 2) < 2 ^ w := by assumption
  have wordBounds := sparseDart_word_bounds n edges.length w square
  have recordLength := dartRecords_length edges
  have partBound := Nat.mod_lt index (by decide : 0 < 4)
  by_cases inside : index < 4 * edges.length
  · have edgeBound : index / 4 < edges.length := by omega
    have endpointBounds := endpoints edges[index / 4] (List.getElem_mem edgeBound)
    have tailValue := dartRecords_tail edges (index / 4) edgeBound
    have headValue := dartRecords_head edges (index / 4) edgeBound
    sep_run
    all_goals first
      | omega
      | (simp_all only [tailValue, headValue, sparseDartAt, inside, ite_true,
          List.getD_eq_getElem _ _ edgeBound] <;> omega)
  · sep_run
    all_goals first
      | omega
      | (simp_all only [sparseDartAt, inside, ite_false] <;> omega)

def sparseDartKeys (n : ℕ) (edges : List (ℕ × ℕ)) (source target : ℕ) : List ℕ :=
  encodedDarts (n + edges.length + 2) (sparseDarts n edges source target)

theorem sparseDartKeys_length (n : ℕ) (edges : List (ℕ × ℕ)) (source target : ℕ) :
    (sparseDartKeys n edges source target).length = 4 * edges.length + 4 := by
  simp only [sparseDartKeys, encodedDarts, List.length_map, sparseDarts_length]

wram_def makeSparseDartKeys (reader : ℕ) (records, output, n, m, source, target) {
  count := 4 * m + 4
  value := 0
  for index in 0 .. count {
    value := reader(records, n, m, source, target, index)
    mem[output + index] := value
    value := 0
  }
  return 0
}

def makeSparseDartKeysSpec (w : ℕ) : Spec (ℕ × List (ℕ × ℕ) × ℕ × ℕ × List ℕ) where
  pre := fun (n, edges, source, target, old) args => ⨆ (records : ℕ) (output : ℕ),
    ⌜args = [records, output, n, edges.length, source, target] ∧ old.length = 4 * edges.length + 4 ∧
      (∀ edge ∈ edges, edge.1 < n ∧ edge.2 < n) ∧ source < n ∧ target < n ∧
      (n + edges.length + 2) * (n + edges.length + 2) < 2 ^ w⌝ *
      Assn.list records (dartRecords edges) * Assn.list output old
  post := fun (n, edges, source, target, _) args value => ⨆ (records : ℕ) (output : ℕ),
    ⌜args = [records, output, n, edges.length, source, target] ∧ value = 0⌝ *
      Assn.list records (dartRecords edges) * Assn.list output (sparseDartKeys n edges source target)

theorem makeSparseDartKeys_meets {w : ℕ} {program : Program} {entry reader selector : ℕ}
    (placed : program.procs[entry]? = some (makeSparseDartKeys reader))
    (readerPlaced : program.procs[reader]? = some (readSparseDartKey selector))
    (selectorPlaced : program.procs[selector]? = some selectDartKey) :
    Meets w program entry ((makeSparseDartKeysSpec w).withCost fun x _ => 1600 * x.2.1.length + 1700) := by
  have readerCorrect := readSparseDartKey_meets (w := w) readerPlaced selectorPlaced
  sep_enter ⟨n, edges, source, target, old⟩
  have oldLength : old.length = 4 * edges.length + 4 := by assumption
  have square : (n + edges.length + 2) * (n + edges.length + 2) < 2 ^ w := by assumption
  have wordBounds := sparseDart_word_bounds n edges.length w square
  have outputLength := sparseDartKeys_length n edges source target
  sep_step
  sep_step
  sep_for fun index =>
    ⟨[records, output, n, edges.length, source, target, 4 * edges.length + 4, 0, index],
      index ≤ 4 * edges.length + 4, 380 * (4 * edges.length + 4 - index) + 30,
      [Assn.list records (dartRecords edges),
        Assn.list output ((sparseDartKeys n edges source target).take index ++ old.drop index)]⟩
  · have bufferLength :
        ((sparseDartKeys n edges source target).take index ++ old.drop index).length = 4 * edges.length + 4 := by
      simp only [List.length_append, List.length_take, List.length_drop, outputLength, oldLength]
      omega
    sep_run
    apply Std.set_take_append_drop (by omega) (by omega)
    simpa only [sparseDartKeys, encodedDarts, List.getElem_map, sparseDarts, List.getElem_ofFn] using hvalue.symm
  · sep_run
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]

def sparseDartProgram : Program := ⟨[makeSparseDartKeys 1, readSparseDartKey 2, selectDartKey]⟩

theorem sparseDartProgram_meets (w : ℕ) :
    Meets w sparseDartProgram 0 ((makeSparseDartKeysSpec w).withCost fun x _ => 1600 * x.2.1.length + 1700) :=
  makeSparseDartKeys_meets (by rfl) (by rfl) (by rfl)

theorem sparseDartProgram_deterministic : sparseDartProgram.IsDeterministic := by
  simp [sparseDartProgram, Program.IsDeterministic, makeSparseDartKeys, readSparseDartKey, selectDartKey,
    forRange, forUp, Stmt.NoRand]

#print axioms sparseDartProgram_meets

end BuyAtBulkTight.WordRam
