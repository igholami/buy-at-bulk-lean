import BuyAtBulkTight.WordRam.ParentArrayFacts
import BuyAtBulkTight.External.WordRAM.Std.Array

/-! An actual linear RAM pass over a Dijkstra parent table.  It writes the
target-to-source chain, returns its exact length, and pads the remaining
output cells with the source.  Its read indices are derived from the chain
proved for the actual Dijkstra output. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

wram_def traceParentArray (parents, source, target, vertices, output) {
  current := target
  count := 0
  for i in 0 .. vertices {
    mem[output + i] := current
    if current == source {
      skip
    } else {
      current := mem[parents + current]
      count := count + 1
    }
  }
  return count + 1
}

def traceParentArraySpec (_w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (parents, old, source, target, path) args => ⨆ (pp : ℕ) (output : ℕ),
    ⌜args = [pp, source, target, parents.length, output] ∧ old.length = parents.length ∧
      ParentChain (fun v => parents.getD v 0) source target path ∧ path.length ≤ parents.length ∧
      ∀ v ∈ path, v < parents.length⌝ * Assn.list pp parents * Assn.list output old
  post := fun (parents, _, source, target, path) args value => ⨆ (pp : ℕ) (output : ℕ),
    ⌜args = [pp, source, target, parents.length, output] ∧ value = path.length⌝ *
      Assn.list pp parents * Assn.list output (parentTraceArray parents.length source path)

theorem traceParentArray_meets {w : ℕ} {p : Program} {f : ℕ}
    (placed : p.procs[f]? = some traceParentArray) :
    Meets w p f ((traceParentArraySpec w).withCost fun x _ => 100 * x.1.length + 100) := by
  sep_enter ⟨parents, old, source, target, path⟩
  have oldLength : old.length = parents.length := by assumption
  have chain : ParentChain (fun v => parents.getD v 0) source target path := by assumption
  have pathLength : path.length ≤ parents.length := by assumption
  have bounded : ∀ v ∈ path, v < parents.length := by assumption
  have start := chain.getD_zero
  have positive := chain.length_pos
  have outputLength := parentTraceArray_length parents.length source path
  sep_step
  sep_step
  sep_for fun i => ⟨[pp, source, target, parents.length, output, path.getD i source,
    min i (path.length - 1), i], i ≤ parents.length, 80 * (parents.length - i) + 20,
    [Assn.list pp parents,
      Assn.list output ((parentTraceArray parents.length source path).take i ++ old.drop i)]⟩
  · have currentBound := bounded (path.getD i source) (chain.getD_mem i)
    have currentEntry : parents.getD (path.getD i source) 0 = parents[path.getD i source] :=
      List.getD_eq_getElem _ _ currentBound
    have nextRoot := chain.getD_next_root i
    have nextParent := chain.getD_next i
    have nextCount := chain.counter_step i
    have bufferLength :
        ((parentTraceArray parents.length source path).take i ++ old.drop i).length = parents.length := by
      simp only [List.length_append, List.length_take, outputLength, List.length_drop, oldLength]
      omega
    have write :
        ((parentTraceArray parents.length source path).take i ++ old.drop i).set i (path.getD i source) =
          (parentTraceArray parents.length source path).take (i + 1) ++ old.drop (i + 1) := by
      apply Std.set_take_append_drop (by simpa only [outputLength] using hhi) (by omega)
      simp only [parentTraceArray, List.getElem_ofFn]
    sep_run
    all_goals first
      | exact write
      | simp_all only [ite_true, ite_false]
  · have finished : min parents.length (path.length - 1) + 1 = path.length := by omega
    sep_run
    all_goals first
      | exact finished
      | (rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil])

theorem traceParentArray_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (placed : p.procs[f]? = some traceParentArray) :
    MeetsO w p f (traceParentArraySpec w) (fun x _ => x.1.length + 1) :=
  MeetsO.of_meets (traceParentArray_meets placed) (by wram_dominated)

theorem traceParentArray_noRand : traceParentArray.NoRand := by decide

def parentTraceProgram : Program := ⟨[traceParentArray]⟩

theorem parentTraceProgram_meets (w : ℕ) :
    Meets w parentTraceProgram 0 ((traceParentArraySpec w).withCost fun x _ => 100 * x.1.length + 100) :=
  traceParentArray_meets (by rfl)

#print axioms traceParentArray_meets
#print axioms parentTraceProgram_meets

end BuyAtBulkTight.WordRam
