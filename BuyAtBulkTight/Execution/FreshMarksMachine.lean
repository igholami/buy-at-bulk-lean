import BuyAtBulkTight.Execution.FreshMarkTrace

/-!
# Executed distinct marked vertices with original occurrence witnesses

The array at `seen` is indexed by the actual input vertex ID. Each visit reads
its previous timestamp, writes the current row's timestamp, and emits the
vertex together with its original position only on the first visit. Unused
output capacity is preserved. The marker array can be reused across paths in a
row and across rows without clearing it between rows.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open WordRAM WordRAM.Sep

structure FreshMarksInput where
  seen : List Nat
  nodes : List Nat
  stamp : Nat
  position : Nat
  oldVertices : List Nat
  oldPositions : List Nat

wram_def writeFreshMarks (self : Nat) (seen, source, count, stamp, position, outVertices, outPositions) {
  if count == 0 { return 0 }
  vertex := mem[source]
  previous := mem[seen + vertex]
  mem[seen + vertex] := stamp
  if previous == stamp {
    kept := self(seen, source + 1, count - 1, stamp, position + 1, outVertices, outPositions)
    return kept
  } else {
    mem[outVertices] := vertex
    mem[outPositions] := position
    kept := self(seen, source + 1, count - 1, stamp, position + 1, outVertices + 1, outPositions + 1)
    return kept + 1
  }
}

def freshMarksSpec (w : Nat) : Spec FreshMarksInput where
  pre := fun input args => ⨆ (seen : Nat) (source : Nat) (outVertices : Nat) (outPositions : Nat),
    ⌜args = [seen, source, input.nodes.length, input.stamp, input.position, outVertices, outPositions] ∧
      (∀ v ∈ input.nodes, v < input.seen.length) ∧ input.nodes.length ≤ input.oldVertices.length ∧
      input.nodes.length ≤ input.oldPositions.length ∧ source + input.nodes.length < 2 ^ w ∧
      input.position + input.nodes.length < 2 ^ w ∧ outVertices + input.oldVertices.length < 2 ^ w ∧
      outPositions + input.oldPositions.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list seen input.seen * Assn.list source input.nodes *
      Assn.list outVertices input.oldVertices * Assn.list outPositions input.oldPositions
  post := fun input args kept => ⨆ (seen : Nat) (source : Nat) (outVertices : Nat) (outPositions : Nat),
    ⌜args = [seen, source, input.nodes.length, input.stamp, input.position, outVertices, outPositions] ∧
      kept = (freshMarkTrace input.stamp input.position input.seen input.nodes).2.length⌝ *
      Assn.list seen (freshMarkTrace input.stamp input.position input.seen input.nodes).1 *
      Assn.list source input.nodes *
      Assn.list outVertices ((freshMarkTrace input.stamp input.position input.seen input.nodes).2.map Prod.fst ++
        input.oldVertices.drop kept) *
      Assn.list outPositions ((freshMarkTrace input.stamp input.position input.seen input.nodes).2.map Prod.snd ++
        input.oldPositions.drop kept)

theorem writeFreshMarks_meets {w : Nat} {program : Program} {proc : Nat}
    (hp : program.procs[proc]? = some (writeFreshMarks proc)) :
    Meets w program proc ((freshMarksSpec w).withCost fun input _ => 180 * input.nodes.length + 60) := by
  refine meets_of_below (fun input _ => input.nodes.length) hp fun N hN => ?_
  sep_enter ⟨seen, nodes, stamp, position, oldVertices, oldPositions⟩ with
    hsmall hvalid hvertices hpositions hsource hposition houtVertices houtPositions hcap
  cases nodes with
  | nil =>
    simp only [freshMarksSpec, Spec.withCost, Spec.below, freshMarkTrace, List.length_nil,
      Assn.list_nil, List.map_nil, List.nil_append]
    sep_run
  | cons v nodes =>
    have hv : v < seen.length := hvalid v (by simp)
    have hget : seen.getD v 0 = seen[v] := List.getD_eq_getElem seen 0 hv
    have hvs : ∀ u ∈ nodes, u < (seen.set v stamp).length := by
      intro u hu
      simpa only [List.length_set] using hvalid u (by simp [hu])
    have hcount := freshMarkTrace_length_le stamp (position + 1) (seen.set v stamp) nodes
    by_cases hs : seen.getD v 0 = stamp
    · have hread : seen[v] = stamp := hget.symm.trans hs
      simp only [freshMarksSpec, Spec.withCost, Spec.below, freshMarkTrace, hs, ite_true,
        List.length_cons, Assn.list_cons]
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step from (⟨seen.set v stamp, nodes, stamp, position + 1, oldVertices, oldPositions⟩ : FreshMarksInput)
      sep_run
    · cases oldVertices with
      | nil => simp at hvertices
      | cons firstVertex restVertices =>
        cases oldPositions with
        | nil => simp at hpositions
        | cons firstPosition restPositions =>
          have hread : seen[v] ≠ stamp := fun h => hs (hget.trans h)
          simp only [freshMarksSpec, Spec.withCost, Spec.below, freshMarkTrace, hs, ite_false,
            List.length_cons, List.map_cons, List.cons_append, Assn.list_cons]
          sep_step
          sep_step
          sep_step
          sep_step
          sep_step
          sep_step
          sep_step
          sep_step
          sep_step from (⟨seen.set v stamp, nodes, stamp, position + 1, restVertices, restPositions⟩ : FreshMarksInput)
          sep_run

def freshMarksProgram : Program := ⟨[writeFreshMarks 0]⟩

theorem freshMarksProgram_correct (w : Nat) :
    Meets w freshMarksProgram 0 ((freshMarksSpec w).withCost fun input _ => 180 * input.nodes.length + 60) :=
  writeFreshMarks_meets (by simp [freshMarksProgram])

theorem freshMarksProgram_deterministic : freshMarksProgram.IsDeterministic := by
  simp [freshMarksProgram, Program.IsDeterministic, writeFreshMarks, Stmt.NoRand]

end BuyAtBulkTight.Execution.ExactRational
