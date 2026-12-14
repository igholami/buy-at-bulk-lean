import BuyAtBulkTight.Execution.SequenceReporter
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Card

/-!
# Reporting an actual saved simple path from its immutable root

Section 11 permits expanding each selected simple witness once. The execution theorem
below uses that witness's existing `Spells` root: the output is exactly its graph support,
its cost is linear in the vertex count, and every other saved root remains valid. There
is no expansion of unrelated roots or of the entire shared DAG.
-/

namespace BuyAtBulkTight.Execution.PersistentSequence

open WordRAM

/-- A saved simple witness has at most one occurrence per graph vertex, regardless of
how much its immutable sequence DAG shares with other saved witnesses. -/
theorem saved_path_length {n : Nat} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (walk : G.Walk u v) (hpath : walk.IsPath) :
    (walk.support.map Fin.val).length ≤ n := by
  have hn : walk.support.Nodup := by simpa only [SimpleGraph.Walk.isPath_def] using hpath
  simpa using hn.length_le_card

/-- Actual execution reports the same saved graph path. All earlier immutable roots,
including the reversed roots, retain exactly their represented sequences. -/
theorem report_saved_path {n : Nat} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (walk : G.Walk u v) (hpath : walk.IsPath)
    {mem : Nat → Nat} {limit root out pos : Nat}
    (hspells : Spells mem limit root (walk.support.map Fin.val)) (hheap : limit ≤ out)
    (ω : Nat → Bool) :
    ∃ st' cost,
      Runs (reportingWordSize out n n) sequenceProgram ω (report 0)
        (startState [root, out] mem pos)
        (.returned (out + walk.support.length)) st' cost ∧
      ListAt st'.mem out (walk.support.map Fin.val) ∧
      (∀ saved labels, Spells mem limit saved labels → Spells st'.mem limit saved labels) ∧
      (∀ k, k < out ∨ out + walk.support.length ≤ k → st'.mem k = mem k) ∧
      st'.pos = pos ∧ cost + 25 = 39 * walk.support.length ∧ cost ≤ 39 * n := by
  have hlen := saved_path_length walk hpath
  simp only [List.length_map] at hlen
  have hb := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : Nat)) (out + n + n + 4)
  have hroom : out + (walk.support.map Fin.val).length < 2 ^ reportingWordSize out n n := by
    simpa only [List.length_map, reportingWordSize] using
      (show out + walk.support.length < 2 ^ (Nat.log 2 (out + n + n + 4) + 1) by omega)
  have hlabels : ∀ z ∈ walk.support.map Fin.val, z < 2 ^ reportingWordSize out n n := by
    intro z hz
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
    have hq := q.isLt
    simpa only [reportingWordSize] using
      (show q.val < 2 ^ (Nat.log 2 (out + n + n + 4) + 1) by omega)
  obtain ⟨st', cost, hrun, hout, hframe, hpos, hcost⟩ :=
    report_runs (program := sequenceProgram) (self := 0) (pos := pos)
      (by simp [sequenceProgram]) hspells hheap hroom hlabels ω
  simp only [List.length_map] at hrun hframe hcost
  refine ⟨st', cost, hrun, hout, ?_, hframe, hpos, hcost, by omega⟩
  intro saved labels hsaved
  apply hsaved.congr
  intro k hk
  exact hframe k (Or.inl (by omega))

end BuyAtBulkTight.Execution.PersistentSequence
