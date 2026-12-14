import BuyAtBulkTight.Execution.HeavyChainCollectSpec
import BuyAtBulkTight.Execution.HeavyTreeQueryReporter

/-!
# Closed path reporting from two saved physical occurrences

Both root-to-occurrence interval lists are obtained by following the persistent records
written during preprocessing. Their lengths are computed from the returned output
pointers. The program then computes the common ancestor, writes the clipped interval
arrays, and reports the simple path through the sparse global occurrence index.
-/

namespace BuyAtBulkTight.Execution.HeavyTree.Chain

open BuyAtBulkTight.Execution.CompactIntervals
open BuyAtBulkTight.Execution.LastOccurrence
open BuyAtBulkTight.Execution.OccurrenceKeys
open BuyAtBulkTight.Execution.IntervalOccurrence
open BuyAtBulkTight.Execution.PersistentSequence
open WordRAM WordRAM.Sep

structure StoredQueryInput where
  tree : Tree
  fromSteps : List Bool
  toSteps : List Bool
  oldFrom : List Nat
  oldTo : List Nat
  oldLow : List Nat
  oldHigh : List Nat
  oldDirection : List Nat
  oldOutput : List Nat
  maximum : Nat

def StoredQueryInput.queryInput (x : StoredQueryInput) : QueryInput :=
  treeInput x.tree x.fromSteps x.toSteps x.oldLow x.oldHigh x.oldDirection x.oldOutput x.maximum

wram_def storedQuery (collector reporter : Nat)
    (a, n, fromRoot, toRoot, fromBuffer, toBuffer, lowOut, highOut, directionOut, index, out) {
  fromEnd := collector(fromRoot, fromBuffer)
  toEnd := collector(toRoot, toBuffer)
  fromCount := (fromEnd - fromBuffer) / 3
  toCount := (toEnd - toBuffer) / 3
  written := reporter(a, n, fromBuffer, fromCount, toBuffer, toCount,
    lowOut, highOut, directionOut, index, out)
  return written
}

def storedQuerySpec (w : Nat) : Spec StoredQueryInput where
  pre := fun x args =>
    ⨆ (a : Nat) (records : Nat) (fromBuffer : Nat) (toBuffer : Nat) (lowOut : Nat)
      (highOut : Nat) (directionOut : Nat) (index : Nat) (out : Nat),
    let ds := descriptors x.tree x.fromSteps
    let es := descriptors x.tree x.toSteps
    ⌜args = [a, x.tree.numNodes, records + 3 * position x.tree x.fromSteps 0,
        records + 3 * position x.tree x.toSteps 0, fromBuffer, toBuffer,
        lowOut, highOut, directionOut, index, out] ∧
      (∃ labels, Route x.tree x.fromSteps labels) ∧
      (∃ labels, Route x.tree x.toSteps labels) ∧ 0 < records ∧
      x.oldFrom.length = 3 * ds.length ∧ x.oldTo.length = 3 * es.length ∧
      x.oldLow.length = ds.length + es.length ∧ x.oldHigh.length = ds.length + es.length ∧
      x.oldDirection.length = ds.length + es.length ∧
      x.oldOutput.length = (indexedErase (expand (layout x.tree) x.queryInput.result)).length ∧
      (∀ v ∈ layout x.tree, v ≤ x.maximum) ∧
      records + 3 * x.tree.numNodes ≤ fromBuffer ∧
      records + 3 * x.tree.numNodes ≤ toBuffer ∧
      fromBuffer + x.oldFrom.length < 2 ^ w ∧ toBuffer + x.oldTo.length < 2 ^ w ∧
      lowOut + x.oldLow.length < 2 ^ w ∧ highOut + x.oldHigh.length < 2 ^ w ∧
      directionOut + x.oldDirection.length < 2 ^ w ∧
      ds.length + es.length < 2 ^ w ∧ total ds + total es < 2 ^ w ∧
      (x.maximum + 1) * (x.tree.numNodes + 1) < 2 ^ w ∧ 3 < 2 ^ w ∧
      out + x.oldOutput.length < 2 ^ w⌝ *
      Assn.list a (layout x.tree) * Assn.list records (words x.tree records 0 0 0) *
      Assn.list fromBuffer x.oldFrom * Assn.list toBuffer x.oldTo *
      Assn.list lowOut x.oldLow * Assn.list highOut x.oldHigh *
      Assn.list directionOut x.oldDirection * Assn.list index (sorted (layout x.tree)) *
      Assn.list out x.oldOutput
  post := fun x args value =>
    ⨆ (a : Nat) (records : Nat) (fromBuffer : Nat) (toBuffer : Nat) (lowOut : Nat)
      (highOut : Nat) (directionOut : Nat) (index : Nat) (out : Nat),
    ⌜args = [a, x.tree.numNodes, records + 3 * position x.tree x.fromSteps 0,
        records + 3 * position x.tree x.toSteps 0, fromBuffer, toBuffer,
        lowOut, highOut, directionOut, index, out] ∧
      value = (indexedErase (expand (layout x.tree) x.queryInput.result)).length⌝ *
      Assn.list a (layout x.tree) * Assn.list records (words x.tree records 0 0 0) *
      Assn.list fromBuffer (encode (descriptors x.tree x.fromSteps)) *
      Assn.list toBuffer (encode (descriptors x.tree x.toSteps)) *
      Assn.list lowOut (lows x.queryInput.result) * Assn.list highOut (highs x.queryInput.result) *
      Assn.list directionOut (directions x.queryInput.result) *
      Assn.list index (sorted (layout x.tree)) *
      Assn.list out (indexedErase (expand (layout x.tree) x.queryInput.result))

def storedQueryCost (x : StoredQueryInput) : Nat :=
  queryCost x.queryInput + 50 * ((descriptors x.tree x.fromSteps).length +
    (descriptors x.tree x.toSteps).length) + 100

theorem storedQuery_meets {w : Nat} {program : Program} {proc collector reporter : Nat}
    (hp : program.procs[proc]? = some (storedQuery collector reporter))
    (hc : Meets w program collector ((collectArraySpec w).withCost
      fun x _ => 50 * (descriptors x.1 x.2.1).length + 4))
    (hr : Meets w program reporter ((queryReportSpec w).withCost fun x _ => queryCost x)) :
    Meets w program proc ((storedQuerySpec w).withCost fun x _ => storedQueryCost x) := by
  sep_enter x with hfrom hto hrecords hlenFrom hlenTo hlenLow hlenHigh hlenDirection
    hlenOutput hlabels hheapFrom hheapTo hroomFrom hroomTo hroomLow hroomHigh
    hroomDirection hcount htotal hkeys hcap hroomOutput
  obtain ⟨fromLabels, fromRoute⟩ := hfrom
  obtain ⟨toLabels, toRoute⟩ := hto
  have hfromExists : ∃ labels, Route x.tree x.fromSteps labels := ⟨fromLabels, fromRoute⟩
  have htoExists : ∃ labels, Route x.tree x.toSteps labels := ⟨toLabels, toRoute⟩
  have hf := descriptors_valid fromRoute
  have ht := descriptors_valid toRoute
  have hbaseLength : x.queryInput.base.length = x.tree.numNodes := by
    simp [StoredQueryInput.queryInput, treeInput]
  have hqueryKeys : (x.queryInput.maximum + 1) * (x.queryInput.base.length + 1) < 2 ^ w := by
    simpa [StoredQueryInput.queryInput, treeInput] using hkeys
  have hdivF : (fromBuffer + 3 * (descriptors x.tree x.fromSteps).length - fromBuffer) / 3 =
      (descriptors x.tree x.fromSteps).length := by omega
  have hdivT : (toBuffer + 3 * (descriptors x.tree x.toSteps).length - toBuffer) / 3 =
      (descriptors x.tree x.toSteps).length := by omega
  sep_step from (x.tree, x.fromSteps, x.oldFrom)
  sep_step from (x.tree, x.toSteps, x.oldTo)
  sep_step
  sep_step
  sep_step from x.queryInput
  simp only [storedQuerySpec, Spec.withCost, storedQueryCost, StoredQueryInput.queryInput,
    treeInput, layout_length]
  sep_run

def storedQueryProgram : Program :=
  ⟨[storedQuery 1 3, collect 1 2, allocate, queryReport 4 8, endpoints 5 7,
    scanPairs 6, scanRow, writeClamped, compactReport 9 10, compactRead,
    compactLast 11, localLast 12 13, queryInterval 14, queryInterval 15,
    lastInInterval 16, firstInInterval 16, WordRAM.Std.lowerBound]⟩

theorem storedQueryProgram_correct (w : Nat) :
    Meets w storedQueryProgram 0 ((storedQuerySpec w).withCost fun x _ => storedQueryCost x) := by
  have hc := collectArray_meets (w := w) (program := storedQueryProgram)
    (self := 1) (allocator := 2) (by simp [storedQueryProgram]) (by simp [storedQueryProgram])
  have he := endpoints_meets (w := w) (program := storedQueryProgram)
    (proc := 4) (intersector := 5) (row := 6) (writer := 7)
    (by simp [storedQueryProgram]) (by simp [storedQueryProgram])
    (by simp [storedQueryProgram]) (by simp [storedQueryProgram])
  have hr : Meets w storedQueryProgram 8 ((compactReportSpec w).withCost
      fun x _ => (indexedErase (expand x.1 x.2.1)).length * reportStepCost x.1 x.2.1 + 30) := by
    apply compactReport_meets (reader := 9) (finder := 10)
      (by simp [storedQueryProgram]) (by simp [storedQueryProgram])
    apply compactLast_meets (query := 11) (by simp [storedQueryProgram])
    exact localLast_meets (lastProc := 12) (firstProc := 13) (by simp [storedQueryProgram])
      (lastQuery_meets (intervalProc := 14) (search := 16)
        (by simp [storedQueryProgram]) (by simp [storedQueryProgram]) (by simp [storedQueryProgram]))
      (firstQuery_meets (intervalProc := 15) (search := 16)
        (by simp [storedQueryProgram]) (by simp [storedQueryProgram]) (by simp [storedQueryProgram]))
  have hq := queryReport_meets (proc := 3) (builder := 4) (reporter := 8)
    (by simp [storedQueryProgram]) he hr
  exact storedQuery_meets (collector := 1) (reporter := 3) (by simp [storedQueryProgram]) hc hq

theorem storedQueryProgram_deterministic : storedQueryProgram.IsDeterministic := by
  simp [storedQueryProgram, Program.IsDeterministic, storedQuery, collect, allocate,
    queryReport, endpoints, scanPairs, scanRow, writeClamped, compactReport, compactRead,
    compactLast, localLast, queryInterval, lastInInterval, firstInInterval,
    WordRAM.Std.lowerBound, forRange, forUp, Stmt.NoRand]

/-- The bound includes both traversals of the actually stored preceding-chain pointers,
the common-ancestor scan, descriptor writes, and all reported labels. -/
theorem storedQueryCost_bound (x : StoredQueryInput) {fromLabels toLabels : List Nat}
    (fromRoute : Route x.tree x.fromSteps fromLabels) (toRoute : Route x.tree x.toSteps toLabels)
    (heavy : Heavy x.tree) :
    storedQueryCost x ≤ 2412 * (indexedErase (expand (layout x.tree) x.queryInput.result)).length *
      (Nat.log 2 x.tree.numNodes + 1) ^ 2 := by
  have hq := tree_queryCost_bound fromRoute toRoute heavy
    x.oldLow x.oldHigh x.oldDirection x.oldOutput x.maximum
  have hf := descriptors_count_log fromRoute heavy
  have ht := descriptors_count_log toRoute heavy
  have hs := treeQueryDescriptors_spec fromRoute toRoute heavy
  have he := betweenLabels_endpoints fromRoute toRoute
  have hexp : expand (layout x.tree) x.queryInput.result =
      betweenLabels x.tree x.fromSteps x.toSteps := hs.2.1
  have hne : expand (layout x.tree) x.queryInput.result ≠ [] := by rw [hexp]; exact he.1
  have hQ : 1 ≤ (indexedErase (expand (layout x.tree) x.queryInput.result)).length :=
    List.length_pos_iff.mpr (erased_nonempty hne)
  have hL : 1 ≤ Nat.log 2 x.tree.numNodes + 1 := by omega
  have hlow : 50 * ((descriptors x.tree x.fromSteps).length +
      (descriptors x.tree x.toSteps).length) + 100 ≤ 200 * (Nat.log 2 x.tree.numNodes + 1) ^ 2 := by
    nlinarith
  have habsorb := Nat.mul_le_mul_left (200 * (Nat.log 2 x.tree.numNodes + 1) ^ 2) hQ
  change queryCost x.queryInput ≤
    2212 * (indexedErase (expand (layout x.tree) x.queryInput.result)).length *
      (Nat.log 2 x.tree.numNodes + 1) ^ 2 at hq
  dsimp only [storedQueryCost]
  nlinarith

end BuyAtBulkTight.Execution.HeavyTree.Chain
