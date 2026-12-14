import BuyAtBulkTight.Execution.StoredTreeQueryMachine

/-!
# Original-graph path output from saved occurrence pointers

No root-to-occurrence descriptor lists are inputs to this program. Both are read from
the persistent record array, and the shared record and occurrence arrays are preserved.
The graph statement refers to the very support list written by the machine.
-/

namespace BuyAtBulkTight.Execution.HeavyTree.Chain

open BuyAtBulkTight.Execution.CompactIntervals
open BuyAtBulkTight.Execution.LastOccurrence
open BuyAtBulkTight.Execution.OccurrenceKeys
open WordRAM WordRAM.Sep

def storedGraphQuerySpec (w : Nat) {G : SimpleGraph Nat} (x : StoredQueryInput)
    (hne : expand (layout x.tree) x.queryInput.result ≠ [])
    (hwalk : (expand (layout x.tree) x.queryInput.result).IsChain
      (fun a b => a = b ∨ G.Adj a b)) : Spec Unit where
  pre := fun _ args => (storedQuerySpec w).pre x args
  post := fun _ args value =>
    ⨆ (a : Nat) (records : Nat) (fromBuffer : Nat) (toBuffer : Nat) (lowOut : Nat)
      (highOut : Nat) (directionOut : Nat) (index : Nat) (out : Nat),
    let path := compactPath (layout x.tree) x.queryInput.result hne hwalk
    ⌜args = [a, x.tree.numNodes, records + 3 * position x.tree x.fromSteps 0,
        records + 3 * position x.tree x.toSteps 0, fromBuffer, toBuffer,
        lowOut, highOut, directionOut, index, out] ∧ value = path.support.length⌝ *
      Assn.list a (layout x.tree) * Assn.list records (words x.tree records 0 0 0) *
      Assn.list fromBuffer (encode (descriptors x.tree x.fromSteps)) *
      Assn.list toBuffer (encode (descriptors x.tree x.toSteps)) *
      Assn.list lowOut (lows x.queryInput.result) * Assn.list highOut (highs x.queryInput.result) *
      Assn.list directionOut (directions x.queryInput.result) *
      Assn.list index (sorted (layout x.tree)) * Assn.list out path.support

theorem storedQueryProgram_meets_path (w : Nat) {G : SimpleGraph Nat} (x : StoredQueryInput)
    (hne : expand (layout x.tree) x.queryInput.result ≠ [])
    (hwalk : (expand (layout x.tree) x.queryInput.result).IsChain
      (fun a b => a = b ∨ G.Adj a b)) :
    Meets w storedQueryProgram 0
      ((storedGraphQuerySpec w x hne hwalk).withCost fun _ _ => storedQueryCost x) := by
  obtain ⟨body, hbody, hcorrect⟩ := storedQueryProgram_correct w
  refine ⟨body, hbody, fun _ args => ?_⟩
  simpa only [storedGraphQuerySpec, storedQuerySpec, Spec.withCost, compactPath_support]
    using hcorrect x args

theorem report_stored_tree_query {G : SimpleGraph Nat} (x : StoredQueryInput)
    {fromLabels toLabels : List Nat}
    (fromRoute : Route x.tree x.fromSteps fromLabels) (toRoute : Route x.tree x.toSteps toLabels)
    (heavy : Heavy x.tree) (hc : Compatible (fun a b => a = b ∨ G.Adj a b) x.tree) (w : Nat) :
    ∃ hne : expand (layout x.tree) x.queryInput.result ≠ [],
      ∃ hwalk : (expand (layout x.tree) x.queryInput.result).IsChain
          (fun a b => a = b ∨ G.Adj a b),
        (compactPath (layout x.tree) x.queryInput.result hne hwalk).IsPath ∧
        (compactPath (layout x.tree) x.queryInput.result hne hwalk).support.head? =
          fromLabels.getLast? ∧
        (compactPath (layout x.tree) x.queryInput.result hne hwalk).support.getLast? =
          toLabels.getLast? ∧
        Meets w storedQueryProgram 0 ((storedGraphQuerySpec w x hne hwalk).withCost
          fun _ _ => 2412 * (compactPath (layout x.tree) x.queryInput.result hne hwalk).support.length *
            (Nat.log 2 x.tree.numNodes + 1) ^ 2) := by
  have hs := treeQueryDescriptors_spec fromRoute toRoute heavy
  have he := betweenLabels_endpoints fromRoute toRoute
  have hexp : expand (layout x.tree) x.queryInput.result =
      betweenLabels x.tree x.fromSteps x.toSteps := hs.2.1
  have hn : expand (layout x.tree) x.queryInput.result ≠ [] := by rw [hexp]; exact he.1
  have hw : (expand (layout x.tree) x.queryInput.result).IsChain
      (fun a b => a = b ∨ G.Adj a b) := by
    rw [hexp]
    apply betweenLabels_chain fromRoute toRoute hc
    · intro a b h
      exact h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
    · intro a
      exact Or.inl rfl
  refine ⟨hn, hw, compactPath_isPath _ _ hn hw, ?_, ?_, ?_⟩
  · rw [compactPath_support]
    exact (indexedErase_correct (expand (layout x.tree) x.queryInput.result)).2.2.2.1.trans
      ((congrArg List.head? hexp).trans he.2.1)
  · rw [compactPath_support]
    exact (indexedErase_correct (expand (layout x.tree) x.queryInput.result)).2.2.2.2.trans
      ((congrArg List.getLast? hexp).trans he.2.2)
  · apply (storedQueryProgram_meets_path w x hn hw).withCost_mono
    intro _ _
    simpa only [compactPath_support] using storedQueryCost_bound x fromRoute toRoute heavy

def StoredQueryInput.reorder (x : StoredQueryInput) : StoredQueryInput :=
  {x with
    tree := heavyFirst x.tree
    fromSteps := reorderedSteps x.tree x.fromSteps
    toSteps := reorderedSteps x.tree x.toSteps}

/-- Both saved occurrences are transported through the actual heavy-child swaps.
The source arrays are the output of `preparationProgram_correct`, and the queried
endpoints retain their labels in the original physical tree. -/
theorem report_original_stored_query {G : SimpleGraph Nat} (x : StoredQueryInput)
    {fromLabels toLabels : List Nat}
    (fromRoute : Route x.tree x.fromSteps fromLabels) (toRoute : Route x.tree x.toSteps toLabels)
    (hc : Compatible (fun a b => a = b ∨ G.Adj a b) x.tree) (w : Nat) :
    let y := x.reorder
    ∃ hne : expand (layout y.tree) y.queryInput.result ≠ [],
      ∃ hwalk : (expand (layout y.tree) y.queryInput.result).IsChain
          (fun a b => a = b ∨ G.Adj a b),
        (compactPath (layout y.tree) y.queryInput.result hne hwalk).IsPath ∧
        (compactPath (layout y.tree) y.queryInput.result hne hwalk).support.head? =
          fromLabels.getLast? ∧
        (compactPath (layout y.tree) y.queryInput.result hne hwalk).support.getLast? =
          toLabels.getLast? ∧
        Meets w storedQueryProgram 0 ((storedGraphQuerySpec w y hne hwalk).withCost
          fun _ _ => 2412 * (compactPath (layout y.tree) y.queryInput.result hne hwalk).support.length *
            (Nat.log 2 x.tree.numNodes + 1) ^ 2) := by
  simpa only [StoredQueryInput.reorder, heavyFirst_size] using
    report_stored_tree_query x.reorder fromRoute.reordered toRoute.reordered
      (heavyFirst_heavy x.tree) hc.heavyFirst w

end BuyAtBulkTight.Execution.HeavyTree.Chain
