import BuyAtBulkTight.Execution.HeavyChainQueryReporting

/-!
# Original-graph path output of the closed tree-query/reporting program

The common ancestor and the interval metadata are computed by linked machine procedures.
The postcondition owns the actual simple path's support, and the cost is proportional to
the number of labels actually reported. Physical-tree construction and its connection to
the paper's prefix-sharing merge forest remain separate producer obligations.
-/

namespace BuyAtBulkTight.Execution.HeavyTree.Chain

open BuyAtBulkTight.Execution.CompactIntervals
open BuyAtBulkTight.Execution.LastOccurrence
open BuyAtBulkTight.Execution.OccurrenceKeys
open WordRAM WordRAM.Sep

def graphQuerySpec (w : Nat) {G : SimpleGraph Nat} (x : QueryInput)
    (hne : expand x.base x.result ≠ [])
    (hwalk : (expand x.base x.result).IsChain (fun a b => a = b ∨ G.Adj a b)) : Spec Unit where
  pre := fun _ args => (queryReportSpec w).pre x args
  post := fun _ args value =>
    ⨆ (a : Nat) (fromPtr : Nat) (toPtr : Nat) (lowOut : Nat) (highOut : Nat)
      (directionOut : Nat) (index : Nat) (out : Nat),
    ⌜args = [a, x.base.length, fromPtr, x.fromIntervals.length, toPtr, x.toIntervals.length,
        lowOut, highOut, directionOut, index, out] ∧
      value = (compactPath x.base x.result hne hwalk).support.length⌝ *
      Assn.list a x.base * Assn.list fromPtr (encode x.fromIntervals) *
      Assn.list toPtr (encode x.toIntervals) * Assn.list lowOut (lows x.result) *
      Assn.list highOut (highs x.result) * Assn.list directionOut (directions x.result) *
      Assn.list index (sorted x.base) * Assn.list out (compactPath x.base x.result hne hwalk).support

theorem queryReportingProgram_meets_path (w : Nat) {G : SimpleGraph Nat} (x : QueryInput)
    (hne : expand x.base x.result ≠ [])
    (hwalk : (expand x.base x.result).IsChain (fun a b => a = b ∨ G.Adj a b)) :
    Meets w queryReportingProgram 0 ((graphQuerySpec w x hne hwalk).withCost fun _ _ => queryCost x) := by
  obtain ⟨body, hbody, hcorrect⟩ := queryReportingProgram_correct w
  refine ⟨body, hbody, fun _ args => ?_⟩
  simpa only [graphQuerySpec, queryReportSpec, Spec.withCost, compactPath_support] using hcorrect x args

def treeInput (tree : Tree) (fromSteps toSteps : List Bool)
    (oldLow oldHigh oldDirection oldOutput : List Nat) (maximum : Nat) : QueryInput :=
  ⟨layout tree, descriptors tree fromSteps, descriptors tree toSteps,
    oldLow, oldHigh, oldDirection, oldOutput, maximum⟩

@[simp] theorem treeInput_result (tree : Tree) (fromSteps toSteps : List Bool)
    (oldLow oldHigh oldDirection oldOutput : List Nat) (maximum : Nat) :
    (treeInput tree fromSteps toSteps oldLow oldHigh oldDirection oldOutput maximum).result =
      treeQueryDescriptors tree fromSteps toSteps := rfl

theorem erased_nonempty {xs : List Nat} (hne : xs ≠ []) : indexedErase xs ≠ [] := by
  intro he
  have hh := (indexedErase_correct xs).2.2.2.1
  rw [he] at hh
  cases xs with
  | nil => exact hne rfl
  | cons a xs => simp at hh

theorem tree_queryCost_bound {tree : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat} (fromRoute : Route tree fromSteps fromLabels)
    (toRoute : Route tree toSteps toLabels) (heavy : Heavy tree)
    (oldLow oldHigh oldDirection oldOutput : List Nat) (maximum : Nat) :
    let x := treeInput tree fromSteps toSteps oldLow oldHigh oldDirection oldOutput maximum
    queryCost x ≤ 2212 * (indexedErase (expand x.base x.result)).length *
      (Nat.log 2 tree.numNodes + 1) ^ 2 := by
  intro x
  let L := Nat.log 2 tree.numNodes + 1
  let Q := (indexedErase (expand x.base x.result)).length
  have hf := descriptors_count_log fromRoute heavy
  have ht := descriptors_count_log toRoute heavy
  have hs := treeQueryDescriptors_spec fromRoute toRoute heavy
  have he := betweenLabels_endpoints fromRoute toRoute
  have hexp : expand x.base x.result = betweenLabels tree fromSteps toSteps := hs.2.1
  have hn : expand x.base x.result ≠ [] := by
    rw [hexp]
    exact he.1
  have hQ : 1 ≤ Q := List.length_pos_iff.mpr (erased_nonempty hn)
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hp := Nat.mul_le_mul hf (Nat.add_le_add_right (Nat.mul_le_mul_left 100 ht) 400)
  have hconstruction : x.fromIntervals.length * (100 * x.toIntervals.length + 400) +
      200 * x.toIntervals.length + 300 ≤ 1000 * L ^ 2 := by
    dsimp [x, treeInput]
    dsimp [L] at *
    nlinarith
  have hm := Nat.mul_le_mul_right L hs.2.2
  have hstep' : reportStepCost x.base x.result ≤ 1212 * L ^ 2 := by
    change reportStepCost (layout tree) (treeQueryDescriptors tree fromSteps toSteps) ≤ _
    have hstep := reportStepCost_le (layout tree) (treeQueryDescriptors tree fromSteps toSteps)
    rw [layout_length] at hstep
    dsimp [L] at *
    nlinarith
  have hreport := Nat.mul_le_mul_left Q hstep'
  have habsorb := Nat.mul_le_mul_right (1000 * L ^ 2) hQ
  dsimp only [queryCost]
  change x.fromIntervals.length * (100 * x.toIntervals.length + 400) +
      200 * x.toIntervals.length + 300 + Q * reportStepCost x.base x.result ≤ 2212 * Q * L ^ 2
  nlinarith

/-- Exact original-graph endpoints, simple-path support, and executed output-sensitive
cost for an actual heavy physical tree. All query/reporting callees are closed. -/
theorem report_tree_query {G : SimpleGraph Nat} {tree : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat} (fromRoute : Route tree fromSteps fromLabels)
    (toRoute : Route tree toSteps toLabels) (heavy : Heavy tree)
    (hc : Compatible (fun a b => a = b ∨ G.Adj a b) tree)
    (w : Nat) (oldLow oldHigh oldDirection oldOutput : List Nat) (maximum : Nat) :
    let x := treeInput tree fromSteps toSteps oldLow oldHigh oldDirection oldOutput maximum
    ∃ hne : expand x.base x.result ≠ [],
      ∃ hwalk : (expand x.base x.result).IsChain (fun a b => a = b ∨ G.Adj a b),
        (compactPath x.base x.result hne hwalk).IsPath ∧
        (compactPath x.base x.result hne hwalk).support.head? = fromLabels.getLast? ∧
        (compactPath x.base x.result hne hwalk).support.getLast? = toLabels.getLast? ∧
        Meets w queryReportingProgram 0 ((graphQuerySpec w x hne hwalk).withCost
          fun _ _ => 2212 * (compactPath x.base x.result hne hwalk).support.length *
            (Nat.log 2 tree.numNodes + 1) ^ 2) := by
  intro x
  have hs := treeQueryDescriptors_spec fromRoute toRoute heavy
  have he := betweenLabels_endpoints fromRoute toRoute
  have hexp : expand x.base x.result = betweenLabels tree fromSteps toSteps := hs.2.1
  have hn : expand x.base x.result ≠ [] := by rw [hexp]; exact he.1
  have hw : (expand x.base x.result).IsChain (fun a b => a = b ∨ G.Adj a b) := by
    rw [hexp]
    apply betweenLabels_chain fromRoute toRoute hc
    · intro a b h
      exact h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
    · intro a
      exact Or.inl rfl
  refine ⟨hn, hw, compactPath_isPath x.base x.result hn hw, ?_, ?_, ?_⟩
  · rw [compactPath_support]
    exact (indexedErase_correct (expand x.base x.result)).2.2.2.1.trans
      ((congrArg List.head? hexp).trans he.2.1)
  · rw [compactPath_support]
    exact (indexedErase_correct (expand x.base x.result)).2.2.2.2.trans
      ((congrArg List.getLast? hexp).trans he.2.2)
  · apply (queryReportingProgram_meets_path w x hn hw).withCost_mono
    intro _ _
    simpa only [compactPath_support] using
      tree_queryCost_bound fromRoute toRoute heavy oldLow oldHigh oldDirection oldOutput maximum

/-- The queried occurrences and endpoints refer to the original child ordering.
The prepared arrays are precisely those produced by `preparationProgram_correct`. -/
theorem report_original_tree_query {G : SimpleGraph Nat} {tree : Tree}
    {fromSteps toSteps : List Bool} {fromLabels toLabels : List Nat}
    (fromRoute : Route tree fromSteps fromLabels) (toRoute : Route tree toSteps toLabels)
    (hc : Compatible (fun a b => a = b ∨ G.Adj a b) tree)
    (w : Nat) (oldLow oldHigh oldDirection oldOutput : List Nat) (maximum : Nat) :
    let x := treeInput (heavyFirst tree) (reorderedSteps tree fromSteps) (reorderedSteps tree toSteps)
      oldLow oldHigh oldDirection oldOutput maximum
    ∃ hne : expand x.base x.result ≠ [],
      ∃ hwalk : (expand x.base x.result).IsChain (fun a b => a = b ∨ G.Adj a b),
        (compactPath x.base x.result hne hwalk).IsPath ∧
        (compactPath x.base x.result hne hwalk).support.head? = fromLabels.getLast? ∧
        (compactPath x.base x.result hne hwalk).support.getLast? = toLabels.getLast? ∧
        Meets w queryReportingProgram 0 ((graphQuerySpec w x hne hwalk).withCost
          fun _ _ => 2212 * (compactPath x.base x.result hne hwalk).support.length *
            (Nat.log 2 tree.numNodes + 1) ^ 2) := by
  simpa only [heavyFirst_size] using
    report_tree_query fromRoute.reordered toRoute.reordered (heavyFirst_heavy tree)
      hc.heavyFirst w oldLow oldHigh oldDirection oldOutput maximum

end BuyAtBulkTight.Execution.HeavyTree.Chain
