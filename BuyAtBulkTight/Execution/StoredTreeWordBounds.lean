import BuyAtBulkTight.Execution.StoredTreeGraphReporting

/-!
# Uniform word bounds for the stored-tree query

The word width includes the largest input address, the actual number of physical
occurrences, and the largest graph label. No relation between those input magnitudes
is assumed. These are bounds on the numbers used by the executed Word-RAM program;
they do not assert a separate bit-machine implementation of its arithmetic primitives.
-/

namespace BuyAtBulkTight.Execution.HeavyTree.Chain

open BuyAtBulkTight.Execution.CompactIntervals
open BuyAtBulkTight.Execution.LastOccurrence
open BuyAtBulkTight.Execution.OccurrenceKeys

theorem route_length_le_size {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) : labels.length ≤ tree.numNodes := by
  induction route with
  | here a left right => simp only [List.length_singleton, BinaryTree.numNodes]; omega
  | left route ih => simp only [List.length_cons, BinaryTree.numNodes]; omega
  | right route ih => simp only [List.length_cons, BinaryTree.numNodes]; omega

theorem descriptor_count_le_size {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) : (descriptors tree steps).length ≤ tree.numNodes := by
  have hlight : lightCount tree steps + 1 ≤ labels.length := by
    induction route with
    | here => simp [lightCount]
    | left route ih => simp only [lightCount, List.length_cons]; omega
    | right route ih => simp only [lightCount, List.length_cons]; omega
  rw [descriptors_count route]
  exact hlight.trans (route_length_le_size route)

theorem descriptor_total_le_size {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) : total (descriptors tree steps) ≤ tree.numNodes := by
  rw [← expand_length (layout tree), descriptors_expand route]
  exact route_length_le_size route

def queryWordSize (address nodes maximum : Nat) : Nat :=
  2 * (Nat.log 2 (address + nodes + maximum + 8) + 1)

theorem query_word_capacity (address nodes maximum : Nat) :
    (address + nodes + maximum + 8) ^ 2 < 2 ^ queryWordSize address nodes maximum := by
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : Nat))
    (address + nodes + maximum + 8)
  simp only [Nat.succ_eq_add_one] at hh
  rw [queryWordSize, Nat.mul_comm 2, pow_mul, pow_two]
  nlinarith

theorem query_address_fits {a address nodes maximum : Nat} (ha : a ≤ address) :
    a + 6 * nodes + 8 < 2 ^ queryWordSize address nodes maximum := by
  have hcap := query_word_capacity address nodes maximum
  have hm := Nat.mul_le_mul_right (address + nodes + maximum + 8)
    (show 8 ≤ address + nodes + maximum + 8 by omega)
  rw [pow_two] at hcap
  omega

theorem query_key_fits (address nodes maximum : Nat) :
    (maximum + 1) * (nodes + 1) < 2 ^ queryWordSize address nodes maximum := by
  have hm := Nat.mul_le_mul
    (show maximum + 1 ≤ address + nodes + maximum + 8 by omega)
    (show nodes + 1 ≤ address + nodes + maximum + 8 by omega)
  have hcap := query_word_capacity address nodes maximum
  rw [pow_two] at hcap
  exact hm.trans_lt hcap

/-- All query-dependent counts and the expanded length fit at this explicit logarithmic
word width. The output buffer needs only `N` cells, even with repeated graph labels. -/
theorem stored_query_magnitudes (x : StoredQueryInput) {fromLabels toLabels : List Nat}
    (fromRoute : Route x.tree x.fromSteps fromLabels) (toRoute : Route x.tree x.toSteps toLabels)
    (hlabels : ∀ v ∈ layout x.tree, v ≤ x.maximum) (address : Nat) :
    let w := queryWordSize address x.tree.numNodes x.maximum
    (∀ a ≤ address, a + 6 * x.tree.numNodes + 8 < 2 ^ w) ∧
      (descriptors x.tree x.fromSteps).length + (descriptors x.tree x.toSteps).length < 2 ^ w ∧
      total (descriptors x.tree x.fromSteps) + total (descriptors x.tree x.toSteps) < 2 ^ w ∧
      (x.maximum + 1) * (x.tree.numNodes + 1) < 2 ^ w ∧ 3 < 2 ^ w ∧
      (indexedErase (expand (layout x.tree) x.queryInput.result)).length ≤ x.tree.numNodes ∧
      (∀ v ∈ layout x.tree, v < 2 ^ w) ∧
      (∀ v ∈ sorted (layout x.tree), v < 2 ^ w) := by
  intro w
  dsimp only [w]
  have ha := query_address_fits (nodes := x.tree.numNodes) (maximum := x.maximum)
    (Nat.zero_le address)
  have hk := query_key_fits address x.tree.numNodes x.maximum
  have hf := descriptor_count_le_size fromRoute
  have ht := descriptor_count_le_size toRoute
  have htf := descriptor_total_le_size fromRoute
  have htt := descriptor_total_le_size toRoute
  have hv := x.queryInput.result_valid (descriptors_valid fromRoute) (descriptors_valid toRoute)
  have ho := reported_length_le_base hv
  simp only [StoredQueryInput.queryInput, treeInput, layout_length] at ho
  refine ⟨fun _ hh => query_address_fits hh, by omega, by omega, hk, by omega, ho, ?_, ?_⟩
  · intro v hm
    have hh := hlabels v hm
    have hb := Nat.mul_le_mul_left (x.maximum + 1) (show 1 ≤ x.tree.numNodes + 1 by omega)
    simp only [Nat.mul_one] at hb
    omega
  · intro v hm
    have hb := sorted_keys_bound hlabels v hm
    apply lt_trans ?_ hk
    simpa only [layout_length] using hb

end BuyAtBulkTight.Execution.HeavyTree.Chain
