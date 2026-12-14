import BuyAtBulkTight.Execution.HeavyChainRecords
import BuyAtBulkTight.Execution.HeavyTreeLayoutMachine

/-!
# Linear-time construction of all persistent heavy-chain records

The input is the same physical tree used by the verified heavy-child ordering pass.
The procedure visits each physical node once, writes exactly three descriptor words,
and preserves the input tree. Sharing of preceding-chain pointers does not trigger
any unfolding. The postcondition fixes every record field and thereby serves all
root-to-occurrence queries at once.
-/

namespace BuyAtBulkTight.Execution.HeavyTree.Chain

open BuyAtBulkTight.Execution.CompactIntervals
open WordRAM WordRAM.Sep

/-- The literal three-word records in physical preorder. -/
def words : Tree → Nat → Nat → Nat → Nat → List Nat
  | .nil, _, _, _, _ => []
  | .node _ left right, base, offset, head, previous =>
    [head, offset + 1, previous] ++
      (words left base (offset + 1) head previous ++
        words right base (offset + 1 + left.numNodes) (offset + 1 + left.numNodes)
          (base + 3 * offset))

@[simp] theorem words_length (tree : Tree) (base offset head previous : Nat) :
    (words tree base offset head previous).length = 3 * tree.numNodes := by
  induction tree generalizing offset head previous with
  | nil => rfl
  | node a left right ihl ihr => simp only [words, List.length_append, List.length_cons,
      List.length_nil, ihl, ihr, BinaryTree.numNodes]; omega

/-- The array postcondition establishes the persistent representation for every route.
Only the already stored prefix is needed; no query-specific descriptor list is supplied. -/
theorem words_spells {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) {mem : Nat → Nat} (base offset head previous : Nat)
    (hbase : 0 < base) {prior : List Interval}
    (hprior : Spells mem (base + 3 * offset) previous prior)
    (hat : ListAt mem (base + 3 * offset) (words tree base offset head previous)) :
    Spells mem (base + 3 * (offset + tree.numNodes))
      (base + 3 * position tree steps offset)
      (routeDescriptors tree steps offset head prior) := by
  induction route generalizing offset head previous prior with
  | here a left right =>
    have ht := (listAt_append.mp hat).1
    obtain ⟨hl, hh, hp⟩ : mem (base + 3 * offset) = head ∧
        mem (base + 3 * offset + 1) = offset + 1 ∧
        mem (base + 3 * offset + 2) = previous := by
      simpa [listAt_cons, listAt_singleton, Nat.add_assoc] using ht
    simp only [position, routeDescriptors]
    exact .snoc (by omega) (by simp only [BinaryTree.numNodes]; omega)
      (hprior.root_lt (by omega)) hl hh hp
      (hprior.mono (by simp only [BinaryTree.numNodes]; omega))
  | @left a left right steps labels route ih =>
    have hrest := (listAt_append.mp hat).2
    have hleft := (listAt_append.mp hrest).1
    simp only [List.length_cons, List.length_nil] at hleft
    have hs := ih (offset + 1) head previous (hprior.mono (by omega))
      (by convert hleft using 1 <;> omega)
    exact hs.mono (by simp only [BinaryTree.numNodes]; omega)
  | @right a left right steps labels route ih =>
    have ht := (listAt_append.mp hat).1
    have hrest := (listAt_append.mp hat).2
    have hright := (listAt_append.mp hrest).2
    simp only [List.length_cons, List.length_nil, words_length] at hright
    obtain ⟨hl, hh, hp⟩ : mem (base + 3 * offset) = head ∧
        mem (base + 3 * offset + 1) = offset + 1 ∧
        mem (base + 3 * offset + 2) = previous := by
      simpa [listAt_cons, listAt_singleton, Nat.add_assoc] using ht
    have hc : Spells mem (base + 3 * (offset + 1 + left.numNodes))
        (base + 3 * offset) (prior ++ [⟨head, offset + 1, false⟩]) :=
      .snoc (by omega) (by omega) (hprior.root_lt (by omega)) hl hh hp
        (hprior.mono (by omega))
    have hs := ih (offset + 1 + left.numNodes) (offset + 1 + left.numNodes)
      (base + 3 * offset) hc (by convert hright using 1 <;> omega)
    convert hs using 1 <;> simp only [position, routeDescriptors, BinaryTree.numNodes] <;> omega

theorem words_root_spells {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) {mem : Nat → Nat} (base : Nat) (hbase : 0 < base)
    (hat : ListAt mem base (words tree base 0 0 0)) :
    Spells mem (base + 3 * tree.numNodes) (base + 3 * position tree steps 0)
      (descriptors tree steps) := by
  have hs := words_spells route base 0 0 0 hbase Spells.nil (by simpa using hat)
  simpa only [Nat.zero_add, routeDescriptors_root route] using hs

private theorem split_list (a : Nat) {xs : List Nat} {n : Nat} (hn : n ≤ xs.length) :
    Assn.list a xs = Assn.list a (xs.take n) * Assn.list (a + n) (xs.drop n) := by
  conv_lhs => rw [← List.take_append_drop n xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hn]

private theorem three_cons {xs : List Nat} (hlen : 3 ≤ xs.length) :
    ∃ a b c rest, xs = a :: b :: c :: rest := by
  cases xs with
  | nil => simp at hlen
  | cons a xs =>
    cases xs with
    | nil => simp at hlen
    | cons b xs =>
      cases xs with
      | nil => simp at hlen
      | cons c rest => exact ⟨a, b, c, rest, rfl⟩

wram_def writeRecords (self : Nat) (root, base, offset, head, previous) {
  if root == 0 { return offset }
  left := mem[root + 1]
  right := mem[root + 2]
  address := base + 3 * offset
  mem[address] := head
  mem[address + 1] := offset + 1
  mem[address + 2] := previous
  middle := self(left, base, offset + 1, head, previous)
  finish := self(right, base, middle, middle, address)
  return finish
}

def writeRecordsSpec (w : Nat) : Spec (StoredTree × List Nat) where
  pre := fun (tree, old) args => ⨆ (base : Nat) (offset : Nat) (head : Nat) (previous : Nat),
    ⌜args = [tree.root, base, offset, head, previous] ∧ old.length = 3 * tree.nodes ∧
      base + 3 * (offset + tree.nodes) < 2 ^ w ∧ head ≤ offset ∧ previous < 2 ^ w ∧
      4 < 2 ^ w⌝ * tree.own w true * Assn.list (base + 3 * offset) old
  post := fun (tree, _) args value => ⨆ (base : Nat) (offset : Nat) (head : Nat) (previous : Nat),
    ⌜args = [tree.root, base, offset, head, previous] ∧ value = offset + tree.nodes⌝ *
      tree.own w true * Assn.list (base + 3 * offset) (words tree.shape base offset head previous)

theorem writeRecords_meets {w : Nat} {program : Program} {self : Nat}
    (hp : program.procs[self]? = some (writeRecords self)) :
    Meets w program self ((writeRecordsSpec w).withCost fun x _ => 100 * x.1.nodes + 10) := by
  refine meets_of_below (fun x _ => x.1.nodes) hp fun N hN => ?_
  sep_enter ⟨tree, old⟩ with hsmall hlen hroom hhead hprevious hcap
  cases tree with
  | nil =>
    have he : old = [] := by simpa [StoredTree.nodes, StoredTree.shape] using hlen
    subst old
    simp only [writeRecordsSpec, Spec.withCost, Spec.below, StoredTree.root,
      StoredTree.nodes_nil, StoredTree.own_nil, StoredTree.shape, words]
    sep_run
  | node addr label left right =>
    have hl : left.nodes < (StoredTree.node addr label left right).nodes := by
      simp only [StoredTree.nodes_node]; omega
    have hr : right.nodes < (StoredTree.node addr label left right).nodes := by
      simp only [StoredTree.nodes_node]; omega
    obtain ⟨old0, old1, old2, rest, rfl⟩ := three_cons (show 3 ≤ old.length by
      simp only [StoredTree.nodes_node] at hlen; omega)
    have hrest : rest.length = 3 * left.nodes + 3 * right.nodes := by
      simp only [List.length_cons, StoredTree.nodes_node] at hlen
      omega
    have hln : left.shape.numNodes = left.nodes := rfl
    have hrn : right.shape.numNodes = right.nodes := rfl
    sep_apply StoredTree.own_node w true addr label left right
    sep_apply Assn.list_cons (base + 3 * offset) old0 (old1 :: old2 :: rest)
    sep_apply Assn.list_cons (base + 3 * offset + 1) old1 (old2 :: rest)
    sep_apply Assn.list_cons (base + 3 * offset + 1 + 1) old2 rest
    sep_apply split_list (base + 3 * offset + 1 + 1 + 1)
      (xs := rest) (n := 3 * left.nodes) (by omega)
    simp only [StoredTree.root, StoredTree.nodes_node] at *
    simp only [writeRecordsSpec, Spec.withCost, Spec.below, StoredTree.own_node,
      StoredTree.root, StoredTree.nodes_node, StoredTree.shape, words,
      Assn.list_cons, Assn.list_nil, Assn.list_append, List.length_cons, List.length_nil, words_length,
      StoredTree.nodes, Nat.reduceAdd, Nat.add_assoc]
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step from (left, rest.take (3 * left.nodes))
    simp only [StoredTree.nodes] at hmiddle
    sep_step from (right, rest.drop (3 * left.nodes))
    try simp only [hmiddle, haddress, Nat.add_assoc]
    sep_run
    all_goals
      try simp only [StoredTree.nodes, BinaryTree.numNodes, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
      omega

def constructionProgram : Program := ⟨[writeRecords 0]⟩

theorem constructionProgram_correct (w : Nat) :
    Meets w constructionProgram 0 ((writeRecordsSpec w).withCost
      fun x _ => 100 * x.1.nodes + 10) := writeRecords_meets (by simp [constructionProgram])

theorem constructionProgram_deterministic : constructionProgram.IsDeterministic := by
  simp [constructionProgram, Program.IsDeterministic, writeRecords, Stmt.NoRand]

wram_def prepare (arranger layouter recorder : Nat) (root, labels, records) {
  count := arranger(root)
  finish := layouter(root, labels)
  finish := recorder(root, records, 0, 0, 0)
  return count
}

def prepareSpec (w : Nat) : Spec (StoredTree × List Nat × List Nat) where
  pre := fun (tree, oldLabels, oldRecords) args => ⨆ (labels : Nat) (records : Nat),
    ⌜args = [tree.root, labels, records] ∧ oldLabels.length = tree.nodes ∧
      oldRecords.length = 3 * tree.nodes ∧ labels + tree.nodes < 2 ^ w ∧
      records + 3 * tree.nodes < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      tree.own w false * Assn.list labels oldLabels * Assn.list records oldRecords
  post := fun (tree, _, _) args value => ⨆ (labels : Nat) (records : Nat),
    ⌜args = [tree.root, labels, records] ∧ value = tree.nodes⌝ * tree.order.own w true *
      Assn.list labels (layout (heavyFirst tree.shape)) *
      Assn.list records (words (heavyFirst tree.shape) records 0 0 0)

/-- The actual three-pass producer for both arrays consumed by the query/reporting
layer: heavy-child ordering, label layout, and shared persistent chain records. -/
theorem prepare_meets {w : Nat} {program : Program} {proc arranger layouter recorder : Nat}
    (hp : program.procs[proc]? = some (prepare arranger layouter recorder))
    (ha : program.procs[arranger]? = some (arrange arranger))
    (hl : program.procs[layouter]? = some (writeLayout layouter))
    (hr : program.procs[recorder]? = some (writeRecords recorder)) :
    Meets w program proc ((prepareSpec w).withCost fun x _ => 280 * x.1.nodes + 70) := by
  have horder := arrange_meets (w := w) ha
  have hlayout := writeLayout_meets (w := w) hl
  have hrecords := writeRecords_meets (w := w) hr
  sep_enter ⟨tree, oldLabels, oldRecords⟩
  have hn := StoredTree.order_nodes tree
  have hs := StoredTree.order_shape tree
  sep_step from tree
  sep_step from (tree.order, oldLabels)
  sep_step from (tree.order, oldRecords)
  sep_run

def preparationProgram : Program :=
  ⟨[prepare 1 2 3, arrange 1, writeLayout 2, writeRecords 3]⟩

theorem preparationProgram_correct (w : Nat) :
    Meets w preparationProgram 0 ((prepareSpec w).withCost fun x _ => 280 * x.1.nodes + 70) :=
  prepare_meets (arranger := 1) (layouter := 2) (recorder := 3)
    (by simp [preparationProgram]) (by simp [preparationProgram])
    (by simp [preparationProgram]) (by simp [preparationProgram])

theorem preparationProgram_deterministic : preparationProgram.IsDeterministic := by
  simp [preparationProgram, Program.IsDeterministic, prepare, arrange, writeLayout,
    writeRecords, Stmt.NoRand]

end BuyAtBulkTight.Execution.HeavyTree.Chain
