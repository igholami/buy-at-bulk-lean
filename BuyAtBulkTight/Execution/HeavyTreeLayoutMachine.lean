import BuyAtBulkTight.Execution.HeavyTreeMachine

/-!
# Executed construction of the shared heavy-first array

The layout pass writes exactly one label per physical tree node. The closed
preprocessing program first runs the verified size/child-order pass, then writes
the array used by the interval descriptor construction. Neither pass expands
root-to-vertex paths or immutable sequence DAGs.
-/

namespace BuyAtBulkTight.Execution.HeavyTree

open WordRAM WordRAM.Sep

private theorem split_list (a : Nat) {xs : List Nat} {n : Nat} (hn : n ≤ xs.length) :
    Assn.list a xs = Assn.list a (xs.take n) * Assn.list (a + n) (xs.drop n) := by
  conv_lhs => rw [← List.take_append_drop n xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hn]

wram_def writeLayout (self : Nat) (root, out) {
  if root == 0 { return out }
  label := mem[root]
  left := mem[root + 1]
  right := mem[root + 2]
  mem[out] := label
  middle := self(left, out + 1)
  finish := self(right, middle)
  return finish
}

def writeLayoutSpec (w : Nat) : Spec (StoredTree × List Nat) where
  pre := fun (tree, old) args => ⨆ out,
    ⌜args = [tree.root, out] ∧ old.length = tree.nodes ∧ out + tree.nodes < 2 ^ w ∧
      4 < 2 ^ w⌝ * tree.own w true * Assn.list out old
  post := fun (tree, _) args value => ⨆ out,
    ⌜args = [tree.root, out] ∧ value = out + tree.nodes⌝ *
      tree.own w true * Assn.list out (layout tree.shape)

theorem writeLayout_meets {w : Nat} {program : Program} {self : Nat}
    (hp : program.procs[self]? = some (writeLayout self)) :
    Meets w program self ((writeLayoutSpec w).withCost fun x _ => 80 * x.1.nodes + 10) := by
  refine meets_of_below (fun x _ => x.1.nodes) hp fun N hN => ?_
  sep_enter ⟨tree, old⟩ with hsmall hlen hroom hcap
  cases tree with
  | nil =>
    have he : old = [] := by simpa [StoredTree.nodes, StoredTree.shape] using hlen
    subst old
    simp only [writeLayoutSpec, Spec.withCost, Spec.below, StoredTree.root,
      StoredTree.nodes_nil, StoredTree.own_nil, StoredTree.shape, layout]
    sep_run
  | node address label left right =>
    have hl : left.nodes < (StoredTree.node address label left right).nodes := by
      simp only [StoredTree.nodes_node]
      omega
    have hr : right.nodes < (StoredTree.node address label left right).nodes := by
      simp only [StoredTree.nodes_node]
      omega
    cases old with
    | nil => simp only [List.length_nil, StoredTree.nodes_node] at hlen; omega
    | cons previous rest =>
      have hrestlen : rest.length = left.nodes + right.nodes := by
        simp only [List.length_cons, StoredTree.nodes_node] at hlen
        omega
      have hln : left.shape.numNodes = left.nodes := rfl
      have hrn : right.shape.numNodes = right.nodes := rfl
      sep_apply StoredTree.own_node w true address label left right
      sep_apply Assn.list_cons out previous rest
      sep_apply split_list (out + 1) (xs := rest) (n := left.nodes) (by omega)
      simp only [StoredTree.root, StoredTree.nodes_node] at *
      simp only [writeLayoutSpec, Spec.withCost, Spec.below, StoredTree.own_node,
        StoredTree.root, StoredTree.nodes_node, StoredTree.shape, layout,
        Assn.list_cons, Assn.list_append, layout_length, StoredTree.nodes,
        Nat.add_assoc]
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step from (left, rest.take left.nodes)
      simp only [StoredTree.nodes] at hmiddle
      sep_step from (right, rest.drop left.nodes)
      sep_run
      all_goals
        try simp only [BinaryTree.numNodes, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        omega

wram_def prepareLayout (arranger writer : Nat) (root, out) {
  count := arranger(root)
  finish := writer(root, out)
  return finish
}

def prepareLayoutSpec (w : Nat) : Spec (StoredTree × List Nat) where
  pre := fun (tree, old) args => ⨆ out,
    ⌜args = [tree.root, out] ∧ old.length = tree.nodes ∧ out + tree.nodes < 2 ^ w ∧
      4 < 2 ^ w⌝ * tree.own w false * Assn.list out old
  post := fun (tree, _) args value => ⨆ out,
    ⌜args = [tree.root, out] ∧ value = out + tree.nodes⌝ *
      tree.order.own w true * Assn.list out (layout (heavyFirst tree.shape))

theorem prepareLayout_meets {w : Nat} {program : Program} {proc arranger writer : Nat}
    (hp : program.procs[proc]? = some (prepareLayout arranger writer))
    (ha : program.procs[arranger]? = some (arrange arranger))
    (hw : program.procs[writer]? = some (writeLayout writer)) :
    Meets w program proc ((prepareLayoutSpec w).withCost fun x _ => 180 * x.1.nodes + 40) := by
  have harrange := arrange_meets (w := w) ha
  have hwrite := writeLayout_meets (w := w) hw
  sep_enter ⟨tree, old⟩
  have he := StoredTree.order_shape tree
  have hn := StoredTree.order_nodes tree
  sep_run

def layoutProgram : Program := ⟨[prepareLayout 1 2, arrange 1, writeLayout 2]⟩

theorem layoutProgram_correct (w : Nat) :
    Meets w layoutProgram 0 ((prepareLayoutSpec w).withCost fun x _ => 180 * x.1.nodes + 40) :=
  prepareLayout_meets (arranger := 1) (writer := 2)
    (by simp [layoutProgram]) (by simp [layoutProgram]) (by simp [layoutProgram])

theorem layoutProgram_deterministic : layoutProgram.IsDeterministic := by
  simp [layoutProgram, Program.IsDeterministic, prepareLayout, arrange, writeLayout, Stmt.NoRand]

end BuyAtBulkTight.Execution.HeavyTree
