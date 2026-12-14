import BuyAtBulkTight.Execution.HeavyTreeDescriptors
import BuyAtBulkTight.External.WordRAM.Std.Array

/-!
# Executed size computation and heavy-child selection

Each physical tree node has four cells: its label, two child pointers, and a size
field. The size fields initially contain zero. The procedure recursively computes
the two child sizes, stores their sum plus one, and swaps the pointers exactly when
the right subtree is larger. Its verified postcondition names the same `heavyFirst`
construction used in the descriptor theorem.
-/

namespace BuyAtBulkTight.Execution.HeavyTree

open WordRAM WordRAM.Sep

inductive StoredTree where
  | nil
  | node (address label : Nat) (left right : StoredTree)

namespace StoredTree

def root : StoredTree → Nat
  | .nil => 0
  | .node address _ _ _ => address

def shape : StoredTree → Tree
  | .nil => .nil
  | .node _ label left right => .node label left.shape right.shape

def nodes (tree : StoredTree) : Nat := tree.shape.numNodes

@[simp] theorem nodes_nil : nodes .nil = 0 := rfl
@[simp] theorem nodes_node (address label : Nat) (left right : StoredTree) :
    nodes (.node address label left right) = left.nodes + right.nodes + 1 := rfl

def order : StoredTree → StoredTree
  | .nil => .nil
  | .node address label left right =>
    if left.nodes < right.nodes then .node address label right.order left.order
    else .node address label left.order right.order

@[simp] theorem order_root (tree : StoredTree) : tree.order.root = tree.root := by
  cases tree <;> simp only [order] <;> split_ifs <;> rfl

@[simp] theorem order_nodes (tree : StoredTree) : tree.order.nodes = tree.nodes := by
  induction tree with
  | nil => rfl
  | node address label left right ihl ihr =>
    simp only [order]
    split <;> simp [ihl, ihr, Nat.add_comm]

theorem order_shape (tree : StoredTree) : tree.order.shape = heavyFirst tree.shape := by
  induction tree with
  | nil => rfl
  | node address label left right ihl ihr =>
    simp only [order, shape, heavyFirst, heavyFirst_size]
    split_ifs <;> simp_all [shape, nodes]

/-- The separating conjunction prevents sharing or cycles among physical nodes.
Immutable sequence DAGs are a different representation and are never substituted here. -/
def own (w : Nat) (ready : Bool) : StoredTree → Assn
  | .nil => 1
  | .node address label left right =>
    ⌜0 < address ∧ address + 4 < 2 ^ w⌝ *
      (address ↦ label) * (address + 1 ↦ left.root) * (address + 2 ↦ right.root) *
      (address + 3 ↦ if ready then left.nodes + right.nodes + 1 else 0) *
      own w ready left * own w ready right

@[simp] theorem own_nil (w : Nat) (ready : Bool) : own w ready .nil = 1 := rfl

theorem own_node (w : Nat) (ready : Bool) (address label : Nat) (left right : StoredTree) :
    own w ready (.node address label left right) =
      ⌜0 < address ∧ address + 4 < 2 ^ w⌝ *
      (address ↦ label) * (address + 1 ↦ left.root) * (address + 2 ↦ right.root) *
      (address + 3 ↦ if ready then left.nodes + right.nodes + 1 else 0) *
      own w ready left * own w ready right := rfl

end StoredTree

wram_def arrange (self : Nat) (root) {
  if root == 0 { return 0 }
  left := mem[root + 1]
  right := mem[root + 2]
  nl := self(left)
  nr := self(right)
  count := nl + nr + 1
  mem[root + 3] := count
  if nl < nr {
    mem[root + 1] := right
    mem[root + 2] := left
  }
  return count
}

def arrangeSpec (w : Nat) : Spec StoredTree where
  pre tree args :=
    ⌜args = [tree.root] ∧ tree.nodes < 2 ^ w ∧ 4 < 2 ^ w⌝ * tree.own w false
  post tree args value :=
    ⌜args = [tree.root] ∧ value = tree.nodes⌝ * tree.order.own w true

/-- Actual instructions compute every size and select the largest child in linear time. -/
theorem arrange_meets {w : Nat} {program : Program} {self : Nat}
    (hp : program.procs[self]? = some (arrange self)) :
    Meets w program self ((arrangeSpec w).withCost fun tree _ => 100 * tree.nodes + 10) := by
  refine meets_of_below (fun tree _ => tree.nodes) hp fun N hN => ?_
  sep_enter tree
  cases tree with
  | nil =>
    simp only [StoredTree.root, StoredTree.nodes_nil, StoredTree.own_nil,
      StoredTree.order] at *
    simp only [arrangeSpec, Spec.withCost, Spec.below, StoredTree.order,
      StoredTree.own_nil, StoredTree.root, StoredTree.nodes_nil]
    sep_run
  | node address label left right =>
    have hl : left.nodes < (StoredTree.node address label left right).nodes := by
      simp only [StoredTree.nodes_node]
      omega
    have hr : right.nodes < (StoredTree.node address label left right).nodes := by
      simp only [StoredTree.nodes_node]
      omega
    sep_apply StoredTree.own_node w false address label left right
    simp only [StoredTree.root, StoredTree.nodes_node] at *
    by_cases hcmp : left.nodes < right.nodes
    · simp only [arrangeSpec, Spec.withCost, Spec.below,
        StoredTree.order, if_pos hcmp, StoredTree.own_node,
        StoredTree.order_root, StoredTree.order_nodes, Bool.true_eq_false, ite_true,
        Bool.false_eq_true, ite_false]
      sep_run
    · simp only [arrangeSpec, Spec.withCost, Spec.below,
        StoredTree.order, if_neg hcmp, StoredTree.own_node,
        StoredTree.order_root, StoredTree.order_nodes, Bool.true_eq_false, ite_true,
        Bool.false_eq_true, ite_false]
      sep_run

def arrangeProgram : Program := ⟨[arrange 0]⟩

theorem arrangeProgram_correct (w : Nat) :
    Meets w arrangeProgram 0 ((arrangeSpec w).withCost fun tree _ => 100 * tree.nodes + 10) :=
  arrange_meets (by simp [arrangeProgram])

theorem arrangeProgram_deterministic : arrangeProgram.IsDeterministic := by
  simp [arrangeProgram, Program.IsDeterministic, arrange, Stmt.NoRand]

end BuyAtBulkTight.Execution.HeavyTree
