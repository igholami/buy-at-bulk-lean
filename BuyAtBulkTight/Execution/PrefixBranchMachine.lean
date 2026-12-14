import BuyAtBulkTight.Execution.HeavyTreeMachine
import BuyAtBulkTight.Execution.HeavyTreeGraphReporting

/-!
# Executed physical copies of input prefixes

The constructor reads one explicit label list and allocates a private physical chain
with four words per copied vertex. The separating tree assertion is the input expected
by the verified heavy-child preprocessing program. No expanded route is assumed, and
the copied chain has exactly the input prefix's vertex count and label order.
-/

namespace BuyAtBulkTight.Execution.PrefixBranch

open BuyAtBulkTight.Execution.HeavyTree
open WordRAM WordRAM.Sep

def chain : List Nat → Nat → StoredTree
  | [], _ => .nil
  | label :: rest, base => .node (base + 4 * rest.length) label (chain rest base) .nil

@[simp] theorem chain_nodes (labels : List Nat) (base : Nat) :
    (chain labels base).nodes = labels.length := by
  induction labels with
  | nil => rfl
  | cons label rest ih => simp [chain, ih]

@[simp] theorem chain_layout (labels : List Nat) (base : Nat) :
    layout (chain labels base).shape = labels := by
  induction labels with
  | nil => rfl
  | cons label rest ih => simp [chain, StoredTree.shape, layout, ih]

theorem chain_compatible {R : Nat → Nat → Prop} {labels : List Nat}
    (hlabels : labels.IsChain R) (base : Nat) : Compatible R (chain labels base).shape := by
  induction labels with
  | nil => trivial
  | cons label rest ih =>
    have ht := hlabels.tail
    refine ⟨ih ht, trivial, ?_, trivial⟩
    cases rest with
    | nil => trivial
    | cons next rest => exact (List.isChain_cons_cons.mp hlabels).1

private theorem split_list (a : Nat) {xs : List Nat} {n : Nat} (hn : n ≤ xs.length) :
    Assn.list a xs = Assn.list a (xs.take n) * Assn.list (a + n) (xs.drop n) := by
  conv_lhs => rw [← List.take_append_drop n xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hn]

private theorem four_words {xs : List Nat} (hlen : xs.length = 4) :
    ∃ a b c d, xs = [a, b, c, d] := by
  cases xs with
  | nil => simp at hlen
  | cons a xs =>
    cases xs with
    | nil => simp at hlen
    | cons b xs =>
      cases xs with
      | nil => simp at hlen
      | cons c xs =>
        cases xs with
        | nil => simp at hlen
        | cons d xs =>
          have hx : xs = [] := by simpa using hlen
          exact ⟨a, b, c, d, by rw [hx]⟩

wram_def buildChain (self : Nat) (source, count, base) {
  if count == 0 { return 0 }
  address := base + 4 * (count - 1)
  child := self(source + 1, count - 1, base)
  label := mem[source]
  mem[address] := label
  mem[address + 1] := child
  mem[address + 2] := 0
  mem[address + 3] := 0
  return address
}

def chainSpec (w : Nat) : Spec (List Nat × List Nat) where
  pre := fun (labels, old) args => ⨆ (source : Nat) (base : Nat),
    ⌜args = [source, labels.length, base] ∧ old.length = 4 * labels.length ∧
      0 < base ∧ source + labels.length < 2 ^ w ∧ base + old.length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list source labels * Assn.list base old
  post := fun (labels, _) args value => ⨆ (source : Nat) (base : Nat),
    ⌜args = [source, labels.length, base] ∧ value = (chain labels base).root⌝ *
      Assn.list source labels * (chain labels base).own w false

theorem buildChain_meets {w : Nat} {program : Program} {self : Nat}
    (hp : program.procs[self]? = some (buildChain self)) :
    Meets w program self ((chainSpec w).withCost fun x _ => 100 * x.1.length + 10) := by
  refine meets_of_below (fun x _ => x.1.length) hp fun N hN => ?_
  sep_enter ⟨labels, old⟩ with hsmall hlen hbase hsource hroom hcap
  cases labels with
  | nil =>
    have he : old = [] := by simpa using hlen
    subst old
    simp only [chainSpec, Spec.withCost, Spec.below, chain, StoredTree.root,
      StoredTree.own_nil, List.length_nil, Assn.list_nil]
    sep_run
  | cons label rest =>
    have hrest : rest.length < (label :: rest).length := by simp
    have hdrop : (old.drop (4 * rest.length)).length = 4 := by
      simp only [List.length_drop, List.length_cons] at *
      omega
    obtain ⟨v₀, v₁, v₂, v₃, hfour⟩ := four_words hdrop
    sep_apply Assn.list_cons source label rest
    sep_apply split_list base (xs := old) (n := 4 * rest.length) (by
      simp only [List.length_cons] at hlen; omega)
    rw [hfour]
    simp only [chainSpec, Spec.withCost, Spec.below, chain, StoredTree.root,
      StoredTree.own_node, StoredTree.own_nil, Assn.list_cons, Assn.list_nil,
      List.length_cons, List.length_nil, Bool.false_eq_true, ite_false, Nat.add_assoc]
    sep_step
    sep_step
    sep_step
    sep_step from (rest, old.take (4 * rest.length))
    simp only [StoredTree.root] at hchild
    sep_run

def chainProgram : Program := ⟨[buildChain 0]⟩

theorem chainProgram_correct (w : Nat) :
    Meets w chainProgram 0 ((chainSpec w).withCost fun x _ => 100 * x.1.length + 10) :=
  buildChain_meets (by simp [chainProgram])

theorem chainProgram_deterministic : chainProgram.IsDeterministic := by
  simp [chainProgram, Program.IsDeterministic, buildChain, Stmt.NoRand]

end BuyAtBulkTight.Execution.PrefixBranch
