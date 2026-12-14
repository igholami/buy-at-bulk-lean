import BuyAtBulkTight.Execution.IntervalTransport
import Mathlib.Data.Tree.Basic
import Mathlib.Data.Nat.Log

/-!
# Descriptors computed from a heavy-first physical tree layout

The tree nodes here are physical occurrences; different nodes may carry the same graph
label. The heaviest child is computed from the two subtree sizes, and the layout stores
each physical node exactly once. A right-child transition is therefore light, with its
doubling inequality proved from those actual sizes.

This file proves the structural decomposition used by the compact reporter. The
machine implementation of forest preprocessing, and its connection to the expanded
merge forest, are separate refinements; the recursive specifications below do not
constitute a preprocessing-time claim.
-/

namespace BuyAtBulkTight.Execution.HeavyTree

open BuyAtBulkTight.Execution.CompactIntervals

abbrev Tree := BinaryTree Nat

inductive Heavy : Tree → Prop
  | nil : Heavy .nil
  | node {a : Nat} {left right : Tree} (hsize : right.numNodes ≤ left.numNodes)
      (hleft : Heavy left) (hright : Heavy right) : Heavy (.node a left right)

/-- Compute the heavy child, preserving both physical subtrees and all their labels. -/
def heavyFirst : Tree → Tree
  | .nil => .nil
  | .node a left right =>
    let l := heavyFirst left
    let r := heavyFirst right
    if l.numNodes < r.numNodes then .node a r l else .node a l r

@[simp] theorem heavyFirst_size (tree : Tree) : (heavyFirst tree).numNodes = tree.numNodes := by
  induction tree with
  | nil => rfl
  | node a left right ihl ihr =>
    simp only [heavyFirst]
    split <;> simp [ihl, ihr, Nat.add_comm]

theorem heavyFirst_heavy (tree : Tree) : Heavy (heavyFirst tree) := by
  induction tree with
  | nil => exact .nil
  | node a left right ihl ihr =>
    simp only [heavyFirst]
    split
    · exact .node (by omega) ihr ihl
    · exact .node (by omega) ihl ihr

/-- Heavy-first preorder: one array entry per physical forest vertex. -/
def layout : Tree → List Nat
  | .nil => []
  | .node a left right => a :: (layout left ++ layout right)

@[simp] theorem layout_length (tree : Tree) : (layout tree).length = tree.numNodes := by
  induction tree <;> simp_all [layout, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem heavyFirst_layout_perm (tree : Tree) : (layout (heavyFirst tree)).Perm (layout tree) := by
  induction tree with
  | nil => exact .refl []
  | node a left right ihl ihr =>
    simp only [heavyFirst]
    split
    · exact List.Perm.cons a ((ihr.append ihl).trans (List.perm_append_comm))
    · exact List.Perm.cons a (ihl.append ihr)

/-- An actual root-to-occurrence route. A Boolean step chooses a physical child. -/
inductive Route : Tree → List Bool → List Nat → Prop
  | here (a : Nat) (left right : Tree) : Route (.node a left right) [] [a]
  | left {a : Nat} {left right : Tree} {steps : List Bool} {labels : List Nat}
      (route : Route left steps labels) : Route (.node a left right) (false :: steps) (a :: labels)
  | right {a : Nat} {left right : Tree} {steps : List Bool} {labels : List Nat}
      (route : Route right steps labels) : Route (.node a left right) (true :: steps) (a :: labels)

theorem Route.nonempty {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) : labels ≠ [] := by cases route <;> simp

def lightCount : Tree → List Bool → Nat
  | .nil, _ => 0
  | .node _ _ _, [] => 0
  | .node _ left _, false :: steps => lightCount left steps
  | .node _ _ right, true :: steps => lightCount right steps + 1

/-- Every counted transition doubles the containing physical subtree. This follows
from the computed heavy-child comparison, without assuming a logarithmic path bound. -/
theorem lightCount_power {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) (heavy : Heavy tree) :
    2 ^ lightCount tree steps ≤ tree.numNodes := by
  induction route with
  | here a left right => simp [lightCount]
  | @left a left right steps labels route ih =>
    cases heavy with
    | node hsize hleft hright =>
      have hh := ih hleft
      simp only [lightCount, BinaryTree.numNodes]
      omega
  | @right a left right steps labels route ih =>
    cases heavy with
    | node hsize hleft hright =>
      have hh := ih hright
      simp only [lightCount, pow_succ, BinaryTree.numNodes]
      omega

theorem lightCount_log {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) (heavy : Heavy tree) :
    lightCount tree steps ≤ Nat.log 2 tree.numNodes :=
  Nat.le_log_of_pow_le (by decide) (lightCount_power route heavy)

/-- Extend the initial forward descriptor across the parent's adjacent heavy edge. -/
def prependHeavy : List Interval → List Interval
  | [] => [⟨0, 1, false⟩]
  | d :: ds => ⟨0, d.high + 1, false⟩ :: ds.map (Interval.shift 1)

/-- Concrete interval descriptors in the heavy-first preorder array. -/
def descriptors : Tree → List Bool → List Interval
  | .nil, _ => []
  | .node _ _ _, [] => [⟨0, 1, false⟩]
  | .node _ left _, false :: steps => prependHeavy (descriptors left steps)
  | .node _ left right, true :: steps =>
    ⟨0, 1, false⟩ :: (descriptors right steps).map (Interval.shift (left.numNodes + 1))

theorem descriptors_nonempty {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) : descriptors tree steps ≠ [] := by
  cases route with
  | here => simp [descriptors]
  | @left a left right steps labels route =>
    cases h : descriptors left steps <;> simp [descriptors, prependHeavy, h]
  | right => simp [descriptors]

theorem descriptors_count {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) :
    (descriptors tree steps).length = lightCount tree steps + 1 := by
  induction route with
  | here => simp [descriptors, lightCount]
  | @left a left right steps labels route ih =>
    have hn := descriptors_nonempty route
    cases hh : descriptors left steps with
    | nil => exact False.elim (hn hh)
    | cons d ds => simp_all [descriptors, prependHeavy, lightCount]
  | right route ih => simp [descriptors, lightCount, ih, Nat.add_comm]

theorem descriptors_count_log {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) (heavy : Heavy tree) :
    (descriptors tree steps).length ≤ Nat.log 2 tree.numNodes + 1 := by
  rw [descriptors_count route]
  exact Nat.add_le_add_right (lightCount_log route heavy) 1

/-- Every computed descriptor is a valid interval of the one shared array, and their
literal expansion is the same physical root-to-occurrence route. -/
theorem descriptors_spec {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) :
    ∃ high rest, descriptors tree steps = ⟨0, high, false⟩ :: rest ∧ 0 < high ∧
      (∀ d ∈ descriptors tree steps, d.Valid (layout tree)) ∧
      expand (layout tree) (descriptors tree steps) = labels := by
  induction route with
  | here a left right =>
    refine ⟨1, [], rfl, by omega, ?_, ?_⟩
    · intro d hd
      simp only [descriptors, List.mem_singleton] at hd
      subst d
      simp [Interval.Valid, layout]
    · simp [descriptors, layout]
  | @left a left right steps labels route ih =>
    obtain ⟨high, rest, heq, hpos, hvalid, hspell⟩ := ih
    have hhead := hvalid ⟨0, high, false⟩ (by simp [heq])
    have hhigh : high ≤ (layout left).length := hhead.2
    have hrest : ∀ d ∈ rest, d.Valid (layout left) :=
      fun d hd => hvalid d (by simp [heq, hd])
    have hout : descriptors (.node a left right) (false :: steps) =
        ⟨0, high + 1, false⟩ :: rest.map (Interval.shift 1) := by
      simp [descriptors, heq, prependHeavy]
    refine ⟨high + 1, rest.map (Interval.shift 1), hout, by omega, ?_, ?_⟩
    · intro d hd
      rw [hout] at hd
      rcases List.mem_cons.mp hd with rfl | hd
      · simp only [Interval.Valid, layout, List.length_cons, List.length_append]
        omega
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
        simpa only [List.length_singleton, List.singleton_append, List.cons_append,
          List.nil_append, layout]
          using Interval.shift_valid (hrest e he) [a] (layout right)
    · rw [hout, expand_cons]
      change view (a :: (layout left ++ layout right)) _ ++
        expand (a :: (layout left ++ layout right)) _ = _
      rw [view_prefix_cons a (layout left) (layout right) hhigh]
      have ht := expand_shift hrest [a] (layout right)
      simp only [List.length_singleton, List.singleton_append, List.cons_append,
        List.nil_append] at ht
      rw [ht]
      simpa only [heq, expand_cons, List.cons_append] using congrArg (List.cons a) hspell
  | @right a left right steps labels route ih =>
    obtain ⟨high, rest, heq, hpos, hvalid, hspell⟩ := ih
    refine ⟨1, (descriptors right steps).map (Interval.shift (left.numNodes + 1)),
      rfl, by omega, ?_, ?_⟩
    · intro d hd
      simp only [descriptors, List.mem_cons] at hd
      rcases hd with rfl | hd
      · simp [Interval.Valid, layout]
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
        simpa only [List.length_cons, layout_length, List.append_nil, List.cons_append, layout]
          using Interval.shift_valid (hvalid e he) (a :: layout left) []
    · simp only [descriptors, expand_cons, layout, view_root, List.singleton_append]
      have ht := expand_shift hvalid (a :: layout left) []
      simp only [List.length_cons, layout_length, List.append_nil, List.cons_append] at ht
      rw [ht, hspell]

theorem descriptors_valid {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) :
    ∀ d ∈ descriptors tree steps, d.Valid (layout tree) :=
  (descriptors_spec route).choose_spec.choose_spec.2.2.1

theorem descriptors_expand {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) :
    expand (layout tree) (descriptors tree steps) = labels :=
  (descriptors_spec route).choose_spec.choose_spec.2.2.2

end BuyAtBulkTight.Execution.HeavyTree
