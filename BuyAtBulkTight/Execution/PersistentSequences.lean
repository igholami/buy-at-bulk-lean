import BuyAtBulkTight.External.WordRAM.Memory
import Mathlib.Data.List.Nodup

/-!
# Immutable sequences for compact path witnesses

A node occupies three words. Tag zero stores one label; tag one stores two pointers to
earlier nodes. Appending a node changes no older word. A saved root therefore continues
to name exactly the same sequence after any number of appends. Both orientations are
represented by a pair of roots, and concatenation creates just two new nodes.

This file proves the representation facts. `SequenceReporter` gives actual WordRAM
instructions and their executed cost; neither file asserts a dynamic-tree amortized bound.
-/

namespace BuyAtBulkTight.Execution.PersistentSequence

open WordRAM

/-- The finite unfolding of a backward-pointer sequence DAG. `limit` bounds its heap. -/
inductive Spells (mem : Nat → Nat) (limit : Nat) : Nat → List Nat → Prop
  | leaf {p v : Nat} (room : p + 2 < limit)
      (tag : mem p = 0) (label : mem (p + 1) = v) : Spells mem limit p [v]
  | join {p l r : Nat} {xs ys : List Nat} (room : p + 2 < limit)
      (tag : mem p = 1) (left : mem (p + 1) = l) (right : mem (p + 2) = r)
      (left_earlier : l < p) (right_earlier : r < p)
      (left_spells : Spells mem limit l xs) (right_spells : Spells mem limit r ys) :
      Spells mem limit p (xs ++ ys)

theorem Spells.root_room {mem : Nat → Nat} {limit p : Nat} {xs : List Nat}
    (h : Spells mem limit p xs) : p + 2 < limit := by
  cases h <;> assumption

theorem Spells.nonempty {mem : Nat → Nat} {limit p : Nat} {xs : List Nat}
    (h : Spells mem limit p xs) : xs ≠ [] := by
  induction h with
  | leaf => simp
  | join _ _ _ _ _ _ _ _ ih _ =>
      intro he
      exact ih (List.append_eq_nil_iff.mp he).1

theorem Spells.length_pos {mem : Nat → Nat} {limit p : Nat} {xs : List Nat}
    (h : Spells mem limit p xs) : 0 < xs.length := List.length_pos_iff.mpr h.nonempty

/-- An immutable prefix suffices to preserve every saved root, including shared subtrees. -/
theorem Spells.congr {mem mem' : Nat → Nat} {limit p : Nat} {xs : List Nat}
    (h : Spells mem limit p xs) (heq : ∀ k < limit, mem' k = mem k) :
    Spells mem' limit p xs := by
  induction h with
  | leaf room tag label =>
      exact .leaf room (by rw [heq _ (by omega)]; exact tag)
        (by rw [heq _ (by omega)]; exact label)
  | join room tag left right le re hl hr ihl ihr =>
      exact .join room (by rw [heq _ (by omega)]; exact tag)
        (by rw [heq _ (by omega)]; exact left)
        (by rw [heq _ (by omega)]; exact right) le re ihl ihr

theorem Spells.mono {mem : Nat → Nat} {limit limit' p : Nat} {xs : List Nat}
    (h : Spells mem limit p xs) (hle : limit ≤ limit') : Spells mem limit' p xs := by
  induction h with
  | leaf room tag label => exact .leaf (by omega) tag label
  | join room tag left right le re hl hr ihl ihr =>
      exact .join (by omega) tag left right le re ihl ihr

/-- The actual three stores used to allocate a node. -/
def putNode (mem : Nat → Nat) (p tag a b : Nat) : Nat → Nat :=
  Function.update (Function.update (Function.update mem p tag) (p + 1) a) (p + 2) b

@[simp] theorem putNode_tag (mem : Nat → Nat) (p tag a b : Nat) :
    putNode mem p tag a b p = tag := by simp [putNode]

@[simp] theorem putNode_first (mem : Nat → Nat) (p tag a b : Nat) :
    putNode mem p tag a b (p + 1) = a := by simp [putNode]

@[simp] theorem putNode_second (mem : Nat → Nat) (p tag a b : Nat) :
    putNode mem p tag a b (p + 2) = b := by simp [putNode]

theorem putNode_frame (mem : Nat → Nat) (p tag a b k : Nat)
    (hk : k < p ∨ p + 3 ≤ k) : putNode mem p tag a b k = mem k := by
  simp only [putNode]
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

/-- An allocation at the heap frontier preserves every previously saved sequence. -/
theorem Spells.append_node {mem : Nat → Nat} {limit p tag a b : Nat} {xs : List Nat}
    (h : Spells mem limit p xs) :
    Spells (putNode mem limit tag a b) (limit + 3) p xs :=
  (h.congr fun k hk => putNode_frame _ _ _ _ _ _ (Or.inl hk)).mono (by omega)

theorem spells_new_leaf (mem : Nat → Nat) (limit v : Nat) :
    Spells (putNode mem limit 0 v 0) (limit + 3) limit [v] :=
  .leaf (by omega) (by simp) (by simp)

theorem spells_new_join {mem : Nat → Nat} {limit l r : Nat} {xs ys : List Nat}
    (hl : Spells mem limit l xs) (hr : Spells mem limit r ys) :
    Spells (putNode mem limit 1 l r) (limit + 3) limit (xs ++ ys) := by
  have hle := hl.root_room
  have hre := hr.root_room
  exact .join (by omega) (by simp) (by simp) (by simp) (by omega) (by omega)
    hl.append_node hr.append_node

/-- A sequence together with a saved root for its reverse. -/
structure Ref where
  forward : Nat
  backward : Nat
  deriving DecidableEq, Repr

def Represents (mem : Nat → Nat) (limit : Nat) (ref : Ref) (xs : List Nat) : Prop :=
  Spells mem limit ref.forward xs ∧ Spells mem limit ref.backward xs.reverse

theorem Represents.append_node {mem : Nat → Nat} {limit tag a b : Nat}
    {ref : Ref} {xs : List Nat} (h : Represents mem limit ref xs) :
    Represents (putNode mem limit tag a b) (limit + 3) ref xs :=
  ⟨h.1.append_node, h.2.append_node⟩

theorem Represents.reverse {mem : Nat → Nat} {limit : Nat} {ref : Ref} {xs : List Nat}
    (h : Represents mem limit ref xs) :
    Represents mem limit ⟨ref.backward, ref.forward⟩ xs.reverse := by
  exact ⟨h.2, by simpa using h.1⟩

/-- Allocating the forward and backward concatenations takes six new cells. -/
def appendPair (mem : Nat → Nat) (limit : Nat) (left right : Ref) : Nat → Nat :=
  putNode (putNode mem limit 1 left.forward right.forward)
    (limit + 3) 1 right.backward left.backward

theorem represents_appendPair {mem : Nat → Nat} {limit : Nat} {left right : Ref}
    {xs ys : List Nat} (hl : Represents mem limit left xs)
    (hr : Represents mem limit right ys) :
    Represents (appendPair mem limit left right) (limit + 6)
      ⟨limit, limit + 3⟩ (xs ++ ys) := by
  constructor
  · simpa [appendPair, Nat.add_assoc] using (spells_new_join hl.1 hr.1).append_node
      (tag := 1) (a := right.backward) (b := left.backward)
  · simpa [appendPair, List.reverse_append, Nat.add_assoc] using
      spells_new_join (hr.2.append_node (tag := 1) (a := left.forward) (b := right.forward))
        (hl.2.append_node (tag := 1) (a := left.forward) (b := right.forward))

theorem appendPair_frame (mem : Nat → Nat) (limit : Nat) (left right : Ref) (k : Nat)
    (hk : k < limit ∨ limit + 6 ≤ k) : appendPair mem limit left right k = mem k := by
  unfold appendPair
  rw [putNode_frame _ _ _ _ _ _ (by omega), putNode_frame _ _ _ _ _ _ (by omega)]

/-- A later paired append preserves old roots in either orientation. -/
theorem Represents.append_pair {mem : Nat → Nat} {limit : Nat} {ref left right : Ref}
    {xs : List Nat} (h : Represents mem limit ref xs) :
    Represents (appendPair mem limit left right) (limit + 6) ref xs := by
  simpa [appendPair, Nat.add_assoc] using
    (h.append_node (tag := 1) (a := left.forward) (b := right.forward)).append_node
      (tag := 1) (a := right.backward) (b := left.backward)

end BuyAtBulkTight.Execution.PersistentSequence
