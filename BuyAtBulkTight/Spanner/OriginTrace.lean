import BuyAtBulkTight.Spanner.Coalescence
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

set_option autoImplicit false

/-!
# Explicit traces of changes of origin

Each trace entry identifies an actual internal-node occurrence of the merge
tree and the arriving child containing the initial packet. Its snapshot is
computed from that node's children, so masses, winner, and restart decision
are the same data used by the cumulative accounting theorem.

The final interface composes actual graph walks realizing the entries. Any
extra links, such as layer exits, are counted separately from origin changes.
No existence of such graph walks is asserted by this accounting interface.
-/

namespace BuyAtBulkTight.Spanner

open scoped BigOperators

/-- Data computed at a particular merge-tree node. -/
structure MeetingSnapshot where
  arity : ℕ
  masses : Fin (arity + 1) → ℝ
  free : Bool

namespace MergeTree

/-- Internal-node occurrences, distinguished even for identical subtrees. -/
def Node : MergeTree → Type
  | .leaf _ => PEmpty
  | .merge _ children _ => PUnit ⊕ ((i : _) × Node (children i))

noncomputable def snapshot : (T : MergeTree) → T.Node → MeetingSnapshot
  | .leaf _, node => nomatch node
  | .merge n children free, .inl _ => ⟨n, fun i => (children i).mass, free⟩
  | .merge _ children _, .inr ⟨i, node⟩ => snapshot (children i) node

/-- An entry identifies the meeting and the child packet carrying the leaf. -/
def Entry (T : MergeTree) := (node : T.Node) × Fin ((T.snapshot node).arity + 1)

namespace Entry
variable {T : MergeTree}

noncomputable def beforeMass (entry : T.Entry) : ℝ :=
  (T.snapshot entry.1).masses entry.2

noncomputable def afterMass (entry : T.Entry) : ℝ :=
  Meeting.total (T.snapshot entry.1).masses

noncomputable def charge (threshold : ℝ) (entry : T.Entry) : ℕ :=
  Meeting.branchCharge threshold (T.snapshot entry.1).free (T.snapshot entry.1).masses entry.2

/-- A two-link allowance for a free layer-boundary coalescence. -/
noncomputable def freeExtra (entry : T.Entry) : ℕ :=
  if (T.snapshot entry.1).free then 2 else 0

end Entry

def liftEntry (n : ℕ) (children : Fin (n + 1) → MergeTree) (free : Bool)
    (i : Fin (n + 1)) (entry : (children i).Entry) : (merge n children free).Entry :=
  ⟨Sum.inr ⟨i, entry.1⟩, entry.2⟩

def rootEntry (n : ℕ) (children : Fin (n + 1) → MergeTree) (free : Bool)
    (i : Fin (n + 1)) : (merge n children free).Entry :=
  ⟨Sum.inl PUnit.unit, i⟩

@[simp] theorem beforeMass_liftEntry (n : ℕ) (children : Fin (n + 1) → MergeTree)
    (free : Bool) (i : Fin (n + 1)) (entry : (children i).Entry) :
    (liftEntry n children free i entry).beforeMass = entry.beforeMass := rfl

@[simp] theorem afterMass_liftEntry (n : ℕ) (children : Fin (n + 1) → MergeTree)
    (free : Bool) (i : Fin (n + 1)) (entry : (children i).Entry) :
    (liftEntry n children free i entry).afterMass = entry.afterMass := rfl

@[simp] theorem charge_liftEntry (threshold : ℝ) (n : ℕ)
    (children : Fin (n + 1) → MergeTree) (free : Bool) (i : Fin (n + 1))
    (entry : (children i).Entry) :
    (liftEntry n children free i entry).charge threshold = entry.charge threshold := rfl

@[simp] theorem beforeMass_rootEntry (n : ℕ) (children : Fin (n + 1) → MergeTree)
    (free : Bool) (i : Fin (n + 1)) :
    (rootEntry n children free i).beforeMass = (children i).mass := rfl

@[simp] theorem afterMass_rootEntry (n : ℕ) (children : Fin (n + 1) → MergeTree)
    (free : Bool) (i : Fin (n + 1)) :
    (rootEntry n children free i).afterMass = (merge n children free).mass := rfl

@[simp] theorem charge_rootEntry (threshold : ℝ) (n : ℕ)
    (children : Fin (n + 1) → MergeTree) (free : Bool) (i : Fin (n + 1)) :
    (rootEntry n children free i).charge threshold =
      Meeting.branchCharge threshold free (fun j => (children j).mass) i := rfl

@[simp] theorem freeExtra_liftEntry (n : ℕ) (children : Fin (n + 1) → MergeTree)
    (free : Bool) (i : Fin (n + 1)) (entry : (children i).Entry) :
    (liftEntry n children free i entry).freeExtra = entry.freeExtra := rfl

@[simp] theorem freeExtra_rootEntry (n : ℕ) (children : Fin (n + 1) → MergeTree)
    (free : Bool) (i : Fin (n + 1)) :
    (rootEntry n children free i).freeExtra = if free then 2 else 0 := rfl

/-- Chronological meetings from an initial packet to the final merged packet. -/
noncomputable def originTrace : (T : MergeTree) → T.Leaf → List T.Entry
  | .leaf _, _ => []
  | .merge n children free, ⟨i, terminal⟩ =>
      (originTrace (children i) terminal).map (liftEntry n children free i) ++
        [rootEntry n children free i]

/-- Trace charges are exactly the counter in the cumulative mass theorem. -/
theorem originTrace_charge_sum (threshold : ℝ) (T : MergeTree) (terminal : T.Leaf) :
    ((T.originTrace terminal).map fun entry => entry.charge threshold).sum =
      T.originHops threshold terminal := by
  induction T with
  | leaf s => simp [originTrace, originHops]
  | merge n children free ih =>
      rcases terminal with ⟨i, terminal⟩
      simp only [originTrace, List.map_append, List.map_map, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Function.comp_def,
        charge_liftEntry, charge_rootEntry, originHops]
      rw [ih i terminal]

theorem originTrace_freeExtra_sum (T : MergeTree) (terminal : T.Leaf) :
    ((T.originTrace terminal).map Entry.freeExtra).sum = 2 * T.freeCount terminal := by
  induction T with
  | leaf s => simp [originTrace, freeCount]
  | merge n children free ih =>
      rcases terminal with ⟨i, terminal⟩
      simp only [originTrace, List.map_append, List.map_map, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Function.comp_def,
        freeExtra_liftEntry, freeExtra_rootEntry, freeCount]
      rw [ih i terminal, Nat.mul_add]
      cases free <;> simp

/-- The mass after one event is passed unchanged into the following event. -/
def MassChain {T : MergeTree} : ℝ → List T.Entry → ℝ → Prop
  | start, [], finish => start = finish
  | start, entry :: rest, finish =>
      start = entry.beforeMass ∧ MassChain entry.afterMass rest finish

theorem massChain_append {T : MergeTree} {first second : List T.Entry}
    {start middle finish : ℝ} (left : MassChain start first middle)
    (right : MassChain middle second finish) : MassChain start (first ++ second) finish := by
  induction first generalizing start with
  | nil => exact left ▸ right
  | cons entry rest ih =>
      exact ⟨left.1, ih left.2⟩

theorem massChain_liftEntry (n : ℕ) (children : Fin (n + 1) → MergeTree) (free : Bool)
    (i : Fin (n + 1)) (entries : List (children i).Entry) (start finish : ℝ) :
    MassChain start (entries.map (liftEntry n children free i)) finish ↔
      MassChain start entries finish := by
  induction entries generalizing start with
  | nil => rfl
  | cons entry rest ih =>
      simp only [List.map_cons, MassChain, beforeMass_liftEntry, afterMass_liftEntry, ih]

/-- In particular, layer transitions never reset the traveling mass. -/
theorem originTrace_massChain (T : MergeTree) (terminal : T.Leaf) :
    MassChain (T.initialMass terminal) (T.originTrace terminal) T.mass := by
  induction T with
  | leaf s => rfl
  | merge n children free ih =>
      rcases terminal with ⟨i, terminal⟩
      have child := (massChain_liftEntry n children free i
        ((children i).originTrace terminal) ((children i).initialMass terminal)
        (children i).mass).2 (ih i terminal)
      exact massChain_append child (by simp [MassChain])

theorem snapshot_positive (T : MergeTree) (positive : T.Positive) (node : T.Node)
    (i : Fin ((T.snapshot node).arity + 1)) : 0 < (T.snapshot node).masses i := by
  induction T with
  | leaf s => exact PEmpty.elim node
  | merge n children free ih =>
      cases node with
      | inl root => exact mass_pos (children i) (positive i)
      | inr descendant =>
          rcases descendant with ⟨j, node⟩
          exact ih j (positive j) node i

universe u

/-- Actual graph walks realizing the chronological entries. The `extra`
counter allows layer exits to be charged in addition to origin changes. -/
inductive TraceRealization {V : Type u} (G : SimpleGraph V) (T : MergeTree)
    (threshold : ℝ) (extra : T.Entry → ℕ) : List T.Entry → V → V → Type u
  | nil (v : V) : TraceRealization G T threshold extra [] v v
  | cons {u v w : V} (entry : T.Entry) (rest : List T.Entry)
      (segment : G.Walk u v)
      (length_bound : segment.length ≤ entry.charge threshold + extra entry)
      (tail : TraceRealization G T threshold extra rest v w) :
      TraceRealization G T threshold extra (entry :: rest) u w

namespace TraceRealization

variable {V : Type u} {G : SimpleGraph V} {T : MergeTree} {threshold : ℝ}
  {extra : T.Entry → ℕ} {entries : List T.Entry} {u v : V}

def toWalk : {entries : List T.Entry} → {a b : V} →
    TraceRealization G T threshold extra entries a b → G.Walk a b
  | _, _, _, .nil _ => .nil
  | _, _, _, .cons _ _ segment _ tail => segment.append (toWalk tail)

theorem length_le (realization : TraceRealization G T threshold extra entries u v) :
    realization.toWalk.length ≤
      (entries.map fun entry => entry.charge threshold + extra entry).sum := by
  induction realization with
  | nil vertex => simp [toWalk]
  | cons entry rest segment length_bound tail ih =>
      simpa only [toWalk, SimpleGraph.Walk.length_append, List.map_cons, List.sum_cons] using
        Nat.add_le_add length_bound ih

theorem originTrace_length_le {terminal : T.Leaf}
    (realization : TraceRealization G T threshold extra (T.originTrace terminal) u v) :
    realization.toWalk.length ≤ T.originHops threshold terminal +
      ((T.originTrace terminal).map extra).sum := by
  have split : ∀ entries : List T.Entry,
      (entries.map fun entry => entry.charge threshold + extra entry).sum =
        (entries.map fun entry => entry.charge threshold).sum + (entries.map extra).sum := by
    intro entries
    induction entries with
    | nil => simp
    | cons entry rest ih => simp [ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have bound := length_le realization
  rw [split, originTrace_charge_sum] at bound
  exact bound

theorem originTrace_length_le_free {terminal : T.Leaf}
    (realization : TraceRealization G T threshold Entry.freeExtra (T.originTrace terminal) u v) :
    realization.toWalk.length ≤ T.originHops threshold terminal + 2 * T.freeCount terminal := by
  have bound := originTrace_length_le realization
  rw [originTrace_freeExtra_sum] at bound
  exact bound

end TraceRealization
end MergeTree
end BuyAtBulkTight.Spanner
