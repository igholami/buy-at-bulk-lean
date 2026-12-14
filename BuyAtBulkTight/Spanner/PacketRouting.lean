import BuyAtBulkTight.Spanner.Coalescence
import BuyAtBulkTight.Spanner.SelectedLinkWalk

set_option autoImplicit false

/-!
# Constructing routes at packet meetings

`PacketRouting` is an inductive history of actual selected-link walks. Its
constructors contain child histories and already bought arrival walks, not
an assumed bound on a completed route. At a restart a child uses its arrival
walk. A losing child of a retained winner also uses the reversed winning
arrival. Boundary mergers use exit walks of at most two links. Link IDs are
retained, so parallel realizations are never silently interchanged.
-/

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
universe u v

noncomputable def packetWinner {n : ℕ} (trees : Fin (n + 1) → MergeTree) : Fin (n + 1) :=
  Meeting.winner (fun i => (trees i).mass)

def packetRestart (threshold : ℝ) {n : ℕ} (trees : Fin (n + 1) → MergeTree) : Prop :=
  threshold * (trees (packetWinner trees)).mass ≤ ∑ i, (trees i).mass

inductive PacketRouting {Vertex : Type u} {Link : Type v}
    (links : LinkSystem Vertex Link) (threshold : ℝ) : MergeTree → Vertex → Type (max u v)
  | leaf (vertex : Vertex) (initialMass : ℝ) (positive : 0 < initialMass) :
      PacketRouting links threshold (.leaf initialMass) vertex
  | restart {n : ℕ} (trees : Fin (n + 1) → MergeTree) (origins : Fin (n + 1) → Vertex)
      (current : Vertex) (children : ∀ i, PacketRouting links threshold (trees i) (origins i))
      (arrivals : ∀ i, SelectedLinkWalk links (origins i) current)
      (short : ∀ i, (arrivals i).length ≤ 1) (guard : packetRestart threshold trees) :
      PacketRouting links threshold (.merge n trees false) current
  | retain {n : ℕ} (trees : Fin (n + 1) → MergeTree) (origins : Fin (n + 1) → Vertex)
      (current : Vertex) (children : ∀ i, PacketRouting links threshold (trees i) (origins i))
      (arrivals : ∀ i, SelectedLinkWalk links (origins i) current)
      (short : ∀ i, (arrivals i).length ≤ 1) (guard : ¬packetRestart threshold trees) :
      PacketRouting links threshold (.merge n trees false) (origins (packetWinner trees))
  | boundary {n : ℕ} (trees : Fin (n + 1) → MergeTree) (origins : Fin (n + 1) → Vertex)
      (current : Vertex) (children : ∀ i, PacketRouting links threshold (trees i) (origins i))
      (arrivals : ∀ i, SelectedLinkWalk links (origins i) current)
      (short : ∀ i, (arrivals i).length ≤ 2) :
      PacketRouting links threshold (.merge n trees true) current

namespace PacketRouting
variable {Vertex : Type u} {Link : Type v} {links : LinkSystem Vertex Link} {threshold : ℝ}

def castOrigin {T : MergeTree} {origin other : Vertex} (equal : origin = other)
    (routing : PacketRouting links threshold T origin) : PacketRouting links threshold T other :=
  equal ▸ routing

def source : {T : MergeTree} → {origin : Vertex} →
    PacketRouting links threshold T origin → T.Leaf → Vertex
  | _, _, .leaf vertex _ _, _ => vertex
  | _, _, .restart _ _ _ children _ _ _, ⟨i, terminal⟩ => source (children i) terminal
  | _, _, .retain _ _ _ children _ _ _, ⟨i, terminal⟩ => source (children i) terminal
  | _, _, .boundary _ _ _ children _ _, ⟨i, terminal⟩ => source (children i) terminal

@[simp] theorem source_castOrigin {T : MergeTree} {origin other : Vertex} (equal : origin = other)
    (routing : PacketRouting links threshold T origin) (terminal : T.Leaf) :
    (routing.castOrigin equal).source terminal = routing.source terminal := by
  subst other
  rfl

noncomputable def toWalk : {T : MergeTree} → {origin : Vertex} →
    (routing : PacketRouting links threshold T origin) → (terminal : T.Leaf) →
      SelectedLinkWalk links (routing.source terminal) origin
  | _, _, .leaf vertex _ _, _ => .nil vertex
  | _, _, .restart _ _ _ children arrivals _ _, ⟨i, terminal⟩ =>
      (toWalk (children i) terminal).append (arrivals i)
  | _, _, .retain trees _ _ children arrivals _ _, ⟨i, terminal⟩ => by
      classical
      by_cases winner : i = packetWinner trees
      · subst i
        exact toWalk (children (packetWinner trees)) terminal
      · exact ((toWalk (children i) terminal).append (arrivals i)).append
          (arrivals (packetWinner trees)).reverse
  | _, _, .boundary _ _ _ children arrivals _, ⟨i, terminal⟩ =>
      (toWalk (children i) terminal).append (arrivals i)

theorem positive {T : MergeTree} {origin : Vertex}
    (routing : PacketRouting links threshold T origin) : T.Positive := by
  induction routing with
  | leaf vertex initialMass positive => exact positive
  | restart trees origins current children arrivals short guard ih => exact ih
  | retain trees origins current children arrivals short guard ih => exact ih
  | boundary trees origins current children arrivals short ih => exact ih

/-- The construction uses only these selected IDs at every stored arrival. -/
def UsesOnly (selected : Finset Link) : {T : MergeTree} → {origin : Vertex} →
    PacketRouting links threshold T origin → Prop
  | _, _, .leaf _ _ _ => True
  | _, _, .restart _ _ _ children arrivals _ _ =>
      (∀ i, UsesOnly selected (children i)) ∧ (∀ i, (arrivals i).UsesOnly selected)
  | _, _, .retain _ _ _ children arrivals _ _ =>
      (∀ i, UsesOnly selected (children i)) ∧ (∀ i, (arrivals i).UsesOnly selected)
  | _, _, .boundary _ _ _ children arrivals _ =>
      (∀ i, UsesOnly selected (children i)) ∧ (∀ i, (arrivals i).UsesOnly selected)

@[simp] theorem usesOnly_castOrigin {T : MergeTree} {origin other : Vertex} (equal : origin = other)
    (routing : PacketRouting links threshold T origin) (selected : Finset Link) :
    (routing.castOrigin equal).UsesOnly selected ↔ routing.UsesOnly selected := by
  subst other
  rfl

/-- The complete route bound follows from the actual local construction. -/
theorem length_le {T : MergeTree} {origin : Vertex}
    (routing : PacketRouting links threshold T origin) (terminal : T.Leaf) :
    (routing.toWalk terminal).length ≤
      T.originHops threshold terminal + 2 * T.freeCount terminal := by
  induction routing with
  | leaf vertex initialMass positive => simp [toWalk, SelectedLinkWalk.length,
      MergeTree.originHops, MergeTree.freeCount]
  | @restart n trees origins current children arrivals short guard ih =>
      rcases terminal with ⟨i, terminal⟩
      have child := ih i terminal
      have test : threshold * (trees (Meeting.winner (fun j => (trees j).mass))).mass ≤
          Meeting.total (fun j => (trees j).mass) := guard
      have charge : Meeting.branchCharge threshold false (fun j => (trees j).mass) i = 1 := by
        simp [Meeting.branchCharge, Meeting.originCharge, test]
      simp only [toWalk, source, SelectedLinkWalk.length_append, MergeTree.originHops,
        MergeTree.freeCount, Bool.false_eq_true, ite_false, Nat.add_zero, charge]
      have bound := Nat.add_le_add child (short i)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using bound
  | @retain n trees origins current children arrivals short guard ih =>
      rcases terminal with ⟨i, terminal⟩
      have child := ih i terminal
      have test : ¬threshold * (trees (Meeting.winner (fun j => (trees j).mass))).mass ≤
          Meeting.total (fun j => (trees j).mass) := guard
      by_cases winner : i = packetWinner trees
      · subst i
        simpa [toWalk, source, MergeTree.originHops, MergeTree.freeCount, Meeting.branchCharge,
          Meeting.originCharge, packetWinner, test] using child
      · have loser : i ≠ Meeting.winner (fun j => (trees j).mass) := winner
        have charge : Meeting.branchCharge threshold false (fun j => (trees j).mass) i = 2 := by
          simp [Meeting.branchCharge, Meeting.originCharge, test, loser]
        simp only [toWalk, source, dite_eq_right winner, SelectedLinkWalk.length_append,
          SelectedLinkWalk.length_reverse, MergeTree.originHops, MergeTree.freeCount,
          Bool.false_eq_true, ite_false, Nat.add_zero, charge]
        have bound := Nat.add_le_add (Nat.add_le_add child (short i)) (short (packetWinner trees))
        omega
  | @boundary n trees origins current children arrivals short ih =>
      rcases terminal with ⟨i, terminal⟩
      have bound := Nat.add_le_add (ih i terminal) (short i)
      simpa [toWalk, source, SelectedLinkWalk.length_append, MergeTree.originHops, MergeTree.freeCount,
        Meeting.branchCharge, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using bound

theorem toWalk_usesOnly {T : MergeTree} {origin : Vertex}
    (routing : PacketRouting links threshold T origin) (selected : Finset Link)
    (supported : routing.UsesOnly selected) (terminal : T.Leaf) :
    (routing.toWalk terminal).UsesOnly selected := by
  induction routing with
  | leaf vertex initialMass positive =>
      intro link member
      simp [toWalk, SelectedLinkWalk.used] at member
  | restart trees origins current children arrivals short guard ih =>
      rcases terminal with ⟨i, terminal⟩
      exact SelectedLinkWalk.usesOnly_append (ih i (supported.1 i) terminal) (supported.2 i)
  | retain trees origins current children arrivals short guard ih =>
      rcases terminal with ⟨i, terminal⟩
      by_cases winner : i = packetWinner trees
      · subst i
        simpa [toWalk, source] using ih (packetWinner trees) (supported.1 (packetWinner trees)) terminal
      · have bound := SelectedLinkWalk.usesOnly_append
          (SelectedLinkWalk.usesOnly_append (ih i (supported.1 i) terminal) (supported.2 i))
          (SelectedLinkWalk.usesOnly_reverse (supported.2 (packetWinner trees)))
        simpa [toWalk, source, winner] using bound
  | boundary trees origins current children arrivals short ih =>
      rcases terminal with ⟨i, terminal⟩
      exact SelectedLinkWalk.usesOnly_append (ih i (supported.1 i) terminal) (supported.2 i)

theorem usesOnly_mono {T : MergeTree} {origin : Vertex}
    (routing : PacketRouting links threshold T origin) {selected larger : Finset Link}
    (supported : routing.UsesOnly selected) (subset : selected ⊆ larger) :
    routing.UsesOnly larger := by
  induction routing with
  | leaf vertex initialMass positive => trivial
  | restart trees origins current children arrivals short guard ih =>
      exact ⟨fun i => ih i (supported.1 i), fun i =>
        SelectedLinkWalk.usesOnly_mono (supported.2 i) subset⟩
  | retain trees origins current children arrivals short guard ih =>
      exact ⟨fun i => ih i (supported.1 i), fun i =>
        SelectedLinkWalk.usesOnly_mono (supported.2 i) subset⟩
  | boundary trees origins current children arrivals short ih =>
      exact ⟨fun i => ih i (supported.1 i), fun i =>
        SelectedLinkWalk.usesOnly_mono (supported.2 i) subset⟩

noncomputable def selectedGraphWalk {T : MergeTree} {origin : Vertex}
    (routing : PacketRouting links threshold T origin) (selected : Finset Link)
    (supported : routing.UsesOnly selected) (terminal : T.Leaf) :
    (links.selectedGraph selected).Walk (routing.source terminal) origin :=
  links.toSelectedGraph selected (routing.toWalk terminal)
    (routing.toWalk_usesOnly selected supported terminal)

theorem selectedGraphWalk_length {T : MergeTree} {origin : Vertex}
    (routing : PacketRouting links threshold T origin) (selected : Finset Link)
    (supported : routing.UsesOnly selected) (terminal : T.Leaf) :
    (routing.selectedGraphWalk selected supported terminal).length ≤
      T.originHops threshold terminal + 2 * T.freeCount terminal :=
  (links.toSelectedGraph_length selected (routing.toWalk terminal)
    (routing.toWalk_usesOnly selected supported terminal)).trans (routing.length_le terminal)

end PacketRouting
end BuyAtBulkTight.Spanner
