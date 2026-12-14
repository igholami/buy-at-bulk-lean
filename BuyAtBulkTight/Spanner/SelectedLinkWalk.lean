import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Basic

set_option autoImplicit false

/-!
# Walks retaining purchased link identities

Parallel links may represent different tree paths and different point
endpoints inside the same pair of clusters. A walk therefore retains the
identity and orientation of every traversed link. Its exact support can be
checked against the selected links before lifting it to an ordinary graph.
-/

namespace BuyAtBulkTight.Spanner
universe u v w

structure LinkSystem (Vertex : Type u) (Link : Type v) where
  left : Link → Vertex
  right : Link → Vertex

inductive SelectedLinkWalk {Vertex : Type u} {Link : Type v}
    (links : LinkSystem Vertex Link) : Vertex → Vertex → Type (max u v)
  | nil (vertex : Vertex) : SelectedLinkWalk links vertex vertex
  | forward {target : Vertex} (link : Link)
      (rest : SelectedLinkWalk links (links.right link) target) :
      SelectedLinkWalk links (links.left link) target
  | backward {target : Vertex} (link : Link)
      (rest : SelectedLinkWalk links (links.left link) target) :
      SelectedLinkWalk links (links.right link) target

namespace SelectedLinkWalk
variable {Vertex : Type u} {Link : Type v} {links : LinkSystem Vertex Link}

def cast {a b a' b' : Vertex} (left : a = a') (right : b = b')
    (walk : SelectedLinkWalk links a b) : SelectedLinkWalk links a' b' :=
  left ▸ right ▸ walk

def length : {a b : Vertex} → SelectedLinkWalk links a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .forward _ rest => 1 + length rest
  | _, _, .backward _ rest => 1 + length rest

def used : {a b : Vertex} → SelectedLinkWalk links a b → List Link
  | _, _, .nil _ => []
  | _, _, .forward link rest => link :: used rest
  | _, _, .backward link rest => link :: used rest

@[simp] theorem length_cast {a b a' b' : Vertex} (left : a = a') (right : b = b')
    (walk : SelectedLinkWalk links a b) : (walk.cast left right).length = walk.length := by
  subst a'
  subst b'
  rfl

@[simp] theorem used_cast {a b a' b' : Vertex} (left : a = a') (right : b = b')
    (walk : SelectedLinkWalk links a b) : (walk.cast left right).used = walk.used := by
  subst a'
  subst b'
  rfl

def append : {a b c : Vertex} → SelectedLinkWalk links a b →
    SelectedLinkWalk links b c → SelectedLinkWalk links a c
  | _, _, _, .nil _, second => second
  | _, _, _, .forward link rest, second => .forward link (append rest second)
  | _, _, _, .backward link rest, second => .backward link (append rest second)

@[simp] theorem length_append {a b c : Vertex} (first : SelectedLinkWalk links a b)
    (second : SelectedLinkWalk links b c) :
    (first.append second).length = first.length + second.length := by
  induction first with
  | nil vertex => simp [append, length]
  | forward link rest ih => simp [append, length, ih, Nat.add_assoc]
  | backward link rest ih => simp [append, length, ih, Nat.add_assoc]

@[simp] theorem used_append {a b c : Vertex} (first : SelectedLinkWalk links a b)
    (second : SelectedLinkWalk links b c) :
    (first.append second).used = first.used ++ second.used := by
  induction first with
  | nil vertex => rfl
  | forward link rest ih => simp [append, used, ih]
  | backward link rest ih => simp [append, used, ih]

def reverse : {a b : Vertex} → SelectedLinkWalk links a b → SelectedLinkWalk links b a
  | _, _, .nil vertex => .nil vertex
  | _, _, .forward link rest => (reverse rest).append (.backward link (.nil _))
  | _, _, .backward link rest => (reverse rest).append (.forward link (.nil _))

@[simp] theorem length_reverse {a b : Vertex} (walk : SelectedLinkWalk links a b) :
    walk.reverse.length = walk.length := by
  induction walk with
  | nil vertex => rfl
  | forward link rest ih => simp [reverse, length, ih, Nat.add_comm]
  | backward link rest ih => simp [reverse, length, ih, Nat.add_comm]

@[simp] theorem used_reverse {a b : Vertex} (walk : SelectedLinkWalk links a b) :
    walk.reverse.used = walk.used.reverse := by
  induction walk with
  | nil vertex => rfl
  | forward link rest ih => simp [reverse, used, ih]
  | backward link rest ih => simp [reverse, used, ih]

def UsesOnly {a b : Vertex} (selected : Finset Link) (walk : SelectedLinkWalk links a b) : Prop :=
  ∀ link ∈ walk.used, link ∈ selected

theorem usesOnly_mono {a b : Vertex} {selected larger : Finset Link}
    {walk : SelectedLinkWalk links a b} (supported : UsesOnly selected walk)
    (subset : selected ⊆ larger) : UsesOnly larger walk :=
  fun link member => subset (supported link member)

theorem usesOnly_append {a b c : Vertex} {selected : Finset Link}
    {first : SelectedLinkWalk links a b} {second : SelectedLinkWalk links b c}
    (first_supported : UsesOnly selected first) (second_supported : UsesOnly selected second) :
    UsesOnly selected (first.append second) := by
  intro link member
  rw [used_append, List.mem_append] at member
  exact member.elim (first_supported link) (second_supported link)

theorem usesOnly_reverse {a b : Vertex} {selected : Finset Link}
    {walk : SelectedLinkWalk links a b} (supported : UsesOnly selected walk) :
    UsesOnly selected walk.reverse := by
  intro link member
  exact supported link (by simpa using member)

/-- Replace each selected link by its concrete graph realization. -/
noncomputable def realize {Point : Type w} (G : SimpleGraph Point) (point : Vertex → Point)
    (selected : Finset Link)
    (edgeWalk : ∀ link ∈ selected, G.Walk (point (links.left link)) (point (links.right link))) :
    {a b : Vertex} → (walk : SelectedLinkWalk links a b) → UsesOnly selected walk →
      G.Walk (point a) (point b)
  | _, _, .nil _, _ => .nil
  | _, _, .forward link rest, supported =>
      (edgeWalk link (supported link (by simp [used]))).append
        (realize G point selected edgeWalk rest (fun edge member => supported edge (by simp [used, member])))
  | _, _, .backward link rest, supported =>
      (edgeWalk link (supported link (by simp [used]))).reverse.append
        (realize G point selected edgeWalk rest (fun edge member => supported edge (by simp [used, member])))

theorem realize_length_le {Point : Type w} (G : SimpleGraph Point) (point : Vertex → Point)
    (selected : Finset Link)
    (edgeWalk : ∀ link ∈ selected, G.Walk (point (links.left link)) (point (links.right link)))
    (bound : ℕ) (short : ∀ link member, (edgeWalk link member).length ≤ bound)
    {a b : Vertex} (walk : SelectedLinkWalk links a b) (supported : UsesOnly selected walk) :
    (realize G point selected edgeWalk walk supported).length ≤ walk.length * bound := by
  induction walk with
  | nil vertex => simp [realize, length]
  | forward link rest ih =>
      simp only [realize, SimpleGraph.Walk.length_append, length, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (short link _) (ih _)
  | backward link rest ih =>
      simp only [realize, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
        length, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (short link _) (ih _)

end SelectedLinkWalk

namespace LinkSystem
variable {Vertex : Type u} {Link : Type v} (links : LinkSystem Vertex Link)

/-- The graph actually bought, retaining the selected IDs as witnesses for
each edge. Loops disappear only in this final simple-graph projection. -/
def selectedGraph (selected : Finset Link) : SimpleGraph Vertex :=
  SimpleGraph.fromRel fun a b => ∃ link ∈ selected, links.left link = a ∧ links.right link = b

theorem exists_selectedEdgeWalk (selected : Finset Link) (link : Link) (member : link ∈ selected) :
    ∃ walk : (links.selectedGraph selected).Walk (links.left link) (links.right link),
      walk.length ≤ 1 := by
  by_cases loop : links.left link = links.right link
  · rw [loop]
    exact ⟨.nil, by simp⟩
  · exact ⟨.cons ⟨loop, Or.inl ⟨link, member, rfl, rfl⟩⟩ .nil, Nat.le_refl 1⟩

noncomputable def selectedEdgeWalk (selected : Finset Link) (link : Link) (member : link ∈ selected) :
    (links.selectedGraph selected).Walk (links.left link) (links.right link) :=
  Classical.choose (links.exists_selectedEdgeWalk selected link member)

theorem selectedEdgeWalk_length (selected : Finset Link) (link : Link) (member : link ∈ selected) :
    (links.selectedEdgeWalk selected link member).length ≤ 1 :=
  Classical.choose_spec (links.exists_selectedEdgeWalk selected link member)

noncomputable def toSelectedGraph (selected : Finset Link) {a b : Vertex}
    (walk : SelectedLinkWalk links a b) (supported : walk.UsesOnly selected) :
    (links.selectedGraph selected).Walk a b :=
  walk.realize (links.selectedGraph selected) id selected (links.selectedEdgeWalk selected) supported

theorem toSelectedGraph_length (selected : Finset Link) {a b : Vertex}
    (walk : SelectedLinkWalk links a b) (supported : walk.UsesOnly selected) :
    (links.toSelectedGraph selected walk supported).length ≤ walk.length := by
  simpa [toSelectedGraph] using walk.realize_length_le (links.selectedGraph selected) id selected
    (links.selectedEdgeWalk selected) 1 (links.selectedEdgeWalk_length selected) supported

end LinkSystem
end BuyAtBulkTight.Spanner
