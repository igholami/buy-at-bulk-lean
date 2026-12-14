import BuyAtBulkTight.LowerBound.EdgeParameters
import BuyAtBulkTight.LowerBound.WalkCut
import BuyAtBulk.Model.GraphInstance
import Mathlib.Tactic.DeriveFintype

/-!
# The finite edge-gap graph

A private subdivision vertex on each root connector removes parallel edges.
The connector's length is on the edge incident to the paid path; its edge to
the root is free. The positive-price edges still form exactly one path.
-/

namespace BuyAtBulkTight.LowerBound.EdgeGap

inductive Vertex (m u : ℕ) where
  | root
  | line (x : Fin (pathSize m u + 1))
  | source (i : Request m)
  | stub (i : Request m) (c : Choice u)
  deriving DecidableEq, Fintype

def leftVertex {m u : ℕ} (i : Request m) (c : Choice u) : Vertex m u :=
  .line ⟨leftPosition i c, leftPosition_lt i c⟩

def midVertex {m u : ℕ} (i : Request m) (c : Choice u) : Vertex m u :=
  .line ⟨midPosition i c, midPosition_lt i c⟩

def graph (m u : ℕ) : SimpleGraph (Vertex m u) where
  Adj v w := match v, w with
    | .line x, .line y => x.val + 1 = y.val ∨ y.val + 1 = x.val
    | .source i, .line x => ∃ c : Choice u, x.val = midPosition i c
    | .line x, .source i => ∃ c : Choice u, x.val = midPosition i c
    | .stub i c, .line x => x.val = leftPosition i c
    | .line x, .stub i c => x.val = leftPosition i c
    | .stub _ _, .root => True
    | .root, .stub _ _ => True
    | _, _ => False
  symm := ⟨by intro v w; cases v <;> cases w <;> simp_all [or_comm]⟩
  loopless := ⟨by intro v; cases v <;> simp⟩

@[simp] theorem source_mid_adj {m u : ℕ} (i : Request m) (c : Choice u) :
    (graph m u).Adj (.source i) (midVertex i c) := by
  exact ⟨c, rfl⟩

@[simp] theorem left_stub_adj {m u : ℕ} (i : Request m) (c : Choice u) :
    (graph m u).Adj (leftVertex i c) (.stub i c) := rfl

@[simp] theorem stub_root_adj {m u : ℕ} (i : Request m) (c : Choice u) :
    (graph m u).Adj (.stub i c) .root := trivial

/-- All nonzero-cost resources are graph edges. The omitted stub-root edges
have both buying price and length zero. -/
inductive Resource (m u : ℕ) where
  | paid (x : Fin (pathSize m u))
  | sourceConnector (i : Request m) (c : Choice u)
  | rootConnector (i : Request m) (c : Choice u)
  deriving DecidableEq, Fintype

def paidLeft {m u : ℕ} (x : Fin (pathSize m u)) : Vertex m u :=
  .line ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩

def paidRight {m u : ℕ} (x : Fin (pathSize m u)) : Vertex m u :=
  .line ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩

def resourceEdge {m u : ℕ} : Resource m u → Sym2 (Vertex m u)
  | .paid x => s(paidLeft x, paidRight x)
  | .sourceConnector i c => s(Vertex.source i, midVertex i c)
  | .rootConnector i c => s(Vertex.stub i c, leftVertex i c)

def buying {m u : ℕ} : Resource m u → ℚ
  | .paid _ => 1
  | _ => 0

def connectorLength (q : ℕ) {m : ℕ} (i : Request m) : ℚ := (q : ℚ) ^ i.1.val

def length (q : ℕ) {m u : ℕ} : Resource m u → ℚ
  | .paid _ => 0
  | .sourceConnector i _ => connectorLength q i
  | .rootConnector i _ => connectorLength q i

def demand (q : ℕ) {m : ℕ} (i : Request m) : ℚ :=
  (halfWidth i : ℚ) / ((q : ℚ) * connectorLength q i)

@[simp] theorem buying_nonneg {m u : ℕ} (a : Resource m u) : 0 ≤ buying a := by
  cases a <;> norm_num [buying]

@[simp] theorem length_nonneg (q : ℕ) {m u : ℕ} (a : Resource m u) : 0 ≤ length q a := by
  cases a <;> dsimp [length, connectorLength] <;> positivity

theorem demand_pos {q m : ℕ} (hq : 0 < q) (i : Request m) : 0 < demand q i := by
  have ht : (0 : ℚ) < halfWidth i := by exact_mod_cast halfWidth_pos i
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  dsimp [demand, connectorLength]
  positivity

end BuyAtBulkTight.LowerBound.EdgeGap

namespace BuyAtBulkTight.LowerBound.EdgeGap

/-- Distinct resources occupy distinct undirected edges. -/
theorem resourceEdge_injective {m u : ℕ} :
    Function.Injective (@resourceEdge m u) := by
  intro a b hab
  cases a with
  | paid x =>
    cases b with
    | paid y =>
      simp only [resourceEdge, paidLeft, paidRight, Sym2.eq_iff, Vertex.line.injEq,
        Fin.mk.injEq] at hab
      have hxy : x.val = y.val := by omega
      cases Fin.ext hxy
      rfl
    | sourceConnector i c =>
      simp [resourceEdge, paidLeft, paidRight, midVertex, Sym2.eq_iff] at hab
    | rootConnector i c =>
      simp [resourceEdge, paidLeft, paidRight, leftVertex, Sym2.eq_iff] at hab
  | sourceConnector i c =>
    cases b with
    | paid y =>
      simp [resourceEdge, paidLeft, paidRight, midVertex, Sym2.eq_iff] at hab
    | sourceConnector k d =>
      simp [resourceEdge, midVertex, Sym2.eq_iff] at hab
      obtain ⟨rfl, hpos⟩ := hab
      have hcd := midPosition_injective i hpos
      cases hcd
      rfl
    | rootConnector k d =>
      simp [resourceEdge, midVertex, leftVertex, Sym2.eq_iff] at hab
  | rootConnector i c =>
    cases b with
    | paid y =>
      simp [resourceEdge, paidLeft, paidRight, leftVertex, Sym2.eq_iff] at hab
    | sourceConnector k d =>
      simp [resourceEdge, midVertex, leftVertex, Sym2.eq_iff] at hab
    | rootConnector k d =>
      simp [resourceEdge, leftVertex, Sym2.eq_iff] at hab
      rcases hab with ⟨⟨rfl, rfl⟩, _⟩
      rfl

theorem resourceEdge_valid {m u : ℕ} (a : Resource m u) :
    resourceEdge a ∈ (graph m u).edgeSet := by
  cases a with
  | paid x =>
    change (graph m u).Adj (paidLeft x) (paidRight x)
    exact Or.inl rfl
  | sourceConnector i c =>
    change (graph m u).Adj (.source i) (midVertex i c)
    exact source_mid_adj i c
  | rootConnector i c =>
    change (graph m u).Adj (.stub i c) (leftVertex i c)
    exact (left_stub_adj i c).symm

noncomputable def resourceCode (m u : ℕ) : Resource m u ≃ Fin (Fintype.card (Resource m u)) :=
  Fintype.equivFin (Resource m u)

noncomputable def requestCode (m : ℕ) : Request m ≃ Fin (Fintype.card (Request m)) :=
  Fintype.equivFin (Request m)

/-- The complete all-simple-path LP for the constructed graph. -/
noncomputable abbrev graphData (m u q : ℕ) (hq : 0 < q) : BuyAtBulk.GraphData where
  Vertex := Vertex m u
  vertexFintype := inferInstance
  graph := graph m u
  resourceCount := Fintype.card (Resource m u)
  requestCount := Fintype.card (Request m)
  source := fun i => .source ((requestCode m).symm i)
  target := fun _ => .root
  location := fun a => Sum.inr (resourceEdge ((resourceCode m u).symm a))
  location_injective := by
    intro a b hab
    exact (resourceCode m u).symm.injective (resourceEdge_injective (Sum.inr.inj hab))
  location_valid := fun a => resourceEdge_valid ((resourceCode m u).symm a)
  buying := fun a => buying ((resourceCode m u).symm a)
  length := fun a => length q ((resourceCode m u).symm a)
  demand := fun i => demand q ((requestCode m).symm i)
  buying_nonneg := fun a => buying_nonneg ((resourceCode m u).symm a)
  length_nonneg := fun a => length_nonneg q ((resourceCode m u).symm a)
  demand_pos := fun i => demand_pos hq ((requestCode m).symm i)

end BuyAtBulkTight.LowerBound.EdgeGap
