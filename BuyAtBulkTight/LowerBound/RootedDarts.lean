import BuyAtBulkTight.LowerBound.CellPaths
import BuyAtBulkTight.LowerBound.IntegralCharge

/-! The two directed arcs of each priced edge, and the orientation of the
explicit cell routes.  The graph's omitted stub-root edges have zero costs. -/

namespace BuyAtBulkTight.LowerBound.EdgeGap

open scoped BigOperators

def resourceDart {m u : ℕ} : Resource m u → (graph m u).Dart
  | .paid x => ⟨(paidLeft x, paidRight x), Or.inl rfl⟩
  | .sourceConnector i c => ⟨(.source i, midVertex i c), source_mid_adj i c⟩
  | .rootConnector i c => ⟨(.stub i c, leftVertex i c), (left_stub_adj i c).symm⟩

@[simp] theorem resourceDart_edge {m u : ℕ} (a : Resource m u) :
    (resourceDart a).edge = resourceEdge a := by cases a <;> rfl

def resourceArc {m u : ℕ} (a : Resource m u) (reverse : Bool) : (graph m u).Dart :=
  if reverse then (resourceDart a).symm else resourceDart a

@[simp] theorem resourceArc_edge {m u : ℕ} (a : Resource m u) (b : Bool) :
    (resourceArc a b).edge = resourceEdge a := by cases b <;> simp [resourceArc]

theorem resourceArc_injective {m u : ℕ} :
    Function.Injective (fun ab : Resource m u × Bool => resourceArc ab.1 ab.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have he := congrArg SimpleGraph.Dart.edge h
  simp only [resourceArc_edge] at he
  have hac := resourceEdge_injective he
  subst c
  have hbd : b = d := by
    cases b <;> cases d <;> simp_all [resourceArc, SimpleGraph.Dart.symm_ne,
      Ne.symm (SimpleGraph.Dart.symm_ne (resourceDart a))]
  subst d
  rfl

theorem resource_mem_edges_iff {m u : ℕ} {v w : Vertex m u}
    (p : (graph m u).Walk v w) (a : Resource m u) :
    resourceEdge a ∈ p.edges ↔
      resourceDart a ∈ p.darts ∨ (resourceDart a).symm ∈ p.darts := by
  rw [SimpleGraph.Walk.edges, List.mem_map]
  constructor
  · rintro ⟨d,hd,he⟩
    have he' : d.edge = (resourceDart a).edge := he.trans (resourceDart_edge a).symm
    rcases (SimpleGraph.dart_edge_eq_iff d (resourceDart a)).mp he' with h | h
    · exact Or.inl (h ▸ hd)
    · exact Or.inr (h ▸ hd)
  · rintro (h | h)
    · exact ⟨resourceDart a, h, resourceDart_edge a⟩
    · exact ⟨(resourceDart a).symm, h, by simp⟩

theorem path_not_both_arcs {m u : ℕ} {v w : Vertex m u}
    (p : (graph m u).Path v w) (a : Resource m u) :
    ¬ (resourceDart a ∈ p.val.darts ∧ (resourceDart a).symm ∈ p.val.darts) := by
  rintro ⟨ha,hb⟩
  have hinj := List.inj_on_of_nodup_map p.property.isTrail.edges_nodup
  have he : resourceDart a = (resourceDart a).symm :=
    hinj ha hb (by simp)
  exact (SimpleGraph.Dart.symm_ne (resourceDart a)) he.symm

/-- Summing both directed arc lengths on a simple path gives exactly its
ordinary edge-resource length. -/
theorem sum_arc_lengths {m u q : ℕ} {v w : Vertex m u}
    (p : (graph m u).Path v w) :
    (∑ a : Resource m u, ∑ b : Bool,
      if resourceArc a b ∈ p.val.darts then length q a else 0) = routeLength q p.val := by
  classical
  unfold routeLength
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Fintype.sum_bool, resourceArc, Bool.false_eq_true, ite_false, ite_true]
  have he := resource_mem_edges_iff p.val a
  have hn := path_not_both_arcs p a
  by_cases hf : resourceDart a ∈ p.val.darts <;>
    by_cases hr : (resourceDart a).symm ∈ p.val.darts <;> simp_all

theorem descend_dart {m u a d : ℕ} (h : a + d ≤ pathSize m u)
    {arc : (graph m u).Dart} (ha : arc ∈ (descend m u a d h).darts) :
    ∃ x : Fin (pathSize m u), arc = (resourceDart (.paid x)).symm := by
  induction d with
  | zero => simp [descend] at ha
  | succ d ih =>
    rw [descend, SimpleGraph.Walk.darts_cons] at ha
    rcases List.mem_cons.mp ha with ha | ha
    · have hx : a + d < pathSize m u := by omega
      refine ⟨⟨a+d,hx⟩, ?_⟩
      rw [ha]
      apply SimpleGraph.Dart.ext
      rfl
    · exact ih (by omega) ha

/-- A forward paid-path arc never occurs in a source-to-root cell route. -/
theorem cellPath_no_forward_paid {m u : ℕ} (i : Request m) (c : Choice u)
    (x : Fin (pathSize m u)) :
    resourceDart (.paid x) ∉ (cellPath i c).val.darts := by
  intro hx
  have hw := (cellWalk i c).darts_toPath_subset_darts hx
  simp only [cellWalk, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_concat,
    List.concat_eq_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | ((h | h) | h)
  · have hp := congrArg SimpleGraph.Dart.toProd h
    simp [resourceDart, paidLeft, paidRight, midVertex] at hp
  · erw [SimpleGraph.Walk.darts_copy] at h
    obtain ⟨y,hy⟩ := descend_dart _ h
    have hp := congrArg SimpleGraph.Dart.toProd hy
    simp only [resourceDart, SimpleGraph.Dart.symm, Prod.swap_prod_mk, paidLeft,
      paidRight, Prod.mk.injEq, Vertex.line.injEq, Fin.mk.injEq] at hp
    omega
  · have hp := congrArg SimpleGraph.Dart.toProd h
    simp [resourceDart, paidLeft, paidRight, leftVertex] at hp
  · have hp := congrArg SimpleGraph.Dart.toProd h
    simp [resourceDart, paidLeft, paidRight] at hp

def rootedCellPath {m u : ℕ} (i : Request m) (c : Choice u) :
    (graph m u).Path .root (.source i) :=
  ⟨(cellPath i c).val.reverse, (cellPath i c).property.reverse⟩

theorem rootedCellPath_no_reverse_paid {m u : ℕ} (i : Request m) (c : Choice u)
    (x : Fin (pathSize m u)) :
    (resourceDart (.paid x)).symm ∉ (rootedCellPath i c).val.darts := by
  simpa only [rootedCellPath, SimpleGraph.Walk.mem_darts_reverse,
    SimpleGraph.Dart.symm_symm] using cellPath_no_forward_paid i c x

end BuyAtBulkTight.LowerBound.EdgeGap
