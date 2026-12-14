import BuyAtBulkTight.Solver.SequentialPathFlows

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
Deleting forbidden vertices while retaining the original finite vertex type.
The resulting simple paths are exactly the original simple paths whose full
vertex lists satisfy the predicate, provided that the source is retained.
The source hypothesis is necessary for the length-zero path at a deleted
vertex; it follows from any nonempty family of admissible original paths.
-/

noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open SimpleGraph
variable {V : Type} (G : SimpleGraph V) (good : V → Prop) {s t : V}

/-- Isolate every forbidden vertex, retaining the original vertex type. -/
def keepGraph : SimpleGraph V where
  Adj u v := G.Adj u v ∧ good u ∧ good v
  symm.symm u v h := ⟨G.symm.symm u v h.1, h.2.2, h.2.1⟩
  loopless.irrefl u h := G.loopless.irrefl u h.1

theorem keepGraph_le : keepGraph G good ≤ G := fun _ _ h => h.1

/-- A retained original simple path, including its two endpoints. -/
abbrev GoodPath (s t : V) := {p : G.Path s t // ∀ v ∈ p.val.support, good v}

theorem goodPath_source (p : GoodPath G good s t) : good s :=
  p.property s p.val.val.start_mem_support

theorem goodPath_target (p : GoodPath G good s t) : good t :=
  p.property t p.val.val.end_mem_support

theorem goodPath_endpoints_of_nonempty (paths : Nonempty (GoodPath G good s t)) :
    good s ∧ good t := by
  obtain ⟨p⟩ := paths
  exact ⟨goodPath_source G good p, goodPath_target G good p⟩

private theorem goodWalk_edges (p : G.Walk s t)
    (hp : ∀ v ∈ p.support, good v) :
    ∀ e ∈ p.edges, e ∈ (keepGraph G good).edgeSet := by
  intro e he
  refine Sym2.inductionOn e (fun u v member => ?_) he
  exact ⟨p.adj_of_mem_edges member,
    hp u (p.fst_mem_support_of_mem_edges member),
    hp v (p.snd_mem_support_of_mem_edges member)⟩

/-- Transfer a retained walk without changing any vertex or edge. -/
def keepWalk (p : G.Walk s t) (hp : ∀ v ∈ p.support, good v) :
    (keepGraph G good).Walk s t :=
  p.transfer (keepGraph G good) (goodWalk_edges G good p hp)

@[simp] theorem keepWalk_support (p : G.Walk s t)
    (hp : ∀ v ∈ p.support, good v) :
    (keepWalk G good p hp).support = p.support :=
  p.support_transfer _

@[simp] theorem keepWalk_edges (p : G.Walk s t)
    (hp : ∀ v ∈ p.support, good v) :
    (keepWalk G good p hp).edges = p.edges :=
  p.edges_transfer _

@[simp] theorem keepWalk_length (p : G.Walk s t)
    (hp : ∀ v ∈ p.support, good v) :
    (keepWalk G good p hp).length = p.length :=
  p.length_transfer _

theorem keepGraph_walk_good (p : (keepGraph G good).Walk s t)
    (hs : good s) : ∀ v ∈ p.support, good v := by
  induction p with
  | nil => simpa using hs
  | @cons u v w huv p ih =>
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hs
    · exact ih huv.2.2 z hz

/-- Forward transfer of an actual admissible simple path. -/
def keepPath (p : GoodPath G good s t) : (keepGraph G good).Path s t :=
  ⟨keepWalk G good p.val.val p.property, p.val.property.transfer _⟩

/-- Lift a simple path from the isolated-vertex graph to the original graph. -/
def unkeepPath (hs : good s) (p : (keepGraph G good).Path s t) :
    GoodPath G good s t :=
  ⟨⟨p.val.mapLe (keepGraph_le G good), p.property.mapLe _⟩, by
    intro v hv
    rw [Walk.support_mapLe_eq_support] at hv
    exact keepGraph_walk_good G good p.val hs v hv⟩

@[simp] theorem keepPath_support (p : GoodPath G good s t) :
    (keepPath G good p).val.support = p.val.val.support :=
  keepWalk_support G good p.val.val p.property

@[simp] theorem keepPath_edges (p : GoodPath G good s t) :
    (keepPath G good p).val.edges = p.val.val.edges :=
  keepWalk_edges G good p.val.val p.property

@[simp] theorem unkeepPath_support (hs : good s)
    (p : (keepGraph G good).Path s t) :
    (unkeepPath G good hs p).val.val.support = p.val.support :=
  Walk.support_mapLe_eq_support _ _

@[simp] theorem unkeepPath_edges (hs : good s)
    (p : (keepGraph G good).Path s t) :
    (unkeepPath G good hs p).val.val.edges = p.val.edges :=
  Walk.edges_mapLe_eq_edges _ _

/-- Exact path correspondence, including zero-length paths at retained sources. -/
def keepPathEquiv (hs : good s) : GoodPath G good s t ≃ (keepGraph G good).Path s t where
  toFun := keepPath G good
  invFun := unkeepPath G good hs
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Walk.support_injective
    simp only [unkeepPath_support, keepPath_support]
  right_inv p := by
    apply Subtype.ext
    apply Walk.support_injective
    simp only [keepPath_support, unkeepPath_support]

@[simp] theorem keepPathEquiv_support (hs : good s) (p : GoodPath G good s t) :
    ((keepPathEquiv G good hs) p).val.support = p.val.val.support :=
  keepPath_support G good p

@[simp] theorem keepPathEquiv_edges (hs : good s) (p : GoodPath G good s t) :
    ((keepPathEquiv G good hs) p).val.edges = p.val.val.edges :=
  keepPath_edges G good p

@[simp] theorem keepPathEquiv_length (hs : good s) (p : GoodPath G good s t) :
    ((keepPathEquiv G good hs) p).val.length = p.val.val.length :=
  keepWalk_length G good p.val.val p.property

@[simp] theorem keepPathEquiv_symm_support (hs : good s)
    (p : (keepGraph G good).Path s t) :
    ((keepPathEquiv G good hs).symm p).val.val.support = p.val.support :=
  unkeepPath_support G good hs p

@[simp] theorem keepPathEquiv_symm_edges (hs : good s)
    (p : (keepGraph G good).Path s t) :
    ((keepPathEquiv G good hs).symm p).val.val.edges = p.val.edges :=
  unkeepPath_edges G good hs p

theorem goodPath_nonempty_iff (hs : good s) :
    Nonempty (GoodPath G good s t) ↔ Nonempty ((keepGraph G good).Path s t) :=
  ⟨fun ⟨p⟩ => ⟨keepPathEquiv G good hs p⟩,
    fun ⟨p⟩ => ⟨(keepPathEquiv G good hs).symm p⟩⟩

#print axioms keepPathEquiv
#print axioms keepPathEquiv_support
#print axioms goodPath_nonempty_iff

end BuyAtBulkTight.Solver.Sequential
