import BuyAtBulkTight.LowerBound.RootedDarts

/-!
# The complete bidirected rooted path relaxation

Every graph dart is an LP arc, including both directions of the zero-cost
stub-root edges.  Paths are actual simple paths from the root to the source.
The arc cost is its underlying edge cost; each commodity has its own capacity
constraint.  Openings are only required to be nonnegative.
-/

namespace BuyAtBulkTight.LowerBound.EdgeGap

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev RootPath (m u : ℕ) (i : Request m) := (graph m u).Path .root (.source i)

def arcCost {m u : ℕ} (cost : Resource m u → ℚ) (d : (graph m u).Dart) : ℚ :=
  ∑ a : Resource m u, if d.edge = resourceEdge a then cost a else 0

theorem arcCost_nonneg {m u : ℕ} (cost : Resource m u → ℚ)
    (hn : ∀ a, 0 ≤ cost a) (d : (graph m u).Dart) : 0 ≤ arcCost cost d := by
  unfold arcCost
  apply Finset.sum_nonneg
  intro a ha
  split_ifs
  · exact hn a
  · exact le_rfl

theorem arcCost_resourceArc {m u : ℕ} (cost : Resource m u → ℚ)
    (a : Resource m u) (b : Bool) : arcCost cost (resourceArc a b) = cost a := by
  unfold arcCost
  simp only [resourceArc_edge]
  have hi : ∀ c : Resource m u, resourceEdge a = resourceEdge c ↔ a = c :=
    fun c => ⟨fun h => resourceEdge_injective h, congrArg resourceEdge⟩
  simp [hi]

theorem arcCost_stub_root {m u : ℕ} (cost : Resource m u → ℚ)
    (i : Request m) (c : Choice u) (d : (graph m u).Dart)
    (hd : d.edge = s(Vertex.stub i c, Vertex.root)) : arcCost cost d = 0 := by
  unfold arcCost
  apply Finset.sum_eq_zero
  intro a ha
  have hne : d.edge ≠ resourceEdge a := by
    rw [hd]
    cases a <;> simp [resourceEdge, paidLeft, paidRight, midVertex, leftVertex, Sym2.eq_iff]
  simp [hne]

theorem sum_darts_of_edge {m u : ℕ} (a : Resource m u) (f : (graph m u).Dart → ℚ) :
    (∑ d : (graph m u).Dart, if d.edge = resourceEdge a then f d else 0) =
      f (resourceDart a) + f (resourceDart a).symm := by
  rw [← Finset.sum_filter]
  have hfilter : (Finset.univ.filter fun d : (graph m u).Dart => d.edge = resourceEdge a) =
      {resourceDart a, (resourceDart a).symm} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← resourceDart_edge a]
    exact SimpleGraph.dart_edge_eq_iff d (resourceDart a)
  rw [hfilter, Finset.sum_pair (Ne.symm (SimpleGraph.Dart.symm_ne (resourceDart a)))]

theorem sum_arcCost_mul {m u : ℕ} (cost : Resource m u → ℚ)
    (f : (graph m u).Dart → ℚ) :
    (∑ d : (graph m u).Dart, arcCost cost d * f d) =
      ∑ a : Resource m u, cost a * (f (resourceDart a) + f (resourceDart a).symm) := by
  unfold arcCost
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  calc
    _ = ∑ d : (graph m u).Dart, if d.edge = resourceEdge a then cost a * f d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      split_ifs <;> simp
    _ = cost a * f (resourceDart a) + cost a * f (resourceDart a).symm :=
      sum_darts_of_edge a (fun d => cost a * f d)
    _ = _ := (mul_add _ _ _).symm

def rootedPathLength {m u : ℕ} (q : ℕ) {v w : Vertex m u}
    (p : (graph m u).Path v w) : ℚ :=
  ∑ d ∈ p.val.darts.toFinset, arcCost (length q) d

theorem rootedPathLength_eq {m u : ℕ} (q : ℕ) {v w : Vertex m u}
    (p : (graph m u).Path v w) : rootedPathLength q p = routeLength q p.val := by
  calc
    _ = ∑ d : (graph m u).Dart,
        arcCost (length q) d * (if d ∈ p.val.darts then 1 else 0) := by
      simp only [rootedPathLength, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp
    _ = ∑ a : Resource m u, length q a *
        ((if resourceDart a ∈ p.val.darts then 1 else 0) +
        (if (resourceDart a).symm ∈ p.val.darts then 1 else 0)) := sum_arcCost_mul _ _
    _ = ∑ a : Resource m u, ∑ b : Bool,
        if resourceArc a b ∈ p.val.darts then length q a else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [Fintype.sum_bool, resourceArc, mul_add, mul_ite, add_comm]
    _ = _ := sum_arc_lengths p

structure RootedSolution (m u : ℕ) where
  opening : (graph m u).Dart → ℚ
  flow : ∀ i : Request m, RootPath m u i → ℚ

def rootedArcFlow {m u : ℕ} (f : RootedSolution m u)
    (i : Request m) (d : (graph m u).Dart) : ℚ :=
  ∑ p : RootPath m u i, if d ∈ p.val.darts then f.flow i p else 0

def RootedFeasible {m u : ℕ} (f : RootedSolution m u) : Prop :=
  (∀ d, 0 ≤ f.opening d) ∧ (∀ i p, 0 ≤ f.flow i p) ∧
  (∀ i, ∑ p : RootPath m u i, f.flow i p = 1) ∧
  (∀ i d, rootedArcFlow f i d ≤ f.opening d)

def rootedBuying {m u : ℕ} (f : RootedSolution m u) : ℚ :=
  ∑ d : (graph m u).Dart, arcCost buying d * f.opening d

def rootedRental {m u : ℕ} (q : ℕ) (f : RootedSolution m u) : ℚ :=
  ∑ i : Request m, demand q i * ∑ p : RootPath m u i, rootedPathLength q p * f.flow i p

def rootedBought {m u : ℕ} (route : ∀ i : Request m, RootPath m u i) :
    Finset (graph m u).Dart := Finset.univ.biUnion fun i => (route i).val.darts.toFinset

def rootedIntegralBuying {m u : ℕ} (route : ∀ i : Request m, RootPath m u i) : ℚ :=
  ∑ d ∈ rootedBought route, arcCost buying d

def rootedIntegralRental {m u : ℕ} (q : ℕ)
    (route : ∀ i : Request m, RootPath m u i) : ℚ :=
  ∑ i : Request m, demand q i * rootedPathLength q (route i)

end
end BuyAtBulkTight.LowerBound.EdgeGap
