import BuyAtBulkTight.WordRam.DartKeys
import BuyAtBulkTight.External.MinCostFlow.LowStretch.DijAbs

/-! Exact graph semantics of the produced CSR arrays.  Sorting the dart
keys preserves the edge relation, and the vertex intervals partition the
actual arc array, giving the queue-capacity budget directly. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open MinCostFlow.LowStretch
open scoped BigOperators

def csrGraph (vertices : ℕ) (keys : List ℕ) : AG where
  lo v := if v < vertices then lowerIndex keys (v * vertices) else 0
  hi v := if v < vertices then lowerIndex keys ((v + 1) * vertices) else 0
  hd k := if k < keys.length then keys.getD k 0 % vertices else 0
  cs k := if k < keys.length then 1 else 0
  ok v := v < vertices

theorem csrGraph_intervals (vertices : ℕ) (keys : List ℕ) (v : ℕ) (bounded : v < vertices) :
    (csrGraph vertices keys).lo v ≤ (csrGraph vertices keys).hi v ∧
      (csrGraph vertices keys).hi v ≤ keys.length := by
  simp only [csrGraph, bounded, ite_true]
  exact ⟨lowerIndex_mono keys (Nat.mul_le_mul_right vertices (by omega)),
    lowerIndex_le_length keys _⟩

theorem csrGraph_head (vertices : ℕ) (keys : List ℕ) (positive : 0 < vertices)
    (k : ℕ) (bounded : k < keys.length) : (csrGraph vertices keys).hd k < vertices := by
  simp only [csrGraph, bounded, ite_true]
  exact Nat.mod_lt _ positive

theorem csrGraph_arc_iff_dart (vertices : ℕ) (darts : List (ℕ × ℕ))
    (bounded : ∀ dart ∈ darts, dart.1 < vertices ∧ dart.2 < vertices)
    (u v cost : ℕ) (sourceBound : u < vertices) :
    (csrGraph vertices (sortedDartKeys vertices darts)).Arc u v cost ↔
      (u, v) ∈ darts ∧ cost = 1 := by
  let keys := sortedDartKeys vertices darts
  have sorted : keys.Pairwise (· ≤ ·) := sortedDartKeys_pairwise vertices darts
  constructor
  · rintro ⟨k, low, high, head, value, allowed⟩
    have kBound : k < keys.length := high.trans_le (csrGraph_intervals vertices keys u sourceBound).2
    have lowIndex : lowerIndex keys (u * vertices) ≤ k := by
      simpa only [csrGraph, sourceBound, ite_true] using low
    have highIndex : k < lowerIndex keys ((u + 1) * vertices) := by
      simpa only [csrGraph, sourceBound, ite_true] using high
    have interval := (lowerIndex_interval keys sorted (u * vertices) ((u + 1) * vertices) k kBound).mp
      ⟨lowIndex, highIndex⟩
    have member : keys.getD k 0 ∈ keys := by
      rw [List.getD_eq_getElem _ _ kBound]
      exact List.getElem_mem kBound
    obtain ⟨dart, dartMember, keyValue⟩ := (sortedDartKeys_mem vertices darts _).mp member
    have dartBounds := bounded dart dartMember
    have tail : dart.1 = u :=
      (dartKey_interval vertices dart.1 dart.2 u dartBounds.2).mp (by rwa [keyValue])
    have headValue : dart.2 = v := by
      change (if k < keys.length then keys.getD k 0 % vertices else 0) = v at head
      rw [ite_eq_left kBound, ← keyValue, dartKey_mod _ _ _ dartBounds.2] at head
      exact head
    have pair : dart = (u, v) := Prod.ext tail headValue
    refine ⟨pair ▸ dartMember, ?_⟩
    change (if k < keys.length then 1 else 0) = cost at value
    simpa only [ite_eq_left kBound] using value.symm
  · rintro ⟨member, rfl⟩
    have pairBounds := bounded (u, v) member
    have keyMember : dartKey vertices u v ∈ keys :=
      (sortedDartKeys_mem vertices darts _).mpr ⟨(u, v), member, rfl⟩
    obtain ⟨k, kBound, atKey⟩ := List.getElem_of_mem keyMember
    have keyValue : keys.getD k 0 = dartKey vertices u v := by
      rw [List.getD_eq_getElem _ _ kBound]
      exact atKey
    have keyInterval := (dartKey_interval vertices u v u pairBounds.2).mpr rfl
    have interval := (lowerIndex_interval keys sorted (u * vertices) ((u + 1) * vertices) k kBound).mpr
      (by rwa [keyValue])
    refine ⟨k, ?_, ?_, ?_, ?_, pairBounds.2⟩
    · simpa only [csrGraph, sourceBound, ite_true] using interval.1
    · simpa only [csrGraph, sourceBound, ite_true] using interval.2
    · change (if k < keys.length then keys.getD k 0 % vertices else 0) = v
      rw [ite_eq_left kBound, keyValue, dartKey_mod _ _ _ pairBounds.2]
    · change (if k < keys.length then 1 else 0) = 1
      rw [ite_eq_left kBound]

theorem csrGraph_arc_inventory (vertices : ℕ) (keys : List ℕ)
    (bounded : ∀ key ∈ keys, key < vertices * vertices) :
    (∑ v ∈ Finset.range vertices,
      ((csrGraph vertices keys).hi v - (csrGraph vertices keys).lo v)) = keys.length := by
  calc
    _ = ∑ v ∈ Finset.range vertices,
        (lowerIndex keys ((v + 1) * vertices) - lowerIndex keys (v * vertices)) := by
      apply Finset.sum_congr rfl
      intro v member
      simp only [csrGraph, Finset.mem_range.mp member, ite_true]
    _ = _ := adjacency_interval_sum keys vertices bounded

theorem csrGraph_sorted_arc_inventory (vertices : ℕ) (darts : List (ℕ × ℕ))
    (bounded : ∀ dart ∈ darts, dart.1 < vertices ∧ dart.2 < vertices) :
    (∑ v ∈ Finset.range vertices,
      ((csrGraph vertices (sortedDartKeys vertices darts)).hi v -
        (csrGraph vertices (sortedDartKeys vertices darts)).lo v)) = darts.length := by
  rw [csrGraph_arc_inventory vertices _ (sortedDartKeys_bound vertices darts bounded),
    sortedDartKeys_length]

#print axioms csrGraph_arc_iff_dart
#print axioms csrGraph_sorted_arc_inventory

end BuyAtBulkTight.WordRam
