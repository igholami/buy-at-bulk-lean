import BuyAtBulkTight.WordRam.CSRGraph
import BuyAtBulkTight.WordRam.CSRIndexProgram
import BuyAtBulkTight.WordRam.ThresholdMaskProgram
import BuyAtBulkTight.WordRam.DijkstraMachine

/-! A concrete contiguous memory layout for a unit-cost threshold search.
The Dijkstra shape follows from the actual CSR, cost, class, and mask arrays;
it is not an input oracle.  Queue capacity is the actual arc count plus one. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM MinCostFlow.LowStretch
open scoped BigOperators

def unitCSRLayout (base vertices arcs : ℕ) : DL where
  D := base + 8 * vertices + 3 * arcs
  J := 1
  A := arcs + 1
  INF := vertices + 1
  LO := base
  HI := base + vertices
  HD := base + 2 * vertices
  CS := base + 2 * vertices + arcs
  CL := base + 2 * vertices + 2 * arcs
  OK := base + 2 * vertices + 3 * arcs
  os := 1
  TS := base + 3 * vertices + 3 * arcs
  NN := vertices
  rs := 1
  MM := arcs

def unitCSRScratch (base vertices arcs : ℕ) : ℕ := base + 8 * vertices + 5 * arcs + 9

def unitCSRNodes (vertexKeys : List ℕ) (threshold : ℕ) : Finset ℕ :=
  (Finset.range vertexKeys.length).filter fun v => vertexKeys.getD v 0 ≤ threshold

def maskedCSRGraph (vertexKeys dartKeys : List ℕ) (threshold : ℕ) : AG :=
  { csrGraph vertexKeys.length dartKeys with
    ok := fun v => v < vertexKeys.length ∧ vertexKeys.getD v 0 ≤ threshold }

structure UnitCSRAt (memory : ℕ → ℕ) (base : ℕ) (vertexKeys dartKeys : List ℕ) (threshold : ℕ) : Prop where
  lows : ListAt memory base (adjacencyLows vertexKeys.length dartKeys)
  highs : ListAt memory (base + vertexKeys.length) (adjacencyHighs vertexKeys.length dartKeys)
  heads : ListAt memory (base + 2 * vertexKeys.length)
    (dartKeys.map fun key => key % vertexKeys.length)
  costs : ListAt memory (base + 2 * vertexKeys.length + dartKeys.length) (List.replicate dartKeys.length 1)
  classes : ListAt memory (base + 2 * vertexKeys.length + 2 * dartKeys.length) (List.replicate dartKeys.length 0)
  flags : ListAt memory (base + 2 * vertexKeys.length + 3 * dartKeys.length)
    (vertexKeys.map (thresholdFlag threshold))

theorem UnitCSRAt.low {memory : ℕ → ℕ} {base threshold : ℕ} {vertexKeys dartKeys : List ℕ}
    (arrays : UnitCSRAt memory base vertexKeys dartKeys threshold) (v : ℕ) (bounded : v < vertexKeys.length) :
    memory (base + v) = lowerIndex dartKeys (v * vertexKeys.length) := by
  simpa only [adjacencyLows, List.getElem_ofFn] using arrays.lows v (by simpa [adjacencyLows] using bounded)

theorem UnitCSRAt.high {memory : ℕ → ℕ} {base threshold : ℕ} {vertexKeys dartKeys : List ℕ}
    (arrays : UnitCSRAt memory base vertexKeys dartKeys threshold) (v : ℕ) (bounded : v < vertexKeys.length) :
    memory (base + vertexKeys.length + v) = lowerIndex dartKeys ((v + 1) * vertexKeys.length) := by
  simpa only [adjacencyHighs, List.getElem_ofFn] using arrays.highs v (by simpa [adjacencyHighs] using bounded)

theorem UnitCSRAt.head {memory : ℕ → ℕ} {base threshold : ℕ} {vertexKeys dartKeys : List ℕ}
    (arrays : UnitCSRAt memory base vertexKeys dartKeys threshold) (k : ℕ) (bounded : k < dartKeys.length) :
    memory (base + 2 * vertexKeys.length + k) = dartKeys.getD k 0 % vertexKeys.length := by
  rw [arrays.heads k (by simpa using bounded), List.getElem_map,
    List.getD_eq_getElem _ _ bounded]

theorem UnitCSRAt.cost {memory : ℕ → ℕ} {base threshold : ℕ} {vertexKeys dartKeys : List ℕ}
    (arrays : UnitCSRAt memory base vertexKeys dartKeys threshold) (k : ℕ) (bounded : k < dartKeys.length) :
    memory (base + 2 * vertexKeys.length + dartKeys.length + k) = 1 := by
  rw [arrays.costs k (by simpa using bounded), List.getElem_replicate]

theorem UnitCSRAt.class {memory : ℕ → ℕ} {base threshold : ℕ} {vertexKeys dartKeys : List ℕ}
    (arrays : UnitCSRAt memory base vertexKeys dartKeys threshold) (k : ℕ) (bounded : k < dartKeys.length) :
    memory (base + 2 * vertexKeys.length + 2 * dartKeys.length + k) = 0 := by
  rw [arrays.classes k (by simpa using bounded), List.getElem_replicate]

theorem UnitCSRAt.flag {memory : ℕ → ℕ} {base threshold : ℕ} {vertexKeys dartKeys : List ℕ}
    (arrays : UnitCSRAt memory base vertexKeys dartKeys threshold) (v : ℕ) (bounded : v < vertexKeys.length) :
    memory (base + 2 * vertexKeys.length + 3 * dartKeys.length + v) =
      thresholdFlag threshold (vertexKeys.getD v 0) := by
  rw [arrays.flags v (by simpa using bounded), List.getElem_map,
    List.getD_eq_getElem _ _ bounded]

theorem UnitCSRAt.graph_eq {memory : ℕ → ℕ} {base threshold : ℕ} {vertexKeys dartKeys : List ℕ}
    (arrays : UnitCSRAt memory base vertexKeys dartKeys threshold) :
    (unitCSRLayout base vertexKeys.length dartKeys.length).g memory =
      maskedCSRGraph vertexKeys dartKeys threshold := by
  unfold DL.g unitCSRLayout maskedCSRGraph csrGraph
  dsimp only
  congr 1
  · funext v
    split_ifs with bound
    · exact arrays.low v bound
    · rfl
  · funext v
    split_ifs with bound
    · exact arrays.high v bound
    · rfl
  · funext k
    split_ifs with bound
    · exact arrays.head k bound
    · rfl
  · funext k
    split_ifs with bound
    · exact arrays.cost k bound
    · rfl
  · funext v
    apply propext
    by_cases bound : v < vertexKeys.length
    · rw [arrays.flag v bound, thresholdFlag_one_iff]
    · simp only [bound, false_and]

theorem UnitCSRAt.shape {memory : ℕ → ℕ} {base threshold w : ℕ} {vertexKeys dartKeys : List ℕ}
    (arrays : UnitCSRAt memory base vertexKeys dartKeys threshold)
    (positive : 0 < vertexKeys.length)
    (bounds : ∀ key ∈ dartKeys, key < vertexKeys.length * vertexKeys.length)
    (fits : base + 8 * vertexKeys.length + 5 * dartKeys.length + 12 < 2 ^ w) :
    (unitCSRLayout base vertexKeys.length dartKeys.length).Shape w memory
      (unitCSRNodes vertexKeys threshold) := by
  let L := unitCSRLayout base vertexKeys.length dartKeys.length
  have graph := arrays.graph_eq
  have inventory : (∑ v ∈ Finset.range vertexKeys.length, L.deg memory v) = dartKeys.length := by
    simp only [DL.deg, L, graph]
    exact csrGraph_arc_inventory vertexKeys.length dartKeys bounds
  have subset : unitCSRNodes vertexKeys threshold ⊆ Finset.range vertexKeys.length :=
    Finset.filter_subset _ _
  have budget := Finset.sum_le_sum_of_subset (f := fun v => L.deg memory v) subset
  rw [inventory] at budget
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [graph]
    simp only [maskedCSRGraph, unitCSRNodes, Finset.mem_filter, Finset.mem_range]
  · intro v member
    rw [graph]
    have bound := Finset.mem_range.mp (subset member)
    exact csrGraph_intervals vertexKeys.length dartKeys v bound
  · intro k bound
    change k < dartKeys.length at bound
    simp only [unitCSRLayout, arrays.head k bound, arrays.class k bound, arrays.cost k bound]
    exact ⟨Nat.mod_lt _ positive, by omega, by omega⟩
  · intro k bound k' bound' _
    change k < dartKeys.length at bound
    change k' < dartKeys.length at bound'
    simp only [unitCSRLayout, arrays.cost k bound, arrays.cost k' bound']
  · change (∑ v ∈ unitCSRNodes vertexKeys threshold, L.deg memory v) + 1 ≤ dartKeys.length + 1
    omega
  · simp only [unitCSRLayout]
    omega
  · simp only [unitCSRLayout, PQFits, pqSize]
    omega
  · change 1 < 2 ^ w
    omega
  · change 1 < 2 ^ w
    omega
  · change 0 < vertexKeys.length + 1
    omega

theorem unitCSR_scratch (base vertices arcs : ℕ) :
    (unitCSRLayout base vertices arcs).D + pqSize 1 (arcs + 1) = unitCSRScratch base vertices arcs := by
  simp only [unitCSRLayout, unitCSRScratch, pqSize]
  omega

#print axioms UnitCSRAt.graph_eq
#print axioms UnitCSRAt.shape

end BuyAtBulkTight.WordRam
