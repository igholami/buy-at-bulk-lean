import BuyAtBulkTight.WordRam.CSRMemory
import BuyAtBulkTight.WordRam.NativeUnitInit

/-! Read the arrays actually written by the initializer.  These equations
derive the cost/class/mask graph, empty run stamps, and queue header needed
by the verified Dijkstra procedures. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM MinCostFlow.LowStretch

structure CSRTopologyAt (memory : ℕ → ℕ) (base vertices : ℕ) (dartKeys : List ℕ) : Prop where
  lows : ListAt memory base (adjacencyLows vertices dartKeys)
  highs : ListAt memory (base + vertices) (adjacencyHighs vertices dartKeys)
  heads : ListAt memory (base + 2 * vertices) (dartKeys.map fun key => key % vertices)

theorem CSRTopologyAt.congr {first second : ℕ → ℕ} {base vertices : ℕ} {dartKeys : List ℕ}
    (arrays : CSRTopologyAt first base vertices dartKeys)
    (same : ∀ address < base + 2 * vertices + dartKeys.length, second address = first address) :
    CSRTopologyAt second base vertices dartKeys := by
  refine ⟨?_, ?_, ?_⟩
  · intro i bound
    have bounded : i < vertices := by simpa [adjacencyLows] using bound
    rw [same _ (by omega)]
    exact arrays.lows i bound
  · intro i bound
    have bounded : i < vertices := by simpa [adjacencyHighs] using bound
    rw [same _ (by omega)]
    exact arrays.highs i bound
  · intro i bound
    have bounded : i < dartKeys.length := by simpa using bound
    rw [same _ (by omega)]
    exact arrays.heads i bound

theorem unitInitialWord_cost (vertexKeys : List ℕ) (arcs threshold k : ℕ) (bound : k < arcs) :
    unitInitialWord vertexKeys arcs threshold k = 1 := by
  simp only [unitInitialWord, bound, ite_true]

theorem unitInitialWord_class (vertexKeys : List ℕ) (arcs threshold k : ℕ) (bound : k < arcs) :
    unitInitialWord vertexKeys arcs threshold (arcs + k) = 0 := by
  simp only [unitInitialWord, show ¬ arcs + k < arcs by omega,
    show arcs + k < 2 * arcs by omega, ite_false, ite_true]

theorem unitInitialWord_flag (vertexKeys : List ℕ) (arcs threshold v : ℕ) (bound : v < vertexKeys.length) :
    unitInitialWord vertexKeys arcs threshold (2 * arcs + v) = thresholdFlag threshold (vertexKeys.getD v 0) := by
  simp only [unitInitialWord, show ¬ 2 * arcs + v < arcs by omega,
    show ¬ 2 * arcs + v < 2 * arcs by omega,
    show 2 * arcs + v < 2 * arcs + vertexKeys.length by omega, ite_false, ite_true,
    Nat.add_sub_cancel_left]

theorem unitInitialWord_state (vertexKeys : List ℕ) (arcs threshold j : ℕ)
    (bound : j < 5 * vertexKeys.length) :
    unitInitialWord vertexKeys arcs threshold (2 * arcs + vertexKeys.length + j) = 0 := by
  unfold unitInitialWord
  split_ifs <;> omega

theorem unitInitialWord_header (vertexKeys : List ℕ) (arcs threshold : ℕ) :
    unitInitialWord vertexKeys arcs threshold (2 * arcs + 6 * vertexKeys.length) = 1 ∧
      unitInitialWord vertexKeys arcs threshold (2 * arcs + 6 * vertexKeys.length + 1) = arcs + 1 ∧
      unitInitialWord vertexKeys arcs threshold (2 * arcs + 6 * vertexKeys.length + 2) = vertexKeys.length + 1 := by
  unfold unitInitialWord
  constructor
  · split_ifs <;> omega
  · constructor <;> split_ifs <;> omega

theorem unitInitialWords_read {memory : ℕ → ℕ} {output arcs threshold : ℕ} {vertexKeys : List ℕ}
    (words : ListAt memory output (unitInitialWords vertexKeys arcs threshold)) (index : ℕ)
    (bound : index < unitInitLength vertexKeys.length arcs) :
    memory (output + index) = unitInitialWord vertexKeys arcs threshold index := by
  rw [words index (by rw [unitInitialWords_length]; exact bound)]
  simp only [unitInitialWords, List.getElem_ofFn]

theorem unitInitialWords_arrays {memory : ℕ → ℕ} {base threshold : ℕ} {vertexKeys dartKeys : List ℕ}
    (topology : CSRTopologyAt memory base vertexKeys.length dartKeys)
    (initialized : ListAt memory (base + 2 * vertexKeys.length + dartKeys.length)
      (unitInitialWords vertexKeys dartKeys.length threshold)) :
    UnitCSRAt memory base vertexKeys dartKeys threshold := by
  refine ⟨topology.lows, topology.highs, topology.heads, ?_, ?_, ?_⟩
  · intro k bound
    have bounded : k < dartKeys.length := by simpa using bound
    rw [unitInitialWords_read initialized k (by unfold unitInitLength; omega),
      unitInitialWord_cost _ _ _ _ bounded, List.getElem_replicate]
  · intro k bound
    have bounded : k < dartKeys.length := by simpa using bound
    have address : base + 2 * vertexKeys.length + 2 * dartKeys.length + k =
        base + 2 * vertexKeys.length + dartKeys.length + (dartKeys.length + k) := by omega
    rw [address, unitInitialWords_read initialized (dartKeys.length + k) (by unfold unitInitLength; omega),
      unitInitialWord_class _ _ _ _ bounded, List.getElem_replicate]
  · intro v bound
    have bounded : v < vertexKeys.length := by simpa using bound
    have address : base + 2 * vertexKeys.length + 3 * dartKeys.length + v =
        base + 2 * vertexKeys.length + dartKeys.length + (2 * dartKeys.length + v) := by omega
    rw [address, unitInitialWords_read initialized (2 * dartKeys.length + v) (by unfold unitInitLength; omega),
      unitInitialWord_flag _ _ _ _ bounded, List.getElem_map, List.getD_eq_getElem _ _ bounded]

theorem unitInitialWords_header {memory : ℕ → ℕ} {base threshold : ℕ} {vertexKeys dartKeys : List ℕ}
    (initialized : ListAt memory (base + 2 * vertexKeys.length + dartKeys.length)
      (unitInitialWords vertexKeys dartKeys.length threshold)) :
    let L := unitCSRLayout base vertexKeys.length dartKeys.length
    memory L.D = 1 ∧ memory (L.D + 1) = dartKeys.length + 1 ∧ memory (L.D + 2) = vertexKeys.length + 1 := by
  have header := unitInitialWord_header vertexKeys dartKeys.length threshold
  dsimp only [unitCSRLayout]
  have address (j : ℕ) : base + 8 * vertexKeys.length + 3 * dartKeys.length + j =
      base + 2 * vertexKeys.length + dartKeys.length + (2 * dartKeys.length + 6 * vertexKeys.length + j) := by omega
  constructor
  · rw [← Nat.add_zero (base + 8 * vertexKeys.length + 3 * dartKeys.length), address 0, Nat.add_zero,
      unitInitialWords_read initialized _ (by unfold unitInitLength; omega)]
    exact header.1
  · constructor
    · rw [address 1, unitInitialWords_read initialized _ (by unfold unitInitLength; omega)]
      exact header.2.1
    · rw [address 2, unitInitialWords_read initialized _ (by unfold unitInitLength; omega)]
      exact header.2.2

theorem unitInitialWords_stamps {memory : ℕ → ℕ} {base threshold : ℕ} {vertexKeys dartKeys : List ℕ}
    (initialized : ListAt memory (base + 2 * vertexKeys.length + dartKeys.length)
      (unitInitialWords vertexKeys dartKeys.length threshold)) :
    let L := unitCSRLayout base vertexKeys.length dartKeys.length
    ∀ v < vertexKeys.length, memory (L.TS + v) = 0 ∧ memory (L.TS + 2 * vertexKeys.length + v) = 0 := by
  dsimp only [unitCSRLayout]
  intro v bound
  have first : base + 3 * vertexKeys.length + 3 * dartKeys.length + v =
      base + 2 * vertexKeys.length + dartKeys.length + (2 * dartKeys.length + vertexKeys.length + v) := by omega
  have second : base + 3 * vertexKeys.length + 3 * dartKeys.length + 2 * vertexKeys.length + v =
      base + 2 * vertexKeys.length + dartKeys.length +
        (2 * dartKeys.length + vertexKeys.length + (2 * vertexKeys.length + v)) := by omega
  constructor
  · rw [first, unitInitialWords_read initialized _ (by unfold unitInitLength; omega)]
    exact unitInitialWord_state _ _ _ _ (by omega)
  · rw [second, unitInitialWords_read initialized _ (by unfold unitInitLength; omega)]
    exact unitInitialWord_state _ _ _ _ (by omega)

def unitInitSnapshot (memory : ℕ → ℕ) (vertexKeys : List ℕ) (arcs threshold source output : ℕ) : UnitInitInput where
  keys := vertexKeys
  old := List.ofFn fun i : Fin (unitInitLength vertexKeys.length arcs) => memory (output + i.val)
  arcs := arcs
  threshold := threshold
  source := source
  output := output

theorem unitInitSnapshot_pre {memory : ℕ → ℕ} {vertexKeys : List ℕ} {w arcs threshold source output : ℕ}
    (keysAt : ListAt memory source vertexKeys) (separated : source + vertexKeys.length ≤ output)
    (space : output + unitInitLength vertexKeys.length arcs < 2 ^ w)
    (memoryWords : ∀ a, memory a < 2 ^ w) :
    (nativeUnitInitC w (unitInitSnapshot memory vertexKeys arcs threshold source output)).pre
      [source, output, vertexKeys.length, arcs, threshold] memory := by
  dsimp only [nativeUnitInitC, unitInitSnapshot, UnitInitInput.args]
  refine ⟨rfl, keysAt, ?_, List.length_ofFn, by omega, ?_, by omega, ?_, memoryWords⟩
  · intro i bound
    simp only [unitInitSnapshot, List.getElem_ofFn]
  · apply NativeArrays.intervals_disjoint
    left
    exact separated
  · simp only [unitInitSnapshot, List.length_ofFn]
    omega

#print axioms unitInitialWords_arrays
#print axioms unitInitialWords_stamps
#print axioms unitInitSnapshot_pre

end BuyAtBulkTight.WordRam
