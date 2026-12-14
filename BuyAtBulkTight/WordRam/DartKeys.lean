import BuyAtBulkTight.External.WordRAM.Std.Search
import BuyAtBulkTight.External.WordRAM.Std.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Short integer dart keys and their exact adjacency intervals.  These
definitions specify the arrays made by the sorter and lower-bound calls;
the linear `findIdx` expression is only their mathematical readout. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open scoped BigOperators

def dartKey (vertices tail head : ℕ) : ℕ := tail * vertices + head

theorem dartKey_div (vertices tail head : ℕ) (headBound : head < vertices) :
    dartKey vertices tail head / vertices = tail := by
  unfold dartKey
  apply Nat.div_eq_of_lt_le
  · omega
  · nlinarith

theorem dartKey_mod (vertices tail head : ℕ) (headBound : head < vertices) :
    dartKey vertices tail head % vertices = head := by
  simp [dartKey, Nat.add_mod, Nat.mod_eq_of_lt headBound]

theorem dartKey_lt (vertices tail head : ℕ) (tailBound : tail < vertices) (headBound : head < vertices) :
    dartKey vertices tail head < vertices * vertices := by
  have product := Nat.mul_le_mul_right vertices tailBound
  unfold dartKey
  nlinarith

theorem dartKey_interval (vertices tail head vertex : ℕ) (headBound : head < vertices) :
    (vertex * vertices ≤ dartKey vertices tail head ∧
      dartKey vertices tail head < (vertex + 1) * vertices) ↔ tail = vertex := by
  constructor
  · rintro ⟨low, high⟩
    have quotient : dartKey vertices tail head / vertices = vertex :=
      Nat.div_eq_of_lt_le low high
    rw [dartKey_div vertices tail head headBound] at quotient
    exact quotient
  · rintro rfl
    unfold dartKey
    constructor <;> nlinarith

def encodedDarts (vertices : ℕ) (darts : List (ℕ × ℕ)) : List ℕ :=
  darts.map fun dart => dartKey vertices dart.1 dart.2

def sortedDartKeys (vertices : ℕ) (darts : List (ℕ × ℕ)) : List ℕ :=
  (encodedDarts vertices darts).mergeSort

theorem sortedDartKeys_length (vertices : ℕ) (darts : List (ℕ × ℕ)) :
    (sortedDartKeys vertices darts).length = darts.length := by
  simp [sortedDartKeys, encodedDarts]

theorem sortedDartKeys_pairwise (vertices : ℕ) (darts : List (ℕ × ℕ)) :
    (sortedDartKeys vertices darts).Pairwise (· ≤ ·) :=
  (_root_.WordRAM.Std.mergeSort_sorted_perm (encodedDarts vertices darts)).1

theorem sortedDartKeys_mem (vertices : ℕ) (darts : List (ℕ × ℕ)) (key : ℕ) :
    key ∈ sortedDartKeys vertices darts ↔ ∃ dart ∈ darts, dartKey vertices dart.1 dart.2 = key := by
  unfold sortedDartKeys
  rw [(List.mergeSort_perm (encodedDarts vertices darts) _).mem_iff]
  simp only [encodedDarts, List.mem_map]

theorem sortedDartKeys_bound (vertices : ℕ) (darts : List (ℕ × ℕ))
    (bounded : ∀ dart ∈ darts, dart.1 < vertices ∧ dart.2 < vertices) :
    ∀ key ∈ sortedDartKeys vertices darts, key < vertices * vertices := by
  intro key member
  obtain ⟨dart, dartMember, rfl⟩ := (sortedDartKeys_mem vertices darts key).mp member
  exact dartKey_lt _ _ _ (bounded dart dartMember).1 (bounded dart dartMember).2

def lowerIndex (keys : List ℕ) (threshold : ℕ) : ℕ :=
  keys.findIdx (fun key => decide (threshold ≤ key))

theorem lowerIndex_le_length (keys : List ℕ) (threshold : ℕ) :
    lowerIndex keys threshold ≤ keys.length := List.findIdx_le_length

theorem lowerIndex_before (keys : List ℕ) (threshold index : ℕ)
    (before : index < lowerIndex keys threshold) : keys.getD index 0 < threshold := by
  have bounded : index < keys.length := before.trans_le (lowerIndex_le_length keys threshold)
  have absent := List.not_of_lt_findIdx before
  rw [List.getD_eq_getElem _ _ bounded]
  simpa only [decide_eq_false_iff_not, not_le] using absent

theorem lowerIndex_after (keys : List ℕ) (sorted : keys.Pairwise (· ≤ ·))
    (threshold index : ℕ) (after : lowerIndex keys threshold ≤ index) (bounded : index < keys.length) :
    threshold ≤ keys.getD index 0 := by
  have firstBound : lowerIndex keys threshold < keys.length := after.trans_lt bounded
  have first := @List.findIdx_getElem ℕ (fun key => decide (threshold ≤ key)) keys firstBound
  have firstValue : threshold ≤ keys.getD (lowerIndex keys threshold) 0 := by
    rw [List.getD_eq_getElem _ _ firstBound]
    simp only [decide_eq_true_eq] at first
    change threshold ≤ keys[lowerIndex keys threshold] at first
    exact first
  exact firstValue.trans (_root_.WordRAM.Std.getD_le_getD_of_sorted sorted after bounded)

theorem lowerIndex_eq_of_spec (keys : List ℕ) (threshold index : ℕ)
    (bounded : index ≤ keys.length)
    (before : ∀ j < index, keys.getD j 0 < threshold)
    (after : ∀ j, index ≤ j → j < keys.length → threshold ≤ keys.getD j 0) :
    index = lowerIndex keys threshold := by
  have limit := lowerIndex_le_length keys threshold
  apply Nat.le_antisymm
  · by_contra failure
    have firstBound : lowerIndex keys threshold < keys.length := by omega
    have first := @List.findIdx_getElem ℕ (fun key => decide (threshold ≤ key)) keys firstBound
    have value := before (lowerIndex keys threshold) (by omega)
    rw [List.getD_eq_getElem _ _ firstBound] at value
    simp only [decide_eq_true_eq] at first
    change threshold ≤ keys[lowerIndex keys threshold] at first
    omega
  · by_contra failure
    have value := lowerIndex_before keys threshold index (by omega)
    have opposite := after index le_rfl (by omega)
    omega

theorem lowerIndex_mono (keys : List ℕ) : Monotone (lowerIndex keys) := by
  intro first second order
  apply List.findIdx_le_findIdx
  intro key _ condition
  simp only [decide_eq_true_eq] at condition ⊢
  omega

theorem lowerIndex_zero (keys : List ℕ) : lowerIndex keys 0 = 0 := by
  cases keys <;> simp [lowerIndex, List.findIdx_cons]

theorem lowerIndex_above (keys : List ℕ) (threshold : ℕ)
    (bounded : ∀ key ∈ keys, key < threshold) : lowerIndex keys threshold = keys.length := by
  apply List.findIdx_eq_length_of_false
  intro key member
  simpa only [decide_eq_false_iff_not, not_le] using bounded key member

theorem lowerIndex_interval (keys : List ℕ) (sorted : keys.Pairwise (· ≤ ·))
    (low high index : ℕ) (bounded : index < keys.length) :
    (lowerIndex keys low ≤ index ∧ index < lowerIndex keys high) ↔
      (low ≤ keys.getD index 0 ∧ keys.getD index 0 < high) := by
  constructor
  · rintro ⟨first, second⟩
    exact ⟨lowerIndex_after keys sorted low index first bounded,
      lowerIndex_before keys high index second⟩
  · rintro ⟨first, second⟩
    constructor
    · by_contra failure
      have opposite := lowerIndex_before keys low index (by omega)
      omega
    · by_contra failure
      have opposite := lowerIndex_after keys sorted high index (by omega) bounded
      omega

theorem adjacency_interval_sum (keys : List ℕ) (vertices : ℕ)
    (bounded : ∀ key ∈ keys, key < vertices * vertices) :
    (∑ v ∈ Finset.range vertices,
      (lowerIndex keys ((v + 1) * vertices) - lowerIndex keys (v * vertices))) = keys.length := by
  have monotone : Monotone (fun v => lowerIndex keys (v * vertices)) :=
    fun _ _ order => lowerIndex_mono keys (Nat.mul_le_mul_right vertices order)
  rw [Finset.sum_range_tsub monotone vertices, lowerIndex_above keys (vertices * vertices) bounded]
  simp only [Nat.zero_mul, lowerIndex_zero, Nat.sub_zero]

#print axioms lowerIndex_eq_of_spec
#print axioms lowerIndex_interval
#print axioms adjacency_interval_sum

end BuyAtBulkTight.WordRam
