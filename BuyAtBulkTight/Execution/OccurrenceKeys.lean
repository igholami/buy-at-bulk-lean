import BuyAtBulkTight.Execution.IntervalOccurrenceQueries
import Mathlib.Data.List.Sort

/-!
# A sparse global occurrence index

Concatenate the base arrays into one array of length `A`. The occurrence at position
`i`, carrying label `v`, has the key `v * (A + 1) + i`. Sorting these `A` keys gives
an index for every label and every base-array interval without an array-by-label table.
The key bounds are explicit; the number of stored keys is exactly `A`.
-/

namespace BuyAtBulkTight.Execution.OccurrenceKeys

open WordRAM
open BuyAtBulkTight.Execution.IntervalOccurrence

def key (size label position : Nat) : Nat := label * (size + 1) + position

theorem key_div {size label position : Nat} (hpos : position ≤ size) :
    key size label position / (size + 1) = label := by
  apply Nat.div_eq_of_lt_le
  · unfold key
    omega
  · unfold key
    nlinarith

theorem key_mod {size label position : Nat} (hpos : position ≤ size) :
    key size label position % (size + 1) = position := by
  simp [key, Nat.add_mod, Nat.mod_eq_of_lt (show position < size + 1 by omega)]

theorem key_lt_bound {size label position maximum : Nat}
    (hlabel : label ≤ maximum) (hpos : position ≤ size) :
    key size label position < (maximum + 1) * (size + 1) := by
  have hm := Nat.mul_le_mul_right (size + 1) hlabel
  unfold key
  nlinarith

theorem key_interval_iff {size label actual position low high : Nat}
    (hpos : position ≤ size) (hhigh : high ≤ size) :
    (key size label low ≤ key size actual position ∧
      key size actual position < key size label high) ↔
    (actual = label ∧ low ≤ position ∧ position < high) := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have hdiv : key size actual position / (size + 1) = label := by
      apply Nat.div_eq_of_lt_le
      · unfold key at hlo ⊢
        omega
      · unfold key at hhi ⊢
        nlinarith
    have he : actual = label := (key_div hpos).symm.trans hdiv
    subst actual
    refine ⟨rfl, ?_, ?_⟩ <;> unfold key at hlo hhi <;> omega
  · rintro ⟨rfl, hlo, hhi⟩
    constructor <;> unfold key <;> omega

def raw (xs : List Nat) : List Nat :=
  (List.range xs.length).map fun i => key xs.length (xs.getD i 0) i

def sorted (xs : List Nat) : List Nat := (raw xs).mergeSort

@[simp] theorem raw_length (xs : List Nat) : (raw xs).length = xs.length := by simp [raw]
@[simp] theorem sorted_length (xs : List Nat) : (sorted xs).length = xs.length := by simp [sorted]

theorem raw_getElem {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    (raw xs)[i]'(by simpa using hi) = key xs.length xs[i] i := by
  simp only [raw, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ hi]

theorem raw_mem {xs : List Nat} {v : Nat} : v ∈ raw xs ↔
    ∃ i, i < xs.length ∧ key xs.length (xs.getD i 0) i = v := by
  simp only [raw, List.mem_map, List.mem_range]

theorem sorted_mem {xs : List Nat} {v : Nat} : v ∈ sorted xs ↔
    ∃ i, i < xs.length ∧ key xs.length (xs.getD i 0) i = v := by
  rw [show v ∈ sorted xs ↔ v ∈ raw xs from
    (List.mergeSort_perm (raw xs) _).mem_iff]
  exact raw_mem

theorem sorted_pairwise (xs : List Nat) : (sorted xs).Pairwise (· ≤ ·) := by
  exact (List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
    (fun a b c hab hbc => by simp at hab hbc ⊢; omega)
    (fun a b => by simp; omega) (raw xs)).imp (by simp)

theorem raw_keys_bound {xs : List Nat} {maximum : Nat}
    (hlabels : ∀ v ∈ xs, v ≤ maximum) :
    ∀ v ∈ raw xs, v < (maximum + 1) * (xs.length + 1) := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := raw_mem.mp hv
  apply key_lt_bound _ hi.le
  rw [List.getD_eq_getElem _ _ hi]
  exact hlabels _ (List.getElem_mem hi)

theorem sorted_keys_bound {xs : List Nat} {maximum : Nat}
    (hlabels : ∀ v ∈ xs, v ≤ maximum) :
    ∀ v ∈ sorted xs, v < (maximum + 1) * (xs.length + 1) := by
  intro v hv
  apply raw_keys_bound hlabels v
  exact raw_mem.mpr (sorted_mem.mp hv)

/-- No occurrence is duplicated in the index, even when labels repeat. -/
theorem raw_nodup (xs : List Nat) : (raw xs).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j he
  apply Fin.ext
  have hi : i.val < xs.length := by simpa using i.isLt
  have hj : j.val < xs.length := by simpa using j.isLt
  have hh := congrArg (fun x => x % (xs.length + 1)) he
  change (raw xs)[i.val] % (xs.length + 1) = (raw xs)[j.val] % (xs.length + 1) at hh
  rw [raw_getElem hi, raw_getElem hj, key_mod hi.le, key_mod hj.le] at hh
  exact hh

theorem sorted_nodup (xs : List Nat) : (sorted xs).Nodup :=
  (List.mergeSort_perm (raw xs) _).nodup_iff.mpr (raw_nodup xs)

/-- Decode a one-based query reply while retaining zero as the absence sentinel. -/
def decode (size answer : Nat) : Nat :=
  if answer = 0 then 0 else (answer - 1) % (size + 1) + 1

def LastPosition (xs : List Nat) (label low high answer : Nat) : Prop :=
  (answer = 0 ∧ ∀ i < xs.length, low ≤ i → i < high → xs.getD i 0 ≠ label) ∨
  (0 < answer ∧ answer - 1 < xs.length ∧ xs.getD (answer - 1) 0 = label ∧
    low ≤ answer - 1 ∧ answer - 1 < high ∧
    ∀ i < xs.length, xs.getD i 0 = label → low ≤ i → i < high → i ≤ answer - 1)

def FirstPosition (xs : List Nat) (label low high answer : Nat) : Prop :=
  (answer = 0 ∧ ∀ i < xs.length, low ≤ i → i < high → xs.getD i 0 ≠ label) ∨
  (0 < answer ∧ answer - 1 < xs.length ∧ xs.getD (answer - 1) 0 = label ∧
    low ≤ answer - 1 ∧ answer - 1 < high ∧
    ∀ i < xs.length, xs.getD i 0 = label → low ≤ i → i < high → answer - 1 ≤ i)

theorem decode_last {xs : List Nat} {label low high answer : Nat}
    (hhigh : high ≤ xs.length)
    (hresult : LastResult (sorted xs) (key xs.length label low) (key xs.length label high) answer) :
    LastPosition xs label low high (decode xs.length answer) := by
  rcases hresult with ⟨rfl, hnone⟩ | ⟨hpos, hmem, hlo, hhi, hmax⟩
  · left
    refine ⟨by simp [decode], ?_⟩
    intro i hi hil hih he
    have hmem : key xs.length (xs.getD i 0) i ∈ sorted xs := sorted_mem.mpr ⟨i, hi, rfl⟩
    have hb := (key_interval_iff hi.le hhigh).mpr ⟨he, hil, hih⟩
    have := hnone _ hmem hb.1
    omega
  · obtain ⟨i, hi, he⟩ := sorted_mem.mp hmem
    have hb := (key_interval_iff hi.le hhigh).mp (show
        key xs.length label low ≤ key xs.length (xs.getD i 0) i ∧
        key xs.length (xs.getD i 0) i < key xs.length label high by rw [he]; exact ⟨hlo, hhi⟩)
    have hd : decode xs.length answer = i + 1 := by
      simp only [decode, Nat.ne_of_gt hpos, ite_false]
      rw [← he, key_mod hi.le]
    right
    rw [hd]
    simp only [Nat.add_sub_cancel]
    refine ⟨by omega, hi, hb.1, hb.2.1, hb.2.2, ?_⟩
    intro j hj hjlabel hjlo hjhi
    have hjmem : key xs.length (xs.getD j 0) j ∈ sorted xs := sorted_mem.mpr ⟨j, hj, rfl⟩
    have hjbound := (key_interval_iff hj.le hhigh).mpr ⟨hjlabel, hjlo, hjhi⟩
    have hh := hmax _ hjmem hjbound.2
    rw [← he, hjlabel, hb.1] at hh
    unfold key at hh
    omega

theorem decode_first {xs : List Nat} {label low high answer : Nat}
    (hhigh : high ≤ xs.length)
    (hresult : FirstResult (sorted xs) (key xs.length label low) (key xs.length label high) answer) :
    FirstPosition xs label low high (decode xs.length answer) := by
  rcases hresult with ⟨rfl, hnone⟩ | ⟨hpos, hmem, hlo, hhi, hmin⟩
  · left
    refine ⟨by simp [decode], ?_⟩
    intro i hi hil hih he
    have hmem : key xs.length (xs.getD i 0) i ∈ sorted xs := sorted_mem.mpr ⟨i, hi, rfl⟩
    have hb := (key_interval_iff hi.le hhigh).mpr ⟨he, hil, hih⟩
    have := hnone _ hmem hb.1
    omega
  · obtain ⟨i, hi, he⟩ := sorted_mem.mp hmem
    have hb := (key_interval_iff hi.le hhigh).mp (show
        key xs.length label low ≤ key xs.length (xs.getD i 0) i ∧
        key xs.length (xs.getD i 0) i < key xs.length label high by rw [he]; exact ⟨hlo, hhi⟩)
    have hd : decode xs.length answer = i + 1 := by
      simp only [decode, Nat.ne_of_gt hpos, ite_false]
      rw [← he, key_mod hi.le]
    right
    rw [hd]
    simp only [Nat.add_sub_cancel]
    refine ⟨by omega, hi, hb.1, hb.2.1, hb.2.2, ?_⟩
    intro j hj hjlabel hjlo hjhi
    have hjmem : key xs.length (xs.getD j 0) j ∈ sorted xs := sorted_mem.mpr ⟨j, hj, rfl⟩
    have hjbound := (key_interval_iff hj.le hhigh).mpr ⟨hjlabel, hjlo, hjhi⟩
    have hh := hmin _ hjmem hjbound.1
    rw [← he, hjlabel, hb.1] at hh
    unfold key at hh
    omega

end BuyAtBulkTight.Execution.OccurrenceKeys
