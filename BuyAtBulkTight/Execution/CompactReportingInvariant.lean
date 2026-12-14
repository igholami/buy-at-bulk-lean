import BuyAtBulkTight.Execution.CompactIntervals
import BuyAtBulkTight.Execution.LastOccurrence

/-!
# Output-count invariants for the compact reporter

These are semantic facts about the last-occurrence rule. They identify the reply of
an executed compact query with the same successor used by the path-correctness theorem,
and account for exactly one remaining output label at each iteration.
-/

namespace BuyAtBulkTight.Execution.LastOccurrence

theorem Report.unique {xs : List Nat} {next : Nat → Nat} {i : Nat} {a b : List Nat}
    (ha : Report xs next i a) (hb : Report xs next i b) : a = b := by
  induction ha generalizing b with
  | done hi =>
    cases hb with
    | done => rfl
    | step hj _ => omega
  | step hi rest ih =>
    cases hb with
    | done hj => omega
    | step _ tail => exact congrArg _ (ih tail)

end BuyAtBulkTight.Execution.LastOccurrence

namespace BuyAtBulkTight.Execution.CompactIntervals

open BuyAtBulkTight.Execution.OccurrenceKeys
open BuyAtBulkTight.Execution.LastOccurrence

theorem expand_labels_bound {base : List Nat} {ds : List Interval} {maximum : Nat}
    (hd : ∀ d ∈ ds, d.Valid base) (hbase : ∀ v ∈ base, v ≤ maximum) :
    ∀ v ∈ expand base ds, v ≤ maximum := by
  intro v hv
  obtain ⟨d, hdm, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
  have hj' : j < d.length := List.mem_range.mp hj
  have hp := (d.position_bounds (hd d hdm) hj').2.2
  rw [List.getD_eq_getElem _ _ hp]
  exact hbase _ (List.getElem_mem hp)

theorem expand_mem_base {base : List Nat} {ds : List Interval}
    (hd : ∀ d ∈ ds, d.Valid base) {v : Nat} (hv : v ∈ expand base ds) : v ∈ base := by
  obtain ⟨d, hdm, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
  have hp := (d.position_bounds (hd d hdm) (List.mem_range.mp hj)).2.2
  rw [List.getD_eq_getElem _ _ hp]
  exact List.getElem_mem hp

/-- Simplicity bounds the required output buffer by the base-array length, even when
the represented walk repeats many intervals. -/
theorem reported_length_le_base {base : List Nat} {ds : List Interval}
    (hd : ∀ d ∈ ds, d.Valid base) : (indexedErase (expand base ds)).length ≤ base.length := by
  apply (indexedErase_correct (expand base ds)).1.length_le_of_subset
  intro v hv
  exact expand_mem_base hd ((indexedErase_correct (expand base ds)).2.1.subset hv)

theorem lastLabel_index (xs : List Nat) (label : Nat) :
    LastLabel xs label (index xs xs.length label) := by
  have htable := index_valid xs xs.length
  by_cases hz : index xs xs.length label = 0
  · rw [hz]
    apply lastLabel_zero_iff.mpr
    intro hm
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    have hh := htable.latest i hi
    rw [List.getD_eq_getElem _ _ hi, he, hz] at hh
    omega
  · have hb := htable.bound label
    right
    refine ⟨by omega, by omega, htable.hit _ (by omega), by omega, by omega, ?_⟩
    intro i hi he _ _
    have hh := htable.latest i hi
    rw [he] at hh
    omega

theorem LastLabel.eq_index {xs : List Nat} {label answer : Nat}
    (h : LastLabel xs label answer) : answer = index xs xs.length label :=
  h.unique (lastLabel_index xs label)

def next (xs : List Nat) (i : Nat) : Nat := index xs xs.length (xs.getD i 0)

theorem next_spec (xs : List Nat) : NextSpec xs (next xs) :=
  (index_valid xs xs.length).nextSpec

def remaining (xs : List Nat) (i : Nat) : List Nat := erase xs (next xs) xs.length i

theorem remaining_report (xs : List Nat) (i : Nat) :
    Report xs (next xs) i (remaining xs i) := erase_report (next_spec xs) _ _ (by omega)

@[simp] theorem remaining_zero (xs : List Nat) : remaining xs 0 = indexedErase xs := rfl

theorem remaining_done {xs : List Nat} {i : Nat} (hi : xs.length ≤ i) :
    remaining xs i = [] := (remaining_report xs i).eq_nil_of_ge hi

theorem remaining_step {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    remaining xs i = xs.getD i 0 :: remaining xs (next xs i) :=
  (remaining_report xs i).unique (Report.step hi (remaining_report xs (next xs i)))

/-- `k` labels have been written and the exact remaining output is attached to that prefix. -/
def PrefixValid (xs : List Nat) (i k : Nat) : Prop :=
  k ≤ (indexedErase xs).length ∧
    indexedErase xs = (indexedErase xs).take k ++ remaining xs i

theorem prefix_initial (xs : List Nat) : PrefixValid xs 0 0 := by
  simp [PrefixValid]

theorem prefix_step {xs : List Nat} {i k : Nat} (hp : PrefixValid xs i k)
    (hi : i < xs.length) :
    ∃ hk : k < (indexedErase xs).length,
      (indexedErase xs)[k] = xs.getD i 0 ∧ PrefixValid xs (next xs i) (k + 1) := by
  obtain ⟨hk, he⟩ := hp
  have hrem := remaining_step hi
  have hlen := congrArg List.length he
  simp only [List.length_append, List.length_take, Nat.min_eq_left hk, hrem,
    List.length_cons] at hlen
  have hlt : k < (indexedErase xs).length := by omega
  have hvalue : (indexedErase xs)[k] = xs.getD i 0 := by
    rw [← List.getD_eq_getElem _ 0 hlt]
    conv_lhs => rw [he]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp [Nat.min_eq_left hk, hrem]
  refine ⟨hlt, hvalue, by omega, ?_⟩
  rw [List.take_add_one, List.getElem?_eq_getElem hlt, hvalue]
  simpa only [Option.toList_some, List.append_assoc, List.singleton_append, hrem] using he

theorem prefix_done {xs : List Nat} {i k : Nat} (hp : PrefixValid xs i k)
    (hi : xs.length ≤ i) : k = (indexedErase xs).length := by
  obtain ⟨hk, he⟩ := hp
  rw [remaining_done hi, List.append_nil] at he
  have hh := congrArg List.length he
  simp only [List.length_take, Nat.min_eq_left hk] at hh
  omega

end BuyAtBulkTight.Execution.CompactIntervals
