import BuyAtBulkTight.Execution.OccurrenceKeys

/-!
# Uniform word bounds for the sparse occurrence index

For the standard encoding `maximum :: labels`, word-size constant 2 suffices for
all encoded keys and all addresses of an input array, key array, and equally sized
merge-sort buffer. The estimates include both array length and the largest label;
no relation between those two quantities is assumed.
-/

namespace BuyAtBulkTight.Execution.OccurrenceKeys

open WordRAM

private theorem fold_max_le (maximum : Nat) (xs : List Nat)
    (hlabels : ∀ v ∈ xs, v ≤ maximum) : xs.foldr max 0 ≤ maximum := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨hlabels x (by simp), ih (fun v hv => hlabels v (by simp [hv]))⟩

theorem square_lt_word_capacity (maximum : Nat) (xs : List Nat)
    (hlabels : ∀ v ∈ xs, v ≤ maximum) :
    (xs.length + maximum + 3) ^ 2 < 2 ^ wordSize 2 (maximum :: xs) := by
  have hm : (maximum :: xs).foldr max 0 = maximum := by
    simp [Nat.max_eq_left (fold_max_le maximum xs hlabels)]
  have hb := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : Nat))
    (xs.length + maximum + 3)
  simp only [wordSize, List.length_cons, hm]
  rw [show xs.length + 1 + maximum + 2 = xs.length + maximum + 3 by omega]
  rw [show 2 * (Nat.log 2 (xs.length + maximum + 3) + 1) =
    (Nat.log 2 (xs.length + maximum + 3) + 1) * 2 by omega, pow_mul, pow_two]
  simp only [Nat.succ_eq_add_one] at hb
  nlinarith

theorem index_capacity_fits (maximum : Nat) (xs : List Nat)
    (hlabels : ∀ v ∈ xs, v ≤ maximum) :
    (maximum + 1) * (xs.length + 1) < 2 ^ wordSize 2 (maximum :: xs) := by
  have hh := square_lt_word_capacity maximum xs hlabels
  nlinarith

theorem three_array_frontier_fits (maximum : Nat) (xs : List Nat)
    (hlabels : ∀ v ∈ xs, v ≤ maximum) :
    3 * xs.length + 1 < 2 ^ wordSize 2 (maximum :: xs) := by
  have hh := square_lt_word_capacity maximum xs hlabels
  have ht := Nat.mul_le_mul_right (xs.length + maximum + 3)
    (show 3 ≤ xs.length + maximum + 3 by omega)
  rw [pow_two] at hh
  omega

theorem encoded_endpoint_fits {maximum : Nat} {xs : List Nat}
    (hlabels : ∀ v ∈ xs, v ≤ maximum) {label position : Nat}
    (hlabel : label ≤ maximum) (hposition : position ≤ xs.length) :
    key xs.length label position < 2 ^ wordSize 2 (maximum :: xs) :=
  (key_lt_bound hlabel hposition).trans (index_capacity_fits maximum xs hlabels)

theorem sorted_keys_fit (maximum : Nat) (xs : List Nat)
    (hlabels : ∀ v ∈ xs, v ≤ maximum) :
    ∀ v ∈ sorted xs, v < 2 ^ wordSize 2 (maximum :: xs) :=
  fun v hv => (sorted_keys_bound hlabels v hv).trans (index_capacity_fits maximum xs hlabels)

/-- The standard initial state contains only words, including every supplied label.
The machine's `Runs.wordsOk` theorem consequently applies to every executed phase. -/
theorem encoded_initial_words (maximum : Nat) (xs : List Nat)
    (hlabels : ∀ v ∈ xs, v ≤ maximum) :
    WordsOk (wordSize 2 (maximum :: xs))
      {mem := initMem (maximum :: xs), regs := fun _ => 0, pos := 0} := by
  constructor
  · intro _
    exact Nat.two_pow_pos _
  · intro i
    change (maximum :: xs).getD i 0 < _
    by_cases hi : i < (maximum :: xs).length
    · rw [List.getD_eq_getElem _ _ hi]
      have hm : (maximum :: xs)[i] ≤ maximum := by
        have hv := List.getElem_mem hi
        rcases List.mem_cons.mp hv with he | he
        · exact he.le
        · exact hlabels _ he
      have hh := index_capacity_fits maximum xs hlabels
      have ht := Nat.mul_le_mul_left (maximum + 1) (show 1 ≤ xs.length + 1 by omega)
      simp only [Nat.mul_one] at ht
      omega
    · rw [List.getD_eq_default _ _ (by omega)]
      exact Nat.two_pow_pos _

end BuyAtBulkTight.Execution.OccurrenceKeys
