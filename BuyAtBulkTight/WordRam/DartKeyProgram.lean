import BuyAtBulkTight.WordRam.DartKeys

/-! The actual two-word dart records are encoded into sortable word keys.
Both endpoints are read from memory; the inverse head decoder is another
linear pass over the sorted keys. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def dartRecords (darts : List (ℕ × ℕ)) : List ℕ :=
  List.ofFn fun k : Fin (2 * darts.length) =>
    if k.val % 2 = 0 then (darts.getD (k.val / 2) (0, 0)).1
    else (darts.getD (k.val / 2) (0, 0)).2

theorem dartRecords_length (darts : List (ℕ × ℕ)) :
    (dartRecords darts).length = 2 * darts.length := List.length_ofFn

theorem dartRecords_tail (darts : List (ℕ × ℕ)) (index : ℕ) (bounded : index < darts.length) :
    (dartRecords darts)[2 * index]'(by rw [dartRecords_length]; omega) = darts[index].1 := by
  simp only [dartRecords, List.getElem_ofFn, show (2 * index) % 2 = 0 by omega,
    show (2 * index) / 2 = index by omega, ite_true, List.getD_eq_getElem _ _ bounded]

theorem dartRecords_head (darts : List (ℕ × ℕ)) (index : ℕ) (bounded : index < darts.length) :
    (dartRecords darts)[2 * index + 1]'(by rw [dartRecords_length]; omega) = darts[index].2 := by
  simp only [dartRecords, List.getElem_ofFn, show (2 * index + 1) % 2 = 1 by omega,
    show (2 * index + 1) / 2 = index by omega, Nat.one_ne_zero, ite_false,
    List.getD_eq_getElem _ _ bounded]

wram_def encodeDartKeys (records, output, count, vertices) {
  for i in 0 .. count {
    mem[output + i] := mem[records + 2 * i] * vertices + mem[records + 2 * i + 1]
  }
  return 0
}

def encodeDartKeysSpec (w : ℕ) : Spec (List (ℕ × ℕ) × List ℕ × ℕ) where
  pre := fun (darts, old, vertices) args => ⨆ (records : ℕ) (output : ℕ),
    ⌜args = [records, output, darts.length, vertices] ∧ old.length = darts.length ∧
      (∀ dart ∈ darts, dart.1 < vertices ∧ dart.2 < vertices) ∧
      vertices * vertices < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list records (dartRecords darts) * Assn.list output old
  post := fun (darts, _, vertices) args value => ⨆ (records : ℕ) (output : ℕ),
    ⌜args = [records, output, darts.length, vertices] ∧ value = 0⌝ *
      Assn.list records (dartRecords darts) * Assn.list output (encodedDarts vertices darts)

theorem encodeDartKeys_meets {w : ℕ} {program : Program} {entry : ℕ}
    (placed : program.procs[entry]? = some encodeDartKeys) :
    Meets w program entry ((encodeDartKeysSpec w).withCost fun x _ => 60 * x.1.length + 50) := by
  sep_enter ⟨darts, old, vertices⟩
  have oldLength : old.length = darts.length := by assumption
  have bounds : ∀ dart ∈ darts, dart.1 < vertices ∧ dart.2 < vertices := by assumption
  have square : vertices * vertices < 2 ^ w := by assumption
  have recordLength := dartRecords_length darts
  have outputLength : (encodedDarts vertices darts).length = darts.length := by simp [encodedDarts]
  sep_for fun i => ⟨[records, output, darts.length, vertices, i], i ≤ darts.length,
    45 * (darts.length - i) + 10,
    [Assn.list records (dartRecords darts),
      Assn.list output ((encodedDarts vertices darts).take i ++ old.drop i)]⟩
  · have entryBounds := bounds darts[i] (List.getElem_mem hhi)
    have keyBound := (dartKey_lt vertices darts[i].1 darts[i].2 entryBounds.1 entryBounds.2).trans square
    have tailIndex : 2 * i < (dartRecords darts).length := by omega
    have headIndex : 2 * i + 1 < (dartRecords darts).length := by omega
    have tailValue := dartRecords_tail darts i hhi
    have headValue := dartRecords_head darts i hhi
    have recordKeyBound : (dartRecords darts)[2 * i] * vertices + (dartRecords darts)[2 * i + 1] < 2 ^ w := by
      rw [tailValue, headValue]
      exact keyBound
    have bufferLength : ((encodedDarts vertices darts).take i ++ old.drop i).length = darts.length := by
      simp only [List.length_append, List.length_take, List.length_drop, outputLength, oldLength]
      omega
    unfold dartKey at keyBound
    sep_run
    all_goals first
      | omega
      | (apply Std.set_take_append_drop (by omega) (by omega)
         simp_all only [encodedDarts, List.getElem_map, dartKey, tailValue, headValue])
  · sep_run
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]

wram_def decodeDartHeads (keys, heads, count, vertices) {
  for i in 0 .. count { mem[heads + i] := mem[keys + i] % vertices }
  return 0
}

def decodeDartHeadsSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (keys, old, vertices) args => ⨆ (source : ℕ) (heads : ℕ),
    ⌜args = [source, heads, keys.length, vertices] ∧ old.length = keys.length ∧ 0 < vertices ∧ 1 < 2 ^ w⌝ *
      Assn.list source keys * Assn.list heads old
  post := fun (keys, _, vertices) args value => ⨆ (source : ℕ) (heads : ℕ),
    ⌜args = [source, heads, keys.length, vertices] ∧ value = 0⌝ *
      Assn.list source keys * Assn.list heads (keys.map fun key => key % vertices)

theorem decodeDartHeads_meets {w : ℕ} {program : Program} {entry : ℕ}
    (placed : program.procs[entry]? = some decodeDartHeads) :
    Meets w program entry ((decodeDartHeadsSpec w).withCost fun x _ => 30 * x.1.length + 30) := by
  sep_enter ⟨keys, old, vertices⟩
  have oldLength : old.length = keys.length := by assumption
  sep_for fun i => ⟨[source, heads, keys.length, vertices, i], i ≤ keys.length,
    20 * (keys.length - i) + 10,
    [Assn.list source keys,
      Assn.list heads ((keys.map fun key => key % vertices).take i ++ old.drop i)]⟩
  · have bufferLength : ((keys.map fun key => key % vertices).take i ++ old.drop i).length = keys.length := by
      simp only [List.length_append, List.length_take, List.length_map, List.length_drop, oldLength]
      omega
    sep_run
    apply Std.set_take_append_drop (by simpa only [List.length_map] using hhi)
      (by simp only [List.length_map]; omega)
    simp only [List.getElem_map]
  · sep_run
    rw [List.take_of_length_le (by simp only [List.length_map]; omega),
      List.drop_of_length_le (by omega), List.append_nil]

#print axioms encodeDartKeys_meets
#print axioms decodeDartHeads_meets

end BuyAtBulkTight.WordRam
