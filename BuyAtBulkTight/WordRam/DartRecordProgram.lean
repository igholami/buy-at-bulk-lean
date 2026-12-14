import BuyAtBulkTight.WordRam.DartKeyProgram

/-! A charged inverse of the sortable dart encoding.  The actual program
reads one encoded word and writes the two endpoint words used by the native
flow input builder.  Sorting changes only the dart order. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def decodedDarts (vertices : ℕ) (keys : List ℕ) : List (ℕ × ℕ) :=
  keys.map fun key => (key / vertices, key % vertices)

theorem decodedDarts_length (vertices : ℕ) (keys : List ℕ) :
    (decodedDarts vertices keys).length = keys.length := by simp [decodedDarts]

theorem decodedDarts_encoded (vertices : ℕ) (darts : List (ℕ × ℕ))
    (bounds : ∀ dart ∈ darts, dart.2 < vertices) :
    decodedDarts vertices (encodedDarts vertices darts) = darts := by
  unfold decodedDarts encodedDarts
  rw [List.map_map]
  calc
    List.map ((fun key => (key / vertices, key % vertices)) ∘
        fun dart : ℕ × ℕ => dartKey vertices dart.1 dart.2) darts = darts.map id := by
      apply List.map_congr_left
      intro dart member
      exact Prod.ext (dartKey_div vertices dart.1 dart.2 (bounds dart member))
        (dartKey_mod vertices dart.1 dart.2 (bounds dart member))
    _ = darts := List.map_id darts

theorem decodedDarts_sorted_perm (vertices : ℕ) (darts : List (ℕ × ℕ))
    (bounds : ∀ dart ∈ darts, dart.2 < vertices) :
    (decodedDarts vertices (sortedDartKeys vertices darts)).Perm darts := by
  have perm := (List.mergeSort_perm (encodedDarts vertices darts) (fun a b => decide (a ≤ b))).map
    (fun key => (key / vertices, key % vertices))
  change (decodedDarts vertices (sortedDartKeys vertices darts)).Perm
    (decodedDarts vertices (encodedDarts vertices darts)) at perm
  rwa [decodedDarts_encoded vertices darts bounds] at perm

theorem decodedDarts_bounds (vertices : ℕ) (keys : List ℕ) (positive : 0 < vertices)
    (bounds : ∀ key ∈ keys, key < vertices * vertices) :
    ∀ dart ∈ decodedDarts vertices keys, dart.1 < vertices ∧ dart.2 < vertices := by
  intro dart member
  obtain ⟨key, keyMember, rfl⟩ := List.mem_map.mp member
  exact ⟨(Nat.div_lt_iff_lt_mul positive).mpr (bounds key keyMember), Nat.mod_lt _ positive⟩

theorem decodedDartRecords_get (vertices : ℕ) (keys : List ℕ) (index : ℕ)
    (bounded : index < 2 * keys.length) :
    (dartRecords (decodedDarts vertices keys))[index]'(by
      rw [dartRecords_length, decodedDarts_length]; exact bounded) =
      if index % 2 = 0 then keys[index / 2]'(by omega) / vertices
      else keys[index / 2]'(by omega) % vertices := by
  have half : index / 2 < (decodedDarts vertices keys).length := by
    rw [decodedDarts_length]
    omega
  simp only [dartRecords, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ half]
  simp only [decodedDarts, List.getElem_map]

wram_def decodeDartRecords (keys, output, count, vertices) {
  words := 2 * count
  for index in 0 .. words {
    if index % 2 == 0 {
      mem[output + index] := mem[keys + index / 2] / vertices
    } else {
      mem[output + index] := mem[keys + index / 2] % vertices
    }
  }
  return 0
}

def decodeDartRecordsSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (keys, old, vertices) args => ⨆ (source : ℕ) (output : ℕ),
    ⌜args = [source, output, keys.length, vertices] ∧ old.length = 2 * keys.length ∧
      0 < vertices ∧ 2 * keys.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list source keys * Assn.list output old
  post := fun (keys, _, vertices) args value => ⨆ (source : ℕ) (output : ℕ),
    ⌜args = [source, output, keys.length, vertices] ∧ value = 0⌝ *
      Assn.list source keys * Assn.list output (dartRecords (decodedDarts vertices keys))

theorem decodeDartRecords_meets {w : ℕ} {program : Program} {entry : ℕ}
    (placed : program.procs[entry]? = some decodeDartRecords) :
    Meets w program entry ((decodeDartRecordsSpec w).withCost fun x _ => 120 * x.1.length + 60) := by
  sep_enter ⟨keys, old, vertices⟩
  have oldLength : old.length = 2 * keys.length := by assumption
  have recordLength : (dartRecords (decodedDarts vertices keys)).length = 2 * keys.length := by
    rw [dartRecords_length, decodedDarts_length]
  sep_run
  sep_for fun index => ⟨[source, output, keys.length, vertices, 2 * keys.length, index],
    index ≤ 2 * keys.length, 45 * (2 * keys.length - index) + 10,
    [Assn.list source keys, Assn.list output
      ((dartRecords (decodedDarts vertices keys)).take index ++ old.drop index)]⟩
  · have half : index / 2 < keys.length := by omega
    have bufferLength :
        ((dartRecords (decodedDarts vertices keys)).take index ++ old.drop index).length =
          2 * keys.length := by
      simp only [List.length_append, List.length_take, List.length_drop, oldLength, recordLength]
      omega
    have value := decodedDartRecords_get vertices keys index (by omega)
    have quotient := Nat.div_le_self keys[index / 2] vertices
    sep_run
    all_goals first
      | omega
      | (apply Std.set_take_append_drop (by omega) (by omega); simp_all only [value, ite_true, ite_false])
  · sep_run
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]

def dartRecordProgram : Program := ⟨[decodeDartRecords]⟩

theorem dartRecordProgram_meets (w : ℕ) :
    Meets w dartRecordProgram 0 ((decodeDartRecordsSpec w).withCost fun x _ => 120 * x.1.length + 60) :=
  decodeDartRecords_meets (by rfl)

theorem dartRecordProgram_deterministic : dartRecordProgram.IsDeterministic := by
  simp [dartRecordProgram, Program.IsDeterministic, decodeDartRecords, forRange, forUp, Stmt.NoRand]

#print axioms decodedDarts_encoded
#print axioms dartRecordProgram_meets

end BuyAtBulkTight.WordRam
