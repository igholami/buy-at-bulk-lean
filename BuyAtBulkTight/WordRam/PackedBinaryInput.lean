import BuyAtBulkTight.WordRam.BinaryInputScan

/-! Packed MSB-first binary input.  The original bit length is retained even
when leading digits are zero.  Only the last packed word is padded, on its
low-bit side; padding does not change the original length or represented value.
The scanner's one-digit-per-word representation is the exact decoded string. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

theorem BinaryDigits.drop {bits : List ℕ} (digits : BinaryDigits bits) (i : ℕ) :
    BinaryDigits (bits.drop i) := by
  intro b member
  exact digits b (List.mem_of_mem_drop member)

theorem BinaryDigits.append {left right : List ℕ} (hl : BinaryDigits left)
    (hr : BinaryDigits right) : BinaryDigits (left ++ right) := by
  intro b member
  rcases List.mem_append.mp member with member | member
  · exact hl b member
  · exact hr b member

theorem binaryDigits_zeros (length : ℕ) : BinaryDigits (List.replicate length 0) := by
  intro b member
  have zero := List.eq_of_mem_replicate member
  omega

theorem binaryValue_lt_pow (bits : List ℕ) (digits : BinaryDigits bits) :
    binaryValue bits < 2 ^ bits.length :=
  Nat.size_le.mp (binaryValue_size_le bits digits)

@[simp] theorem binaryValue_singleton (b : ℕ) : binaryValue [b] = b := by
  simp [binaryValue, appendBit]

theorem fold_appendBit (bits : List ℕ) (initial : ℕ) :
    bits.foldl appendBit initial = initial * 2 ^ bits.length + binaryValue bits := by
  induction bits generalizing initial with
  | nil => simp [binaryValue]
  | cons b bits ih =>
    change bits.foldl appendBit (appendBit initial b) =
      initial * 2 ^ (bits.length + 1) + bits.foldl appendBit (appendBit 0 b)
    rw [ih, ih, pow_succ]
    simp only [appendBit, Nat.mul_zero, Nat.zero_add]
    ring

theorem binaryValue_append (left right : List ℕ) :
    binaryValue (left ++ right) = binaryValue left * 2 ^ right.length + binaryValue right := by
  unfold binaryValue
  rw [List.foldl_append, fold_appendBit]
  rfl

theorem binaryValue_digit (bits : List ℕ) (digits : BinaryDigits bits)
    (i : ℕ) (index : i < bits.length) :
    binaryValue bits / 2 ^ (bits.length - 1 - i) % 2 = bits[i] := by
  have split := List.take_append_drop (i + 1) bits
  rw [List.take_add_one, List.getElem?_eq_getElem index] at split
  simp only [Option.toList_some] at split
  have value := congrArg binaryValue split
  rw [binaryValue_append, binaryValue_append, List.length_singleton, pow_one,
    binaryValue_singleton] at value
  have tailBound := binaryValue_lt_pow (bits.drop (i + 1)) (digits.drop (i + 1))
  have tailLength : (bits.drop (i + 1)).length = bits.length - 1 - i := by
    simp only [List.length_drop]
    omega
  have digit := digits bits[i] (List.getElem_mem index)
  rw [← tailLength, ← value, Nat.add_comm,
    Nat.mul_comm (binaryValue (bits.take i) * 2 + bits[i]),
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt tailBound, Nat.zero_add]
  omega

def packedWordCount (width length : ℕ) : ℕ := (length + width - 1) / width

def packedBlock (width : ℕ) (bits : List ℕ) (block : ℕ) : List ℕ :=
  let actual := (bits.drop (width * block)).take width
  actual ++ List.replicate (width - actual.length) 0

def packBinary (width : ℕ) (bits : List ℕ) : List ℕ :=
  List.ofFn fun j : Fin (packedWordCount width bits.length) => binaryValue (packedBlock width bits j.val)

def unpackBinary (width : ℕ) (words : List ℕ) (length : ℕ) : List ℕ :=
  List.ofFn fun i : Fin length => words.getD (i.val / width) 0 / 2 ^ (width - 1 - i.val % width) % 2

@[simp] theorem packedBlock_length (width : ℕ) (bits : List ℕ) (block : ℕ) :
    (packedBlock width bits block).length = width := by
  simp only [packedBlock, List.length_append, List.length_replicate, List.length_take, List.length_drop]
  omega

theorem packedBlock_digits (width : ℕ) (bits : List ℕ) (digits : BinaryDigits bits) (block : ℕ) :
    BinaryDigits (packedBlock width bits block) :=
  ((digits.drop (width * block)).take width).append (binaryDigits_zeros _)

@[simp] theorem packBinary_length (width : ℕ) (bits : List ℕ) :
    (packBinary width bits).length = packedWordCount width bits.length := by simp [packBinary]

@[simp] theorem unpackBinary_length (width : ℕ) (words : List ℕ) (length : ℕ) :
    (unpackBinary width words length).length = length := by simp [unpackBinary]

theorem packBinary_words (width : ℕ) (bits : List ℕ) (digits : BinaryDigits bits) :
    ∀ word ∈ packBinary width bits, word < 2 ^ width := by
  intro word member
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
  simpa only [packedBlock_length] using
    binaryValue_lt_pow (packedBlock width bits j.val) (packedBlock_digits width bits digits j.val)

theorem packedWordCount_covers (width length : ℕ) (positive : 0 < width) :
    length ≤ width * packedWordCount width length := by
  have remainder := Nat.mod_lt (length + width - 1) positive
  have identity := Nat.mod_add_div (length + width - 1) width
  unfold packedWordCount
  omega

theorem packedWordCount_padding (width length : ℕ) (positive : 0 < width) :
    width * packedWordCount width length - length < width := by
  have upper := Nat.mul_div_le (length + width - 1) width
  have lower := packedWordCount_covers width length positive
  change width * packedWordCount width length ≤ length + width - 1 at upper
  omega

theorem packedWordCount_minimal (width length : ℕ) (positive : 0 < width) (nonempty : 0 < length) :
    width * (packedWordCount width length - 1) < length := by
  have covers := packedWordCount_covers width length positive
  have upper := Nat.mul_div_le (length + width - 1) width
  change width * packedWordCount width length ≤ length + width - 1 at upper
  have countPositive : 0 < packedWordCount width length := by
    by_contra contrary
    have zero : packedWordCount width length = 0 := by omega
    rw [zero, Nat.mul_zero] at covers
    omega
  have identity : width * (packedWordCount width length - 1) + width =
      width * packedWordCount width length := by
    conv_lhs => rhs; rw [← Nat.mul_one width]
    rw [← Nat.mul_add, Nat.sub_add_cancel countPositive]
  omega

theorem packedBlock_noPadding (width : ℕ) (bits : List ℕ) (block : ℕ)
    (positive : 0 < width) (following : block + 1 < packedWordCount width bits.length) :
    packedBlock width bits block = (bits.drop (width * block)).take width := by
  have nonempty : 0 < bits.length := by
    by_contra contrary
    have zero : bits.length = 0 := by omega
    have empty : packedWordCount width bits.length = 0 := by
      rw [zero, packedWordCount]
      exact Nat.div_eq_of_lt (by omega)
    omega
  have minimal := packedWordCount_minimal width bits.length positive nonempty
  have within := (Nat.mul_le_mul_left width
    (show block + 1 ≤ packedWordCount width bits.length - 1 by omega)).trans_lt minimal
  have full : ((bits.drop (width * block)).take width).length = width := by
    simp only [List.length_take, List.length_drop]
    rw [Nat.mul_add, Nat.mul_one] at within
    omega
  simp only [packedBlock, full, Nat.sub_self, List.replicate_zero, List.append_nil]

theorem packedWordCount_le (width length : ℕ) (positive : 0 < width) :
    packedWordCount width length ≤ length := by
  have lower : length ≤ width * length := Nat.le_mul_of_pos_left _ positive
  have strict : length + width - 1 < (length + 1) * width := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm length width]
    omega
  have bound := (Nat.div_lt_iff_lt_mul positive).mpr strict
  unfold packedWordCount
  omega

theorem packedWordIndex_lt (width length i : ℕ) (positive : 0 < width) (index : i < length) :
    i / width < packedWordCount width length := by
  apply (Nat.div_lt_iff_lt_mul positive).mpr
  simpa only [Nat.mul_comm] using index.trans_le (packedWordCount_covers width length positive)

theorem packedLocalIndex_lt (width : ℕ) (bits : List ℕ) (i : ℕ)
    (positive : 0 < width) (index : i < bits.length) :
    i % width < ((bits.drop (width * (i / width))).take width).length := by
  have remainder := Nat.mod_lt i positive
  have identity := Nat.mod_add_div i width
  simp only [List.length_take, List.length_drop]
  omega

theorem packedBlock_digit (width : ℕ) (bits : List ℕ) (i : ℕ)
    (positive : 0 < width) (index : i < bits.length) :
    (packedBlock width bits (i / width))[i % width]'(by
      rw [packedBlock_length]
      exact Nat.mod_lt i positive) = bits[i] := by
  have localIndex := packedLocalIndex_lt width bits i positive index
  unfold packedBlock
  rw [List.getElem_append_left localIndex, List.getElem_take, List.getElem_drop]
  congr 1
  have identity := Nat.mod_add_div i width
  omega

theorem unpackBinary_packBinary (width : ℕ) (bits : List ℕ) (digits : BinaryDigits bits)
    (positive : 0 < width) : unpackBinary width (packBinary width bits) bits.length = bits := by
  apply List.ext_getElem
  · simp
  · intro i left right
    have wordIndex : i / width < (packBinary width bits).length := by
      rw [packBinary_length]
      exact packedWordIndex_lt width bits.length i positive right
    have digit := binaryValue_digit (packedBlock width bits (i / width))
      (packedBlock_digits width bits digits (i / width)) (i % width)
      (by rw [packedBlock_length]; exact Nat.mod_lt i positive)
    simp only [packedBlock_length, packedBlock_digit width bits i positive right] at digit
    simp only [unpackBinary, List.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem wordIndex, Option.getD_some]
    simpa only [packBinary, List.getElem_ofFn] using digit

theorem unpackBinary_digits (width : ℕ) (words : List ℕ) (length : ℕ) :
    BinaryDigits (unpackBinary width words length) := by
  intro digit member
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
  have := Nat.mod_lt (words.getD (i.val / width) 0 / 2 ^ (width - 1 - i.val % width)) (by decide : 0 < 2)
  omega

theorem packed_scan_exact (width : ℕ) (bits : List ℕ) (digits : BinaryDigits bits)
    (positive : 0 < width) :
    scanBits (unpackBinary width (packBinary width bits) bits.length) = scanReference (binaryValue bits) := by
  rw [unpackBinary_packBinary width bits digits positive]
  exact scanBits_correct bits digits

#print axioms unpackBinary_packBinary
#print axioms packed_scan_exact

end BuyAtBulkTight.WordRam
