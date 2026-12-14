import BuyAtBulkTight.Execution.RationalNormalizationMachine
import BuyAtBulkTight.Execution.RationalSortWords
import BuyAtBulkTight.Execution.SparseOccurrenceIndexMachine

/-!
# Closed exact rational record sorting with executed index recovery

The program performs denominator multiplication, exact scaling, index packing,
verified merge sorting, and unpacking into original record IDs. All five stages
are charged. Its wider polynomial-bit words implement Section 10's arithmetic
model and are not substituted for Section 13's logarithmic-width machine model.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open WordRAM WordRAM.Sep BuyAtBulkTight.Execution.OccurrenceKeys

wram_def decodeRecordKeys (keys, count, out) {
  stride := count + 1
  for i in 0 .. count {
    mem[out + i] := mem[keys + i] % stride
  }
  return 0
}

def decodeRecordsSpec (w : Nat) : Spec (List Nat × List Nat) where
  pre := fun (keys, old) args => ⨆ (source : Nat) (out : Nat),
    ⌜args = [source, keys.length, out] ∧ old.length = keys.length ∧ keys.length + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list source keys * Assn.list out old
  post := fun (keys, _) args value => ⨆ (source : Nat) (out : Nat),
    ⌜args = [source, keys.length, out] ∧ value = 0⌝ *
      Assn.list source keys * Assn.list out (keys.map (fun k => k % (keys.length + 1)))

theorem decodeRecordKeys_meets {w : Nat} {program : Program} {proc : Nat}
    (hp : program.procs[proc]? = some decodeRecordKeys) :
    Meets w program proc ((decodeRecordsSpec w).withCost fun input _ => 30 * input.1.length + 30) := by
  sep_enter ⟨keys, old⟩ with hlen hstride hcap
  let decoded := keys.map (fun k => k % (keys.length + 1))
  have hdlen : decoded.length = keys.length := by simp [decoded]
  sep_step
  sep_for fun i => ⟨[source, keys.length, out, keys.length + 1, i], i ≤ keys.length,
    20 * (keys.length - i) + 5,
    [Assn.list source keys, Assn.list out (decoded.take i ++ old.drop i)]⟩
  · have hget : decoded[i]'(by omega) = keys[i] % (keys.length + 1) := by simp [decoded]
    have hset := WordRAM.Std.set_take_append_drop (Y := old) (by omega) (by omega) hget
    sep_run
  · sep_run
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]

structure RationalSortInput where
  records : List Fraction
  oldScaled : List Nat
  oldKeys : List Nat
  oldTemporary : List Nat
  oldOrder : List Nat

wram_def sortRationalRecords (product scaler indexer decoder : Nat)
    (nums, denoms, count, scaledOut, keysOut, temporary, orderOut) {
  common := product(denoms, count)
  ignored := scaler(nums, denoms, count, common, scaledOut)
  ignored := indexer(scaledOut, count, keysOut, temporary)
  ignored := decoder(keysOut, count, orderOut)
  return common
}

def rationalRecordSortSpec (w : Nat) : Spec RationalSortInput where
  pre := fun input args => ⨆ (nums : Nat) (denoms : Nat) (scaledOut : Nat) (keysOut : Nat)
      (temporary : Nat) (orderOut : Nat),
    ⌜args = [nums, denoms, input.records.length, scaledOut, keysOut, temporary, orderOut] ∧
      input.oldScaled.length = input.records.length ∧ input.oldKeys.length = input.records.length ∧
      input.oldTemporary.length = input.records.length ∧ input.oldOrder.length = input.records.length ∧
      rationalSortWordSize input.records ≤ w⌝ *
      Assn.list nums (numerators input.records) * Assn.list denoms (denominators input.records) *
      Assn.list scaledOut input.oldScaled * Assn.list keysOut input.oldKeys *
      Assn.list temporary input.oldTemporary * Assn.list orderOut input.oldOrder
  post := fun input args value => ⨆ (nums : Nat) (denoms : Nat) (scaledOut : Nat) (keysOut : Nat)
      (temporary : Nat) (orderOut : Nat) (scratch : List Nat),
    ⌜args = [nums, denoms, input.records.length, scaledOut, keysOut, temporary, orderOut] ∧
      value = commonDenominator input.records ∧ scratch.length = input.records.length⌝ *
      Assn.list nums (numerators input.records) * Assn.list denoms (denominators input.records) *
      Assn.list scaledOut (scaledList input.records) * Assn.list keysOut (recordKeys input.records) *
      Assn.list temporary scratch * Assn.list orderOut (recordOrder input.records)

def rationalRecordSortCost (n : Nat) : Nat := 130 * n + 250 + WordRAM.Std.msortCost 43 17 n

set_option maxHeartbeats 1000000 in
theorem sortRationalRecords_meets {w : Nat} {program : Program} {proc product scaler indexer decoder : Nat}
    (hp : program.procs[proc]? = some (sortRationalRecords product scaler indexer decoder))
    (hproduct : program.procs[product]? = some multiplyDenominators)
    (hscaler : program.procs[scaler]? = some scaleRationals)
    (hindex : Meets w program indexer ((sortedSpec w).withCost
      fun x _ => 30 * x.1.length + 50 + WordRAM.Std.msortCost 43 17 x.1.length))
    (hdecoder : program.procs[decoder]? = some decodeRecordKeys) :
    Meets w program proc ((rationalRecordSortSpec w).withCost fun input _ => rationalRecordSortCost input.records.length) := by
  have hprod := multiplyDenominators_meets (w := w) hproduct
  have hscale := scaleRationals_meets (w := w) hscaler
  have hdecode := decodeRecordKeys_meets (w := w) hdecoder
  sep_enter input with hscaledLen hkeysLen htempLen horderLen hwidth
  have hcapMono : 2 ^ rationalSortWordSize input.records ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hwidth
  have hfit := rational_records_fit input.records
  have hcommon : commonDenominator input.records < 2 ^ w := hfit.1.trans_le hcapMono
  have hscaled : ∀ q ∈ input.records, scaled input.records q < 2 ^ w :=
    fun q hq => (hfit.2.1 q hq).trans_le hcapMono
  have hkeys := (rational_key_capacity input.records).trans_le hcapMono
  have hroom := (rational_address_capacity input.records).trans_le hcapMono
  have hcap : 2 < 2 ^ w := by omega
  have hstride : input.records.length + 1 < 2 ^ w := by omega
  have hpositive : ∀ d ∈ denominators input.records, 0 < d := by
    intro d hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
    exact q.positive
  have hdl : (denominators input.records).length = input.records.length := by simp [denominators]
  have hsl := scaledList_length input.records
  have hkl : (recordKeys input.records).length = input.records.length := by simp [recordKeys]
  have hbound : ∀ v ∈ scaledList input.records, v ≤ 2 ^ inputBits input.records :=
    fun v hv => (scaled_mem_lt_bits hv).le
  sep_step from (denominators input.records)
  sep_step from (input.records, input.oldScaled)
  sep_step from (scaledList input.records, input.oldKeys, input.oldTemporary, 2 ^ inputBits input.records)
  sep_step from (recordKeys input.records, input.oldOrder)
  sep_run
  all_goals try simp only [commonDenominator, recordKeys, recordOrder, scaledList_length,
    sorted_length, rationalRecordSortCost, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
  all_goals omega

def rationalRecordSortProgram : Program :=
  ⟨[sortRationalRecords 1 2 3 8, multiplyDenominators, scaleRationals,
    sortOccurrences 4 5, encodeKeys, WordRAM.Std.msort 6 7 5, WordRAM.Std.merge, WordRAM.Std.copy, decodeRecordKeys]⟩

theorem rationalRecordSortProgram_correct (w : Nat) :
    Meets w rationalRecordSortProgram 0
      ((rationalRecordSortSpec w).withCost fun input _ => rationalRecordSortCost input.records.length) := by
  have hm : Meets w rationalRecordSortProgram 6 ((WordRAM.Std.mergeSpec w).withCost
      fun x _ => 43 * (x.1.length + x.2.1.length + 1)) :=
    (WordRAM.Std.merge_meets (w := w) (p := rationalRecordSortProgram) (f := 6)
      (by simp [rationalRecordSortProgram])).withCost_mono (fun x args => by omega)
  have hc : Meets w rationalRecordSortProgram 7 ((WordRAM.Std.copySpec w).withCost
      fun x _ => 17 * (x.1.length + 1)) :=
    (WordRAM.Std.copy_meets (w := w) (p := rationalRecordSortProgram) (f := 7)
      (by simp [rationalRecordSortProgram])).withCost_mono (fun x args => by omega)
  have hs := WordRAM.Std.msort_meets (w := w) (p := rationalRecordSortProgram) (f := 5)
    (mg := 6) (cp := 7) (Km := 43) (Kc := 17) (by simp [rationalRecordSortProgram]) hm hc
  have hi := sortOccurrences_meets (w := w) (program := rationalRecordSortProgram) (proc := 3)
    (encoder := 4) (sorter := 5) (by simp [rationalRecordSortProgram]) (by simp [rationalRecordSortProgram]) hs
  exact sortRationalRecords_meets (product := 1) (scaler := 2) (indexer := 3) (decoder := 8)
    (by simp [rationalRecordSortProgram]) (by simp [rationalRecordSortProgram])
    (by simp [rationalRecordSortProgram]) hi (by simp [rationalRecordSortProgram])

theorem rationalRecordSortProgram_deterministic : rationalRecordSortProgram.IsDeterministic := by
  simp [rationalRecordSortProgram, Program.IsDeterministic, sortRationalRecords, multiplyDenominators,
    scaleRationals, sortOccurrences, encodeKeys, WordRAM.Std.msort, WordRAM.Std.merge, WordRAM.Std.copy,
    decodeRecordKeys, forRange, forUp, Stmt.NoRand]

theorem rationalRecordSortCost_le (n : Nat) :
    rationalRecordSortCost n ≤ 600 * (n * Nat.clog 2 n + n + 1) := by
  simp only [rationalRecordSortCost, WordRAM.Std.msortCost]
  omega

end BuyAtBulkTight.Execution.ExactRational
