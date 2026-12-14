import BuyAtBulkTight.WordRam.DartRecordProgram
import BuyAtBulkTight.WordRam.NativeArrayBridge

/-! Native memory contract for the actual quotient/remainder dart decoder.
The two arrays already occupy bounded disjoint regions of the same memory;
the bridge constructs only a ghost ownership fragment. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

structure DartRecordInput where
  keys : List ℕ
  old : List ℕ
  vertices : ℕ
  source : ℕ
  output : ℕ

def DartRecordInput.args (input : DartRecordInput) : List ℕ :=
  [input.source, input.output, input.keys.length, input.vertices]

def nativeDartRecordC (w : ℕ) (input : DartRecordInput) : Contract where
  pre args memory := args = input.args ∧ ListAt memory input.source input.keys ∧
    ListAt memory input.output input.old ∧ input.old.length = 2 * input.keys.length ∧
    0 < input.vertices ∧ 2 * input.keys.length < 2 ^ w ∧ 2 < 2 ^ w ∧
    Disjoint (NativeArrays.domain input.source input.keys.length)
      (NativeArrays.domain input.output input.old.length) ∧
    input.source + input.keys.length ≤ 2 ^ w ∧ input.output + input.old.length ≤ 2 ^ w ∧
    ∀ a, memory a < 2 ^ w
  post _ before value after := value = 0 ∧ ListAt after input.source input.keys ∧
    ListAt after input.output (dartRecords (decodedDarts input.vertices input.keys)) ∧
    ∀ a, a ∉ NativeArrays.domain input.output input.old.length → after a = before a
  cost _ _ := 120 * input.keys.length + 60

theorem nativeDartRecord_meets {w : ℕ} {program : Program} {entry : ℕ}
    (placed : program.procs[entry]? = some decodeDartRecords) (input : DartRecordInput) :
    MeetsContract w program entry (nativeDartRecordC w input) := by
  have correct := decodeDartRecords_meets (w := w) placed
  have debt : ∀ x args value,
      Assn.NoDebt (((decodeDartRecordsSpec w).withCost fun x _ => 120 * x.1.length + 60).post x args value) := by
    rintro ⟨keys, old, vertices⟩ args value
    exact Assn.noDebt_iSup fun source => Assn.noDebt_iSup fun output =>
      ((Assn.noDebt_pure _).mul (Assn.noDebt_list source keys)).mul (Assn.noDebt_list output _)
  intro args memory position coins words pre
  obtain ⟨rfl, keysAt, oldAt, oldLength, positive, countBound, twoBound, separated,
    sourceEnd, outputEnd, memoryWords⟩ := pre
  let owned := NativeArrays.heap memory input.source input.keys.length input.output input.old.length
  let named := (input.keys, input.old, input.vertices)
  have assertion :
      ((decodeDartRecordsSpec w).withCost fun x _ => 120 * x.1.length + 60).pre named input.args owned
        ((120 * input.keys.length + 60 : ℕ) : ℤ) := by
    change ((decodeDartRecordsSpec w).pre named input.args * $ ((120 * input.keys.length + 60 : ℕ) : ℤ)) _ _
    rw [Assn.mul_credits_apply, sub_self]
    apply (Assn.iSup_apply _ _ _).mpr
    refine ⟨input.source, ?_⟩
    apply (Assn.iSup_apply _ _ _).mpr
    refine ⟨input.output, ?_⟩
    rw [mul_assoc, Assn.pure_mul_apply]
    exact ⟨⟨rfl, oldLength, positive, countBound, twoBound⟩,
      NativeArrays.contents keysAt oldAt separated⟩
  obtain ⟨body, bodyAt, outcome, state, steps, run, post, cost⟩ :=
    (correct.meetsContract debt named owned ((120 * input.keys.length + 60 : ℕ) : ℤ))
      input.args memory position coins words
      ⟨assertion, NativeArrays.in_memory _ _ _ _ _, NativeArrays.address_words sourceEnd outputEnd, memoryWords⟩
  obtain ⟨⟨resultHeap, resultCredit, values, present⟩, frame⟩ := post
  simp only [Spec.withCost, decodeDartRecordsSpec, named, Assn.iSup_mul, Assn.iSup_apply] at values
  obtain ⟨source, output, values⟩ := values
  obtain ⟨⟨argumentValues, returned⟩, keyValues, recordValues⟩ :=
    NativeArrays.pure_lists_of_post values present
  have pointerValues : source = input.source ∧ output = input.output := by
    simp only [DartRecordInput.args, List.cons.injEq, and_true] at argumentValues
    exact ⟨argumentValues.1.symm, argumentValues.2.symm⟩
  obtain ⟨rfl, rfl⟩ := pointerValues
  refine ⟨body, bodyAt, outcome, state, steps, run, ⟨returned, keyValues, recordValues, ?_⟩, ?_⟩
  · intro address outsideOutput
    by_cases inKeys : address ∈ NativeArrays.domain input.source input.keys.length
    · have low : input.source ≤ address := inKeys.1
      have index : address - input.source < input.keys.length := by
        have := inKeys.2
        omega
      have first := keyValues (address - input.source) index
      have second := keysAt (address - input.source) index
      rw [Nat.add_sub_cancel' low] at first second
      exact first.trans second.symm
    · exact frame address (NativeArrays.outside inKeys outsideOutput)
  · simpa only [Spec.contract, Int.toNat_natCast, nativeDartRecordC] using cost

theorem dartRecordProgram_native_meets (w : ℕ) (input : DartRecordInput) :
    MeetsContract w dartRecordProgram 0 (nativeDartRecordC w input) :=
  nativeDartRecord_meets (by rfl) input

#print axioms nativeDartRecord_meets

end BuyAtBulkTight.WordRam
