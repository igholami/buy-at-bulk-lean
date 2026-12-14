import BuyAtBulkTight.WordRam.UnitInitProgram
import BuyAtBulkTight.WordRam.NativeArrayBridge

/-! The exact initializer in native memory.  Both the input key array and
the scratch array name existing cells; all initialization writes and their
costs belong to the actual program. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

structure UnitInitInput where
  keys : List ℕ
  old : List ℕ
  arcs : ℕ
  threshold : ℕ
  source : ℕ
  output : ℕ

def UnitInitInput.args (input : UnitInitInput) : List ℕ :=
  [input.source, input.output, input.keys.length, input.arcs, input.threshold]

def nativeUnitInitC (w : ℕ) (input : UnitInitInput) : Contract where
  pre args memory := args = input.args ∧ ListAt memory input.source input.keys ∧
    ListAt memory input.output input.old ∧ input.old.length = unitInitLength input.keys.length input.arcs ∧
    unitInitLength input.keys.length input.arcs < 2 ^ w ∧
    Disjoint (NativeArrays.domain input.source input.keys.length)
      (NativeArrays.domain input.output input.old.length) ∧
    input.source + input.keys.length ≤ 2 ^ w ∧ input.output + input.old.length ≤ 2 ^ w ∧
    ∀ a, memory a < 2 ^ w
  post _ before value after := value = 0 ∧ ListAt after input.source input.keys ∧
    ListAt after input.output (unitInitialWords input.keys input.arcs input.threshold) ∧
    ∀ a, a ∉ NativeArrays.domain input.output input.old.length → after a = before a
  cost _ _ := 250 * unitInitLength input.keys.length input.arcs + 200

theorem nativeUnitInit_meets {w : ℕ} {program : Program} {entry reader : ℕ}
    (placed : program.procs[entry]? = some (initializeUnitWorkspace reader))
    (readerPlaced : program.procs[reader]? = some readUnitInitialWord) (input : UnitInitInput) :
    MeetsContract w program entry (nativeUnitInitC w input) := by
  have correct := initializeUnitWorkspace_meets (w := w) placed readerPlaced
  have debt : ∀ x args value,
      Assn.NoDebt (((initializeUnitWorkspaceSpec w).withCost
        fun x _ => 250 * unitInitLength x.1.length x.2.2.1 + 200).post x args value) := by
    rintro ⟨keys, old, arcs, threshold⟩ args value
    exact Assn.noDebt_iSup fun source => Assn.noDebt_iSup fun output =>
      ((Assn.noDebt_pure _).mul (Assn.noDebt_list source keys)).mul (Assn.noDebt_list output _)
  intro args memory position coins words pre
  obtain ⟨rfl, keysAt, oldAt, oldLength, countBound, separated,
    sourceEnd, outputEnd, memoryWords⟩ := pre
  let owned := NativeArrays.heap memory input.source input.keys.length input.output input.old.length
  let named := (input.keys, input.old, input.arcs, input.threshold)
  let budget := 250 * unitInitLength input.keys.length input.arcs + 200
  have assertion :
      ((initializeUnitWorkspaceSpec w).withCost
        fun x _ => 250 * unitInitLength x.1.length x.2.2.1 + 200).pre named input.args owned (budget : ℤ) := by
    change ((initializeUnitWorkspaceSpec w).pre named input.args * $ (budget : ℤ)) _ _
    rw [Assn.mul_credits_apply, sub_self]
    apply (Assn.iSup_apply _ _ _).mpr
    refine ⟨input.source, ?_⟩
    apply (Assn.iSup_apply _ _ _).mpr
    refine ⟨input.output, ?_⟩
    rw [mul_assoc, Assn.pure_mul_apply]
    exact ⟨⟨rfl, oldLength, countBound⟩, NativeArrays.contents keysAt oldAt separated⟩
  obtain ⟨body, bodyAt, outcome, state, steps, run, post, cost⟩ :=
    (correct.meetsContract debt named owned (budget : ℤ)) input.args memory position coins words
      ⟨assertion, NativeArrays.in_memory _ _ _ _ _, NativeArrays.address_words sourceEnd outputEnd, memoryWords⟩
  obtain ⟨⟨resultHeap, resultCredit, values, present⟩, frame⟩ := post
  simp only [Spec.withCost, initializeUnitWorkspaceSpec, named, Assn.iSup_mul, Assn.iSup_apply] at values
  obtain ⟨source, output, values⟩ := values
  obtain ⟨⟨argumentValues, returned⟩, keyValues, initialized⟩ := NativeArrays.pure_lists_of_post values present
  have pointerValues : source = input.source ∧ output = input.output := by
    simp only [UnitInitInput.args, List.cons.injEq, and_true] at argumentValues
    exact ⟨argumentValues.1.symm, argumentValues.2.symm⟩
  obtain ⟨rfl, rfl⟩ := pointerValues
  refine ⟨body, bodyAt, outcome, state, steps, run, ⟨returned, keyValues, initialized, ?_⟩, ?_⟩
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
  · simpa only [Spec.contract, Int.toNat_natCast, nativeUnitInitC, budget] using cost

theorem unitInitProgram_native_meets (w : ℕ) (input : UnitInitInput) :
    MeetsContract w unitInitProgram 0 (nativeUnitInitC w input) :=
  nativeUnitInit_meets (by rfl) (by rfl) input

#print axioms nativeUnitInit_meets

end BuyAtBulkTight.WordRam
