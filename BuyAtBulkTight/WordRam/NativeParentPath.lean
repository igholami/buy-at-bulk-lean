import BuyAtBulkTight.WordRam.ParentPathProgram
import BuyAtBulkTight.WordRam.NativeArrayBridge

/-! Native `ListAt` contract for the actual forward parent-path reader.
Its named lists describe existing memory cells; constructing the ghost heap
does not perform an uncharged input conversion.  Memory outside the output
buffer, including the parent table itself, is preserved exactly. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

structure ParentPathInput where
  parents : List ℕ
  old : List ℕ
  source : ℕ
  target : ℕ
  path : List ℕ
  parentBase : ℕ
  output : ℕ

def ParentPathInput.args (input : ParentPathInput) : List ℕ :=
  [input.parentBase, input.source, input.target, input.parents.length, input.output]

def nativeParentPathC (w : ℕ) (input : ParentPathInput) : Contract where
  pre args memory := args = input.args ∧ ListAt memory input.parentBase input.parents ∧
    ListAt memory input.output input.old ∧ input.old.length = input.parents.length ∧
    ParentChain (fun v => input.parents.getD v 0) input.source input.target input.path ∧
    input.path.length ≤ input.parents.length ∧ (∀ v ∈ input.path, v < input.parents.length) ∧
    Disjoint (NativeArrays.domain input.parentBase input.parents.length)
      (NativeArrays.domain input.output input.old.length) ∧
    input.parentBase + input.parents.length ≤ 2 ^ w ∧ input.output + input.old.length ≤ 2 ^ w ∧
    ∀ a, memory a < 2 ^ w
  post _ before value after := value = input.path.length ∧ ListAt after input.parentBase input.parents ∧
    ListAt after input.output (input.path.reverse ++
      (parentTraceArray input.parents.length input.source input.path).drop input.path.length) ∧
    ∀ a, a ∉ NativeArrays.domain input.output input.old.length → after a = before a
  cost _ _ := 200 * input.parents.length + 300

theorem nativeParentPath_meets {w : ℕ} {p : Program} {f tracer reverse : ℕ}
    (placed : p.procs[f]? = some (traceForwardPath tracer reverse))
    (tracePlaced : p.procs[tracer]? = some traceParentArray)
    (reversePlaced : p.procs[reverse]? = some Std.reverse) (input : ParentPathInput) :
    MeetsContract w p f (nativeParentPathC w input) := by
  have correct := traceForwardPath_meets (w := w) placed tracePlaced reversePlaced
  have debt : ∀ x args value,
      Assn.NoDebt (((traceForwardPathSpec w).withCost fun x _ => 200 * x.1.length + 300).post x args value) := by
    rintro ⟨parents, old, source, target, path⟩ args value
    exact Assn.noDebt_iSup fun pp => Assn.noDebt_iSup fun output =>
      ((Assn.noDebt_pure _).mul (Assn.noDebt_list pp parents)).mul
        (Assn.noDebt_list output _)
  intro args memory position coins words pre
  obtain ⟨rfl, parentsAt, oldAt, oldLength, chain, pathLength, vertices, separated,
    parentEnd, outputEnd, memoryWords⟩ := pre
  let owned := NativeArrays.heap memory input.parentBase input.parents.length input.output input.old.length
  let named := (input.parents, input.old, input.source, input.target, input.path)
  have assertion :
      ((traceForwardPathSpec w).withCost fun x _ => 200 * x.1.length + 300).pre named input.args owned
        ((200 * input.parents.length + 300 : ℕ) : ℤ) := by
    change ((traceForwardPathSpec w).pre named input.args * $ ((200 * input.parents.length + 300 : ℕ) : ℤ)) _ _
    rw [Assn.mul_credits_apply, sub_self]
    apply (Assn.iSup_apply _ _ _).mpr
    refine ⟨input.parentBase, ?_⟩
    apply (Assn.iSup_apply _ _ _).mpr
    refine ⟨input.output, ?_⟩
    rw [mul_assoc, Assn.pure_mul_apply]
    exact ⟨⟨rfl, oldLength, chain, pathLength, vertices⟩,
      NativeArrays.contents parentsAt oldAt separated⟩
  obtain ⟨body, bodyAt, outcome, state, steps, run, post, cost⟩ :=
    (correct.meetsContract debt named owned ((200 * input.parents.length + 300 : ℕ) : ℤ))
      input.args memory position coins words
      ⟨assertion, NativeArrays.in_memory _ _ _ _ _, NativeArrays.address_words parentEnd outputEnd, memoryWords⟩
  obtain ⟨⟨resultHeap, resultCredit, values, present⟩, frame⟩ := post
  simp only [Spec.withCost, traceForwardPathSpec, named, Assn.iSup_mul, Assn.iSup_apply] at values
  obtain ⟨pp, output, values⟩ := values
  obtain ⟨⟨argumentValues, returned⟩, parentValues, pathValues⟩ :=
    NativeArrays.pure_lists_of_post values present
  have pointerValues : pp = input.parentBase ∧ output = input.output := by
    simp only [ParentPathInput.args, List.cons.injEq, and_true] at argumentValues
    exact ⟨argumentValues.1.symm, argumentValues.2.2.2.2.symm⟩
  obtain ⟨rfl, rfl⟩ := pointerValues
  refine ⟨body, bodyAt, outcome, state, steps, run, ⟨returned, parentValues, pathValues, ?_⟩, ?_⟩
  · intro address outsideOutput
    by_cases inParents : address ∈ NativeArrays.domain input.parentBase input.parents.length
    · have low : input.parentBase ≤ address := inParents.1
      have index : address - input.parentBase < input.parents.length := by
        have := inParents.2
        omega
      have first := parentValues (address - input.parentBase) index
      have second := parentsAt (address - input.parentBase) index
      rw [Nat.add_sub_cancel' low] at first second
      exact first.trans second.symm
    · exact frame address (NativeArrays.outside inParents outsideOutput)
  · simpa only [Spec.contract, Int.toNat_natCast, nativeParentPathC] using cost

theorem parentPathProgram_native_meets (w : ℕ) (input : ParentPathInput) :
    MeetsContract w parentPathProgram 0 (nativeParentPathC w input) :=
  nativeParentPath_meets (by rfl) (by rfl) (by rfl) input

#print axioms nativeParentPath_meets
#print axioms parentPathProgram_native_meets

end BuyAtBulkTight.WordRam
