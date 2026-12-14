import BuyAtBulkTight.Solver.ExecutableInputWriter
import BuyAtBulkTight.Solver.ExecutableInputBitLength
import BuyAtBulkTight.Solver.ExecutableFinNetworkEncoding

set_option autoImplicit false

/-!
# Computing and writing the exact canonical MCF input

This fixed procedure scans the stored fields to compute the actual instance
bit length, computes its binary length, writes the resulting limb width,
and encodes every field using that computed width. Its output is exactly
`Instance.encode`, including every capacity, cost, demand and native index.

Its precondition is a fixed three-word record array, not the variable-length
canonical encoding. Construction of those graph-specific records remains a
separate operation. Every instruction from that array to the complete MCF
input is counted here.
-/

namespace BuyAtBulkTight.Solver.ExecutableCanonicalInput

open WordRAM MinCostFlow MinCostFlow.Num.IPM MinCostFlow.Scaling.Machine
open ExecutableInputLayout ExecutableInputWriter ExecutableInputBitLength

/-- Arguments `[recordInput, numberOfFields, output]`. -/
def body (scan binaryBits writer : ℕ) : Stmt :=
  .call 3 scan [.reg 0, .reg 1] ;;
  .call 4 binaryBits [.reg 3] ;;
  .store (.reg 2) (.reg 4) ;;
  .call 5 writer [.reg 0, .reg 1, .bin .shiftLeft (.const 1) (.reg 4),
    .bin .add (.reg 2) (.const 1)] ;;
  .ret (.reg 5)

def bitsBase (b : ℕ) : ℕ := b + 1 + (scanModule (b + 1)).length

def module (b : ℕ) : List Stmt :=
  body (b + 1) (bitsBase b) (bitsBase b + 1) ::
    (scanModule (b + 1) ++ (bitLengthModule (bitsBase b) ++ arrayModule (bitsBase b + 1)))

def program : Program := ⟨module 0⟩

theorem module_noRand (b : ℕ) : ∀ statement ∈ module b, statement.NoRand := by
  intro statement member
  rcases List.mem_cons.mp member with rfl | member
  · simp only [body, Stmt.NoRand, and_self]
  · rcases List.mem_append.mp member with scan | rest
    · exact scanModule_noRand _ _ scan
    · rcases List.mem_append.mp rest with binary | writer
      · exact bitLengthModule_noRand _ _ binary
      · exact arrayModule_noRand _ _ writer

theorem program_isDeterministic : program.IsDeterministic := module_noRand 0

def instructionBound (I : Instance) : ℕ :=
  40 * I.bitLength + 14 * I.limbWidth + 40 * I.encode.length +
    300 * (instanceTokens I).length + 100

def contract (w : ℕ) (I : Instance) : Contract where
  pre args mem := ∃ input output, args = [input, (instanceTokens I).length, output] ∧
    ListAt mem input (records (instanceTokens I)) ∧
    input + (records (instanceTokens I)).length ≤ output ∧ output + I.encode.length < 2 ^ w ∧
    I.bitLength < 2 ^ w ∧ 2 ^ I.limbWidth < 2 ^ w ∧
    ∀ token ∈ instanceTokens I, token.value.natAbs < 2 ^ w
  post args mem returned mem' :=
    returned = args.getD 2 0 + I.encode.length ∧ ListAt mem' (args.getD 2 0) I.encode ∧
    ∀ address, address < args.getD 2 0 ∨ args.getD 2 0 + I.encode.length ≤ address →
      mem' address = mem address
  cost _ _ := instructionBound I

theorem bitLength_pos (I : Instance) : 0 < I.bitLength := by
  unfold Instance.bitLength intBits
  omega

/-- The actual computed width is the one prescribed by the upstream input
format; the word-budget premises prevent arithmetic overflow. -/
theorem meetsContract {w b : ℕ} {host : Program}
    (smallWords : 3 < 2 ^ w) (installed : host.HasAt b (module b)) (I : Instance) :
    MeetsContract w host b (contract w I) := by
  have installedTail := hasAt_tail installed
  have installedScan := hasAt_append_left installedTail
  have installedRest := hasAt_append_right installedTail
  have installedBits : host.HasAt (bitsBase b) (bitLengthModule (bitsBase b)) :=
    hasAt_append_left installedRest
  have installedWriter : host.HasAt (bitsBase b + 1) (arrayModule (bitsBase b + 1)) :=
    hasAt_append_right installedRest
  have scanCall := scan_meetsContract smallWords installedScan (instanceTokens I)
  have bitsCall := bitLength_meetsContract (by omega : 2 < 2 ^ w) installedBits
  have writerCall := array_meetsContract (h := I.limbWidth) smallWords
    (Nat.one_lt_two_pow (Nat.succ_ne_zero _)) installedWriter (instanceTokens I)
  have width_eq : I.bitLength.size = I.limbWidth :=
    size_eq_log_add_one (Nat.ne_of_gt (bitLength_pos I))
  have input_eq := instance_encoding I
  have encodedLength : I.encode.length = (encoding I.limbWidth (instanceTokens I)).length + 1 := by
    rw [input_eq, List.length_cons]
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨input, output, rfl, recordsAt, before, space, bitWord, baseWord, valuesWord⟩ := pre
  have inputWord : input < 2 ^ w := words input (by simp)
  have countWord : (instanceTokens I).length < 2 ^ w := words _ (by simp)
  have outputWord : output < 2 ^ w := words output (by simp)
  have nextOutputWord : output + 1 < 2 ^ w := by omega
  have widthWord : I.limbWidth < 2 ^ w := by
    rw [← width_eq]
    exact (size_le_value I.bitLength).trans_lt bitWord
  have shiftedWord : 1 <<< I.limbWidth < 2 ^ w := by
    simpa only [Nat.shiftLeft_eq, Nat.one_mul] using baseWord
  apply runs_start_le
  unfold body
  refine runs_seq_call_le scanCall (vs := [input, (instanceTokens I).length])
    (by eval_expr) (by wram_words) ?_ ?_
  · exact ⟨input, rfl, recordsAt, by omega, by rw [instance_bits]; exact bitWord, valuesWord⟩
  · intro measuredBits scanMemory scanPos scanPost
    change scanMemory = mem ∧ measuredBits = bits (instanceTokens I) at scanPost
    rw [instance_bits] at scanPost
    obtain ⟨sameScanMemory, measured_eq⟩ := scanPost
    subst scanMemory
    subst measuredBits
    refine runs_seq_call_le bitsCall (vs := [I.bitLength]) (by eval_expr) (by wram_words)
      ⟨I.bitLength, rfl⟩ ?_
    intro measuredWidth bitsMemory bitsPos bitsPost
    change bitsMemory = mem ∧ measuredWidth = I.bitLength.size at bitsPost
    rw [width_eq] at bitsPost
    obtain ⟨sameBitsMemory, measured_eq⟩ := bitsPost
    subst bitsMemory
    subst measuredWidth
    refine runs_seq_store_le (x := output) (v := I.limbWidth) (by eval_expr) (by eval_expr) ?_
    let stored := Function.update mem output I.limbWidth
    have recordsAt' : ListAt stored input (records (instanceTokens I)) :=
      recordsAt.update_ge before
    refine runs_seq_call_le writerCall
      (vs := [input, (instanceTokens I).length, 2 ^ I.limbWidth, output + 1])
      (by eval_expr; simp [Expr.eval, BinOp.eval, startState,
        Nat.shiftLeft_eq, baseWord, show 1 < 2 ^ w by omega]) (by wram_words) ?_ ?_
    · exact ⟨input, output + 1, rfl, recordsAt', by omega, by omega, valuesWord⟩
    · intro returned finalMemory finalPos writerPost
      change returned = output + 1 + (encoding I.limbWidth (instanceTokens I)).length ∧
        ListAt finalMemory (output + 1) (encoding I.limbWidth (instanceTokens I)) ∧
        (∀ address, address < output + 1 ∨
          output + 1 + (encoding I.limbWidth (instanceTokens I)).length ≤ address →
          finalMemory address = stored address) at writerPost
      obtain ⟨returned_eq, fieldsAt, frame⟩ := writerPost
      have returnedWord : returned < 2 ^ w := by omega
      refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
      · change returned = output + I.encode.length ∧ ListAt finalMemory output I.encode ∧
          ∀ address, address < output ∨ output + I.encode.length ≤ address →
            finalMemory address = mem address
        refine ⟨by omega, ?_, ?_⟩
        · rw [input_eq, listAt_cons]
          exact ⟨(frame output (Or.inl (by omega))).trans (Function.update_self _ _ _), fieldsAt⟩
        · intro address outside
          rw [frame address (by omega)]
          exact Function.update_of_ne (by omega) _ _
      · simp only [contract, instructionBound, scanContract, bitLengthContract, arrayContract,
          List.getD_cons_zero, Expr.size_reg, Expr.size_bin, Expr.size_const,
          argsSize_cons, argsSize_nil, instance_bits, width_eq]
        omega

theorem program_meetsContract {w : ℕ} (smallWords : 3 < 2 ^ w) (I : Instance) :
    MeetsContract w program 0 (contract w I) := meetsContract smallWords (hasAt_self (module 0)) I

/-- Native Fin networks use this same syntax and retain their actual arc
and vertex indices through the complete canonical encoding. -/
theorem finNetwork_meetsContract {w n m : ℕ} (smallWords : 3 < 2 ^ w)
    (N : FiniteNetwork (Fin n) (Fin m)) :
    MeetsContract w program 0 (contract w (ExecutableFinNetworkEncoding.toInstance N)) :=
  program_meetsContract smallWords _

end BuyAtBulkTight.Solver.ExecutableCanonicalInput

#print axioms BuyAtBulkTight.Solver.ExecutableCanonicalInput.meetsContract
