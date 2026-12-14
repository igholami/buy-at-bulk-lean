import BuyAtBulkTight.Solver.ExecutableLimbPacking
import BuyAtBulkTight.External.MinCostFlow.Statement.Problem
import BuyAtBulkTight.External.MinCostFlow.Scaling.ModulePlacement
import BuyAtBulkTight.External.WordRAM.Tactic
import BuyAtBulkTight.External.WordRAM.Memory
import Mathlib.Data.Nat.Digits.Lemmas

set_option autoImplicit false

/-!
# A fixed machine decoder for nonnegative integral flow outputs

The MCF success output contains a sign, limb count, and limb block per arc.
Both networks of the one-request algorithm have zero lower capacities, so
their correct integral outputs are nonnegative. This procedure packs those
limbs into one unsigned word per arc. The input base is a machine argument;
the procedure syntax is independent of the graph and the input numbers.

The proof gives the exact array, the consumed input endpoint, a memory frame,
and an instruction bound linear in the encoded output length. Its fitting
value premise prevents overflow during the actual packing instructions.
-/

namespace BuyAtBulkTight.Solver.ExecutableFlowDecoder

open WordRAM MinCostFlow.Num MinCostFlow.Scaling.Machine

def natWords (h value : ℕ) : List ℕ :=
  0 :: (Nat.digits (base h) value).length :: Nat.digits (base h) value

def valuesWords (h : ℕ) (values : List ℕ) : List ℕ :=
  values.flatMap (natWords h)

theorem natWords_eq_encodeInt (h value : ℕ) :
    natWords h value = MinCostFlow.encodeInt h (value : ℤ) := by
  simp [natWords, MinCostFlow.encodeInt, base]

theorem listVal_eq_ofDigits (h : ℕ) (digits : List ℕ) :
    listVal h digits = Nat.ofDigits (base h) digits := by
  induction digits with
  | nil => rfl
  | cons digit digits induction =>
      simp only [listVal, Nat.ofDigits_cons, induction]

theorem unsignedVal_digits {h a value : ℕ} {mem : ℕ → ℕ}
    (atDigits : ListAt mem a (Nat.digits (base h) value)) :
    unsignedVal mem a h (Nat.digits (base h) value).length = value := by
  rw [unsignedVal_listAt atDigits, listVal_eq_ofDigits, Nat.ofDigits_digits]

/-- Arguments `[input, count, base, output]`, returning the consumed input
endpoint. The success tag is skipped by the caller. -/
def decodeBody (self pack : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 1) (.const 0)) (.ret (.reg 0))
    (.assign 4 (.load (.bin .add (.reg 0) (.const 1))) ;;
     .call 5 pack [.bin .add (.reg 0) (.const 2), .reg 4, .reg 2] ;;
     .store (.reg 3) (.reg 5) ;;
     .call 6 self [.bin .add (.bin .add (.reg 0) (.const 2)) (.reg 4),
       .bin .sub (.reg 1) (.const 1), .reg 2, .bin .add (.reg 3) (.const 1)] ;;
     .ret (.reg 6))

def decodeModule (b : ℕ) : List Stmt :=
  decodeBody b (b + 1) :: packModule (b + 1)

def program : Program := ⟨decodeModule 0⟩

theorem decodeModule_noRand (b : ℕ) : ∀ body ∈ decodeModule b, body.NoRand := by
  intro body member
  rcases List.mem_cons.mp member with rfl | member
  · simp [decodeBody, Stmt.NoRand]
  · simp only [packModule, List.mem_cons, List.not_mem_nil, or_false] at member
    subst body
    exact packBody_noRand (b + 1)

theorem program_isDeterministic : program.IsDeterministic := decodeModule_noRand 0

def decodeContract (w h : ℕ) (values : List ℕ) : Contract where
  pre args mem := ∃ input output,
    args = [input, values.length, base h, output] ∧
    ListAt mem input (valuesWords h values) ∧
    input + (valuesWords h values).length ≤ output ∧ output + values.length < 2 ^ w ∧
    ∀ value ∈ values, value < 2 ^ w
  post args mem returned mem' :=
    returned = args.getD 0 0 + (valuesWords h values).length ∧
    ListAt mem' (args.getD 3 0) values ∧
    ∀ address, address < args.getD 3 0 ∨ args.getD 3 0 + values.length ≤ address →
      mem' address = mem address
  cost _ _ := 80 * (valuesWords h values).length + 20 * values.length + 10

/-- Correctness and the measured instruction bound for the fixed decoder. -/
theorem decode_meetsContract {w h b : ℕ} {program : Program}
    (smallWords : 2 < 2 ^ w) (baseLarge : 1 < base h)
    (installed : program.HasAt b (decodeModule b)) (values : List ℕ) :
    MeetsContract w program b (decodeContract w h values) := by
  have widthNonzero : w ≠ 0 := by
    intro zero
    subst w
    norm_num at smallWords
  have packing := pack_meetsContract (h := h) (by omega : 1 < 2 ^ w) (hasAt_tail installed)
  induction values with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, output, rfl, _, before, space, _⟩ := pre
      have inputWord : input < 2 ^ w := words input (by simp)
      apply runs_start_le
      unfold decodeBody
      wram_step
      · refine runs_ret_le (v := input) (by eval_expr) ?_ ?_
        · exact ⟨rfl, listAt_nil _ _, fun _ _ => rfl⟩
        · simp [decodeContract, valuesWords, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp [startState] at hcond
  | cons value values induction =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, output, rfl, inputAt, before, space, valuesBound⟩ := pre
      have inputWord : input < 2 ^ w := words input (by simp)
      have outputWord : output < 2 ^ w := by omega
      have baseWord : base h < 2 ^ w := words (base h) (by simp)
      have valueWord : value < 2 ^ w := valuesBound value (by simp)
      have countWord : values.length + 1 < 2 ^ w := words _ (by simp)
      have tailCountWord : values.length < 2 ^ w := by omega
      have tailValues : ∀ v ∈ values, v < 2 ^ w := fun v member => valuesBound v (by simp [member])
      have pieces : ListAt mem input (natWords h value) ∧
          ListAt mem (input + (natWords h value).length) (valuesWords h values) :=
        listAt_append.mp inputAt
      have headers := listAt_cons.mp pieces.1
      obtain ⟨countAt, digitsAt⟩ := listAt_cons.mp headers.2
      have countAt' : mem (input + 1) = (Nat.digits (base h) value).length := countAt
      have digitsAt' : ListAt mem (input + 2) (Nat.digits (base h) value) := by
        simpa only [Nat.add_assoc] using digitsAt
      have encodedLength : (valuesWords h (value :: values)).length =
          2 + (Nat.digits (base h) value).length + (valuesWords h values).length := by
        simp [valuesWords, natWords]
        omega
      have digitCountWord : (Nat.digits (base h) value).length < 2 ^ w := by omega
      have limbsEnd : input + 2 + (Nat.digits (base h) value).length < 2 ^ w := by omega
      have nextOutputWord : output + 1 < 2 ^ w := by simp only [List.length_cons] at space; omega
      have valid := valid_listAt digitsAt' (fun digit member => Nat.digits_lt_base baseLarge member)
      have packed := unsignedVal_digits digitsAt'
      apply runs_start_le
      unfold decodeBody
      wram_step
      · simp [startState] at hcond
      · refine runs_seq_assign_le (v := (Nat.digits (base h) value).length)
          (by eval_expr) ?_
        refine runs_seq_call_le packing
          (vs := [input + 2, (Nat.digits (base h) value).length, base h])
          (by eval_expr) (by wram_words) ?_ ?_
        · exact ⟨input + 2, (Nat.digits (base h) value).length, rfl,
            limbsEnd, valid, by
              change unsignedVal mem (input + 2) h (Nat.digits (base h) value).length < 2 ^ w
              rw [packed]
              exact valueWord⟩
        · intro packedValue mem' pos' packedPost
          change mem' = mem ∧ packedValue =
            unsignedVal mem (input + 2) h (Nat.digits (base h) value).length at packedPost
          obtain ⟨sameMemory, returned⟩ := packedPost
          subst mem'
          rw [packed] at returned
          subst packedValue
          refine runs_seq_store_le (x := output) (v := value) (by eval_expr) (by eval_expr) ?_
          let stored := Function.update mem output value
          have tailAt : ListAt stored (input + 2 + (Nat.digits (base h) value).length)
              (valuesWords h values) := by
            have framed := pieces.2.update_ge (x := output) (v := value) (by
              simp only [natWords, List.length_cons] at *
              omega)
            have shift : input + (natWords h value).length =
                input + 2 + (Nat.digits (base h) value).length := by
              simp only [natWords, List.length_cons]
              omega
            rw [shift] at framed
            exact framed
          refine runs_seq_call_le induction
            (vs := [input + 2 + (Nat.digits (base h) value).length,
              values.length, base h, output + 1])
            (by eval_expr; simp [Expr.eval, BinOp.eval, startState, widthNonzero, tailCountWord])
            (by wram_words) ?_ ?_
          · exact ⟨input + 2 + (Nat.digits (base h) value).length, output + 1,
              rfl, tailAt, by omega, by simp only [List.length_cons] at space; omega, tailValues⟩
          · intro finalInput finalMemory finalPos decoded
            obtain ⟨finalInput_eq, tailDecoded, frame⟩ := decoded
            change finalInput = input + 2 + (Nat.digits (base h) value).length +
              (valuesWords h values).length at finalInput_eq
            change ListAt finalMemory (output + 1) values at tailDecoded
            change ∀ address, address < output + 1 ∨ output + 1 + values.length ≤ address →
              finalMemory address = stored address at frame
            have finalInputWord : finalInput < 2 ^ w := by omega
            refine runs_ret_le (v := finalInput) (by eval_expr) ?_ ?_
            · change finalInput = input + (valuesWords h (value :: values)).length ∧
                ListAt finalMemory output (value :: values) ∧
                ∀ address, address < output ∨ output + (value :: values).length ≤ address →
                  finalMemory address = mem address
              refine ⟨?_, listAt_cons.mpr ⟨?_, tailDecoded⟩, ?_⟩
              · change finalInput = input + (valuesWords h (value :: values)).length
                omega
              · rw [frame output (Or.inl (by omega))]
                simp only [stored, Function.update_self]
              · intro address outside
                change address < output ∨ output + (value :: values).length ≤ address at outside
                rw [frame address (by simp only [List.length_cons] at outside; omega)]
                exact Function.update_of_ne (by simp only [List.length_cons] at outside; omega) _ _
            · simp only [decodeContract, packContract, List.getD_cons_zero, List.getD_cons_succ,
                List.length_cons, Expr.size_bin, Expr.size_reg, Expr.size_const, Expr.size_load,
                argsSize_cons, argsSize_nil]
              omega

end BuyAtBulkTight.Solver.ExecutableFlowDecoder

#print axioms BuyAtBulkTight.Solver.ExecutableFlowDecoder.decode_meetsContract
