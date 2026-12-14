import BuyAtBulkTight.External.MinCostFlow.Statement.Problem
import BuyAtBulkTight.External.MinCostFlow.Scaling.ModulePlacement
import BuyAtBulkTight.External.WordRAM.Tactic
import BuyAtBulkTight.External.WordRAM.Memory
import Mathlib.Data.Nat.Digits.Lemmas

set_option autoImplicit false

/-!
# Machine construction of canonical integer input words

This dynamic-base writer stops when the quotient is zero and emits exactly
`Nat.digits`, followed by the canonical sign/count header used by the MCF
input format. Its syntax is independent of the input width. All writes and
recursive calls are counted; no list encoding is assumed to appear for free.

The recursive proof follows the heap-writing pattern of the Apache-2.0
upstream module `MinCostFlow/Num/LoadSmall.lean`, commit
ed429e34c6c83449d922cad76e1cb47f26d7c4bf, by Mahdi JafariRaviz. The adaptation
uses a dynamic base, stops at zero, and proves the variable-length canonical
encoding rather than a fixed-width padded representation.
-/

namespace BuyAtBulkTight.Solver.ExecutableIntegerInput

open WordRAM MinCostFlow.Scaling.Machine

/-- Arguments `[value, base, output]`. -/
def digitsBody (self : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 0) (.const 0)) (.ret (.reg 2))
    (.store (.reg 2) (.bin .mod (.reg 0) (.reg 1)) ;;
     .call 3 self [.bin .div (.reg 0) (.reg 1), .reg 1, .bin .add (.reg 2) (.const 1)] ;;
     .ret (.reg 3))

def digitsModule (b : ℕ) : List Stmt := [digitsBody b]

def digitsContract (w : ℕ) : Contract where
  pre args _ := ∃ value base output, args = [value, base, output] ∧
    1 < base ∧ output + (Nat.digits base value).length < 2 ^ w
  post args mem returned mem' :=
    let output := args.getD 2 0
    let digits := Nat.digits (args.getD 1 0) (args.getD 0 0)
    returned = output + digits.length ∧ ListAt mem' output digits ∧
    ∀ address, address < output ∨ output + digits.length ≤ address → mem' address = mem address
  cost args _ := 40 * (Nat.digits (args.getD 1 0) (args.getD 0 0)).length + 10

theorem digitsModule_noRand (b : ℕ) : ∀ body ∈ digitsModule b, body.NoRand := by
  intro body member
  have same : body = digitsBody b := by simpa only [digitsModule, List.mem_singleton] using member
  subst body
  simp only [digitsBody, Stmt.NoRand, and_self]

/-- Each recursion writes the actual next digit and decreases the value. -/
theorem digits_meetsContract {w b : ℕ} {host : Program}
    (smallWords : 1 < 2 ^ w) (installed : host.HasAt b (digitsModule b)) :
    MeetsContract w host b (digitsContract w) := by
  apply meetsContract_of_rec (fun args _ => args.getD 0 0) installed.head
  intro k induction args mem pos coins words pre measure
  obtain ⟨value, base, output, rfl, baseLarge, space⟩ := pre
  change value = k at measure
  subst k
  have valueWord : value < 2 ^ w := words value (by simp)
  have baseWord : base < 2 ^ w := words base (by simp)
  have outputWord : output < 2 ^ w := words output (by simp)
  have quotientWord : value / base < 2 ^ w :=
    (Nat.div_le_self _ _).trans_lt valueWord
  have remainderWord : value % base < 2 ^ w :=
    (Nat.mod_lt _ (by omega)).trans baseWord
  apply runs_start_le
  unfold digitsBody
  wram_step
  · have zero : value = 0 := by simpa only [startState, List.getD_cons_zero] using hcond
    subst value
    refine runs_ret_le (v := output) (by eval_expr) ?_ ?_
    · change output = output + (Nat.digits base 0).length ∧
        ListAt mem output (Nat.digits base 0) ∧
        ∀ address, address < output ∨ output + (Nat.digits base 0).length ≤ address →
          mem address = mem address
      rw [Nat.digits_zero]
      exact ⟨rfl, listAt_nil mem output, fun _ _ => rfl⟩
    · simp [digitsContract, Expr.size_bin, Expr.size_reg, Expr.size_const]
  · have nonzero : value ≠ 0 := by simpa only [startState, List.getD_cons_zero] using hcond
    have expansion := Nat.digits_eq_cons_digits_div baseLarge nonzero
    have length : (Nat.digits base value).length = (Nat.digits base (value / base)).length + 1 := by
      rw [expansion, List.length_cons]
    have nextWord : output + 1 < 2 ^ w := by omega
    have decrease : value / base < value := Nat.div_lt_self (Nat.pos_of_ne_zero nonzero) baseLarge
    refine runs_seq_store_le (x := output) (v := value % base) (by eval_expr) (by eval_expr) ?_
    have recursive : MeetsContract w host b
        ((digitsContract w).below (fun args _ => args.getD 0 0) value) := induction
    refine runs_seq_call_le recursive (vs := [value / base, base, output + 1])
      (by eval_expr) (by wram_words) ?_ ?_
    · exact ⟨⟨_, _, _, rfl, baseLarge, by omega⟩, decrease⟩
    · intro returned finalMemory finalPos post
      change returned = output + 1 + (Nat.digits base (value / base)).length ∧
        ListAt finalMemory (output + 1) (Nat.digits base (value / base)) ∧
        (∀ address, address < output + 1 ∨
          output + 1 + (Nat.digits base (value / base)).length ≤ address →
          finalMemory address = Function.update mem output (value % base) address) at post
      obtain ⟨returned_eq, digitsAt, frame⟩ := post
      have returnedWord : returned < 2 ^ w := by omega
      refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
      · change returned = output + (Nat.digits base value).length ∧
          ListAt finalMemory output (Nat.digits base value) ∧
          ∀ address, address < output ∨ output + (Nat.digits base value).length ≤ address →
            finalMemory address = mem address
        refine ⟨by omega, ?_, ?_⟩
        · rw [expansion, listAt_cons]
          exact ⟨(frame output (Or.inl (by omega))).trans (Function.update_self _ _ _), digitsAt⟩
        · intro address outside
          rw [frame address (by omega), Function.update_of_ne (by omega)]
      · simp only [digitsContract, Contract.below, List.getD_cons_zero, List.getD_cons_succ,
          Expr.size_bin, Expr.size_reg, Expr.size_const, argsSize_cons, argsSize_nil]
        omega

/-- Arguments `[sign, magnitude, base, output]`. The digit call supplies the
endpoint, so the stored limb count is computed rather than passed as data. -/
def integerBody (digits : ℕ) : Stmt :=
  .store (.reg 3) (.reg 0) ;;
  .call 4 digits [.reg 1, .reg 2, .bin .add (.reg 3) (.const 2)] ;;
  .store (.bin .add (.reg 3) (.const 1))
    (.bin .sub (.reg 4) (.bin .add (.reg 3) (.const 2))) ;;
  .ret (.reg 4)

def integerModule (b : ℕ) : List Stmt := integerBody (b + 1) :: digitsModule (b + 1)

def integerContract (w h : ℕ) (value : ℤ) : Contract where
  pre args _ := ∃ output,
    args = [if value < 0 then 1 else 0, value.natAbs, 2 ^ h, output] ∧
    output + (MinCostFlow.encodeInt h value).length < 2 ^ w
  post args mem returned mem' :=
    returned = args.getD 3 0 + (MinCostFlow.encodeInt h value).length ∧
    ListAt mem' (args.getD 3 0) (MinCostFlow.encodeInt h value) ∧
    ∀ address, address < args.getD 3 0 ∨
      args.getD 3 0 + (MinCostFlow.encodeInt h value).length ≤ address → mem' address = mem address
  cost _ _ := 40 * (Nat.digits (2 ^ h) value.natAbs).length + 100

theorem integerModule_noRand (b : ℕ) : ∀ body ∈ integerModule b, body.NoRand := by
  intro body member
  rcases List.mem_cons.mp member with rfl | member
  · simp only [integerBody, Stmt.NoRand, and_self]
  · exact digitsModule_noRand _ _ member

/-- The fixed writer constructs the exact canonical upstream integer words
and preserves every word outside its output interval. -/
theorem integer_meetsContract {w h b : ℕ} {host : Program}
    (smallWords : 2 < 2 ^ w) (baseLarge : 1 < 2 ^ h)
    (installed : host.HasAt b (integerModule b)) (value : ℤ) :
    MeetsContract w host b (integerContract w h value) := by
  have digitsCall := digits_meetsContract (w := w) (by omega : 1 < 2 ^ w) (hasAt_tail installed)
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨output, rfl, space⟩ := pre
  let sign : ℕ := if value < 0 then 1 else 0
  let digits := Nat.digits (2 ^ h) value.natAbs
  have length : (MinCostFlow.encodeInt h value).length = digits.length + 2 := by
    simp only [MinCostFlow.encodeInt, List.length_cons, digits]
  have signWord : sign < 2 ^ w := by dsimp only [sign]; split <;> omega
  have valueWord : value.natAbs < 2 ^ w := words value.natAbs (by simp)
  have baseWord : 2 ^ h < 2 ^ w := words (2 ^ h) (by simp)
  have outputWord : output < 2 ^ w := words output (by simp)
  have countAddressWord : output + 1 < 2 ^ w := by omega
  have digitsAddressWord : output + 2 < 2 ^ w := by omega
  have countWord : digits.length < 2 ^ w := by omega
  apply runs_start_le
  unfold integerBody
  refine runs_seq_store_le (x := output) (v := sign) (by eval_expr) (by eval_expr) ?_
  refine runs_seq_call_le digitsCall (vs := [value.natAbs, 2 ^ h, output + 2])
    (by eval_expr) (by wram_words) ?_ ?_
  · exact ⟨_, _, _, rfl, baseLarge, by change output + 2 + digits.length < 2 ^ w; omega⟩
  · intro returned digitMemory digitPos post
    change returned = output + 2 + digits.length ∧ ListAt digitMemory (output + 2) digits ∧
      (∀ address, address < output + 2 ∨ output + 2 + digits.length ≤ address →
        digitMemory address = Function.update mem output sign address) at post
    obtain ⟨returned_eq, digitsAt, digitFrame⟩ := post
    have returnedWord : returned < 2 ^ w := by omega
    have count_eq : returned - (output + 2) = digits.length := by omega
    refine runs_seq_store_le (x := output + 1) (v := digits.length)
      (by eval_expr)
      (by eval_expr; simp [Expr.eval, BinOp.eval, startState, smallWords,
        digitsAddressWord, count_eq, countWord]) ?_
    let finalMemory := Function.update digitMemory (output + 1) digits.length
    have signedAt : finalMemory output = sign := by
      dsimp only [finalMemory]
      rw [Function.update_of_ne (by omega), digitFrame output (Or.inl (by omega)), Function.update_self]
    have countAt : finalMemory (output + 1) = digits.length := Function.update_self _ _ _
    have finalDigits : ListAt finalMemory (output + 2) digits :=
      digitsAt.update_lt (by omega)
    refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
    · change returned = output + (MinCostFlow.encodeInt h value).length ∧
        ListAt finalMemory output (MinCostFlow.encodeInt h value) ∧
        ∀ address, address < output ∨ output + (MinCostFlow.encodeInt h value).length ≤ address →
          finalMemory address = mem address
      refine ⟨by omega, ?_, ?_⟩
      · change ListAt finalMemory output (sign :: digits.length :: digits)
        rw [listAt_cons, listAt_cons]
        exact ⟨signedAt, countAt, by simpa only [Nat.add_assoc] using finalDigits⟩
      · intro address outside
        dsimp only [finalMemory]
        rw [Function.update_of_ne (by omega), digitFrame address (by omega),
          Function.update_of_ne (by omega)]
    · simp only [integerContract, digitsContract, List.getD_cons_zero, List.getD_cons_succ,
        Expr.size_bin, Expr.size_reg, Expr.size_const, argsSize_cons, argsSize_nil]
      omega

end BuyAtBulkTight.Solver.ExecutableIntegerInput

#print axioms BuyAtBulkTight.Solver.ExecutableIntegerInput.digits_meetsContract
#print axioms BuyAtBulkTight.Solver.ExecutableIntegerInput.integer_meetsContract
