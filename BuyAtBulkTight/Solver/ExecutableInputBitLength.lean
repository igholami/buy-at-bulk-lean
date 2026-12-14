import BuyAtBulkTight.Solver.ExecutableInputLayout
import BuyAtBulkTight.External.MinCostFlow.Num.IPM.BitLength

set_option autoImplicit false

/-!
# Computing the canonical input width from the actual stored fields

The original upstream binary-length machine is used unchanged. A small
wrapper accounts for the sign bit and the canonical one-digit zero, exactly
as `MinCostFlow.intBits` requires. The subsequent record scan will sum these
quantities in the same order as `Instance.bitLength`.
-/

namespace BuyAtBulkTight.Solver.ExecutableInputBitLength

open WordRAM MinCostFlow MinCostFlow.Num.IPM MinCostFlow.Scaling.Machine ExecutableInputLayout

theorem size_eq_log_add_one {value : ℕ} (nonzero : value ≠ 0) :
    value.size = Nat.log 2 value + 1 := by
  apply Nat.le_antisymm
  · exact Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) value)
  · exact Nat.lt_size.mpr (Nat.pow_log_le_self 2 nonzero)

theorem intBits_eq (value : ℕ) :
    intBits (value : ℤ) = if value = 0 then 2 else value.size + 1 := by
  by_cases zero : value = 0
  · subst value
    simp [intBits]
  · rw [if_neg zero, size_eq_log_add_one zero]
    simp [intBits, Nat.add_assoc]

/-- Arguments `[magnitude]`. -/
def integerBitsBody (binaryBits : ℕ) : Stmt :=
  .call 1 binaryBits [.reg 0] ;;
  .cond (.bin .eq (.reg 1) (.const 0)) (.ret (.const 2))
    (.ret (.bin .add (.reg 1) (.const 1)))

def integerBitsModule (b : ℕ) : List Stmt :=
  integerBitsBody (b + 1) :: bitLengthModule (b + 1)

theorem integerBitsModule_noRand (b : ℕ) : ∀ body ∈ integerBitsModule b, body.NoRand := by
  intro body member
  rcases List.mem_cons.mp member with rfl | member
  · simp only [integerBitsBody, Stmt.NoRand, and_self]
  · exact bitLengthModule_noRand _ _ member

def integerBitsContract (w : ℕ) : Contract where
  pre args _ := ∃ value, args = [value] ∧ intBits (value : ℤ) < 2 ^ w
  post args mem returned mem' := mem' = mem ∧ returned = intBits ((args.getD 0 0 : ℕ) : ℤ)
  cost args _ := 14 * (args.getD 0 0).size + 30

theorem integerBits_meetsContract {w b : ℕ} {host : Program}
    (smallWords : 2 < 2 ^ w) (installed : host.HasAt b (integerBitsModule b)) :
    MeetsContract w host b (integerBitsContract w) := by
  have binaryCall := bitLength_meetsContract smallWords (hasAt_tail installed)
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨value, rfl, resultWord⟩ := pre
  have valueWord : value < 2 ^ w := words value (by simp)
  have sizeWord : value.size < 2 ^ w := (size_le_value value).trans_lt valueWord
  apply runs_start_le
  unfold integerBitsBody
  refine runs_seq_call_le binaryCall (vs := [value]) (by eval_expr) (by wram_words)
    ⟨value, rfl⟩ ?_
  intro binarySize finalMemory finalPos post
  change finalMemory = mem ∧ binarySize = value.size at post
  obtain ⟨sameMemory, size_eq⟩ := post
  subst finalMemory
  subst binarySize
  wram_step
  · have zeroSize : value.size = 0 := by simpa only [startState, List.getD_cons_zero] using hcond
    have zero := Nat.size_eq_zero.mp zeroSize
    refine runs_ret_le (v := 2) (by eval_expr) ?_ ?_
    · change mem = mem ∧ 2 = intBits (value : ℤ)
      exact ⟨rfl, by rw [zero]; simp [intBits]⟩
    · simp only [integerBitsContract, bitLengthContract, List.getD_cons_zero,
        Expr.size_reg, Expr.size_bin, Expr.size_const, argsSize_cons, argsSize_nil]
      omega
  · have nonzeroSize : value.size ≠ 0 := by simpa only [startState, List.getD_cons_zero] using hcond
    have nonzero : value ≠ 0 := fun zero => nonzeroSize (by rw [zero]; rfl)
    have bits_eq : intBits (value : ℤ) = value.size + 1 := by rw [intBits_eq, if_neg nonzero]
    have successorWord : value.size + 1 < 2 ^ w := by rw [← bits_eq]; exact resultWord
    refine runs_ret_le (v := value.size + 1) (by eval_expr) ?_ ?_
    · exact ⟨rfl, bits_eq.symm⟩
    · simp only [integerBitsContract, bitLengthContract, List.getD_cons_zero,
        Expr.size_reg, Expr.size_bin, Expr.size_const, argsSize_cons, argsSize_nil]
      omega

/-- Arguments `[input, numberOfFields]`. -/
def scanBody (self integerBits : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 1) (.const 0)) (.ret (.const 0))
    (.call 2 integerBits [.load (.bin .add (.reg 0) (.const 2))] ;;
     .call 3 self [.bin .add (.reg 0) (.const 3), .bin .sub (.reg 1) (.const 1)] ;;
     .ret (.bin .add (.reg 2) (.reg 3)))

def scanModule (b : ℕ) : List Stmt := scanBody b (b + 1) :: integerBitsModule (b + 1)

theorem scanModule_noRand (b : ℕ) : ∀ body ∈ scanModule b, body.NoRand := by
  intro body member
  rcases List.mem_cons.mp member with rfl | member
  · simp only [scanBody, Stmt.NoRand, and_self]
  · exact integerBitsModule_noRand _ _ member

def scanContract (w : ℕ) (tokens : List Token) : Contract where
  pre args mem := ∃ input, args = [input, tokens.length] ∧
    ListAt mem input (records tokens) ∧ input + (records tokens).length < 2 ^ w ∧
    bits tokens < 2 ^ w ∧ ∀ token ∈ tokens, token.value.natAbs < 2 ^ w
  post _ mem returned mem' := mem' = mem ∧ returned = bits tokens
  cost _ _ := 40 * bits tokens + 100 * tokens.length + 10

theorem record_magnitude_at {mem : ℕ → ℕ} {input : ℕ} {token : Token}
    (recordAt : ListAt mem input token.words) : mem (input + 2) = token.value.natAbs := by
  cases token with
  | raw value =>
      obtain ⟨_, rest⟩ := listAt_cons.mp recordAt
      obtain ⟨_, rest⟩ := listAt_cons.mp rest
      obtain ⟨valueAt, _⟩ := listAt_cons.mp rest
      simpa only [Nat.add_assoc, Token.value, Int.natAbs_natCast] using valueAt
  | integer value =>
      obtain ⟨_, rest⟩ := listAt_cons.mp recordAt
      obtain ⟨_, rest⟩ := listAt_cons.mp rest
      obtain ⟨valueAt, _⟩ := listAt_cons.mp rest
      simpa only [Nat.add_assoc, Token.value] using valueAt

theorem magnitude_bits (token : Token) :
    intBits (token.value.natAbs : ℤ) = intBits token.value := by
  simp only [intBits, Int.natAbs_natCast]

theorem magnitude_size_le (token : Token) : token.value.natAbs.size ≤ intBits token.value := by
  rw [← magnitude_bits, intBits_eq]
  split
  · rename_i zero
    rw [zero]
    decide
  · omega

/-- An actual read-only scan computes the complete bit count of the stored
records. The bound includes every invocation of the binary-length machine. -/
theorem scan_meetsContract {w b : ℕ} {host : Program}
    (smallWords : 3 < 2 ^ w) (installed : host.HasAt b (scanModule b)) (tokens : List Token) :
    MeetsContract w host b (scanContract w tokens) := by
  have integerCall := integerBits_meetsContract (w := w) (by omega : 2 < 2 ^ w) (hasAt_tail installed)
  induction tokens with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, rfl, _, _, _, _⟩ := pre
      apply runs_start_le
      unfold scanBody
      wram_step
      · refine runs_ret_le (v := 0) (by eval_expr) ?_ ?_
        · exact ⟨rfl, rfl⟩
        · simp [scanContract, bits, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp [startState] at hcond
  | cons token tokens induction =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, rfl, recordsAt, space, totalWord, valuesWord⟩ := pre
      have inputWord : input < 2 ^ w := words input (by simp)
      have countWord : tokens.length + 1 < 2 ^ w := words _ (by simp)
      have tailCountWord : tokens.length < 2 ^ w := by omega
      have magnitudeWord := valuesWord token (by simp)
      have tailValues : ∀ t ∈ tokens, t.value.natAbs < 2 ^ w :=
        fun t member => valuesWord t (by simp [member])
      have recordsLength : (records (token :: tokens)).length = 3 + (records tokens).length := by
        simp only [records_cons, List.length_append, Token.words_length]
      have inputNextWord : input + 3 < 2 ^ w := by omega
      have magnitudeAddressWord : input + 2 < 2 ^ w := by omega
      have bitSum : bits (token :: tokens) = intBits token.value + bits tokens := rfl
      have headWord : intBits token.value < 2 ^ w := by omega
      have tailWord : bits tokens < 2 ^ w := by omega
      have magnitudeBitWord : intBits (token.value.natAbs : ℤ) < 2 ^ w := by
        rw [magnitude_bits]
        exact headWord
      have pieces : ListAt mem input token.words ∧
          ListAt mem (input + token.words.length) (records tokens) := listAt_append.mp recordsAt
      have magnitudeAt := record_magnitude_at pieces.1
      have tailAt : ListAt mem (input + 3) (records tokens) := by
        simpa only [Token.words_length] using pieces.2
      apply runs_start_le
      unfold scanBody
      wram_step
      · simp [startState] at hcond
      · refine runs_seq_call_le integerCall (vs := [token.value.natAbs])
          (by eval_expr) (by wram_words) ⟨_, rfl, magnitudeBitWord⟩ ?_
        intro headBits headMemory headPos headPost
        change headMemory = mem ∧ headBits = intBits (token.value.natAbs : ℤ) at headPost
        rw [magnitude_bits] at headPost
        obtain ⟨sameHeadMemory, head_eq⟩ := headPost
        subst headMemory
        subst headBits
        refine runs_seq_call_le induction (vs := [input + 3, tokens.length])
          (by eval_expr; simp [Expr.eval, BinOp.eval, startState,
            show 1 < 2 ^ w by omega, tailCountWord]) (by wram_words) ?_ ?_
        · exact ⟨input + 3, rfl, tailAt, by omega, tailWord, tailValues⟩
        · intro tailBits finalMemory finalPos tailPost
          change finalMemory = mem ∧ tailBits = bits tokens at tailPost
          obtain ⟨sameFinalMemory, tail_eq⟩ := tailPost
          subst finalMemory
          subst tailBits
          have sumWord : intBits token.value + bits tokens < 2 ^ w := by omega
          refine runs_ret_le (v := intBits token.value + bits tokens) (by eval_expr) ⟨rfl, rfl⟩ ?_
          have sizeBound := magnitude_size_le token
          simp only [scanContract, integerBitsContract, List.length_cons, List.getD_cons_zero,
            Expr.size_bin, Expr.size_reg, Expr.size_const, Expr.size_load,
            argsSize_cons, argsSize_nil]
          omega

end BuyAtBulkTight.Solver.ExecutableInputBitLength

#print axioms BuyAtBulkTight.Solver.ExecutableInputBitLength.integerBits_meetsContract
#print axioms BuyAtBulkTight.Solver.ExecutableInputBitLength.scan_meetsContract
