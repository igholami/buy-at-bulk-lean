import BuyAtBulkTight.Solver.ExecutableInputLayout

set_option autoImplicit false

/-!
# A fixed writer for raw and signed MCF fields

The three-word tagged records are read by actual load instructions. Raw
fields are copied once; signed fields call the canonical dynamic-base
integer writer. The procedure preserves memory outside its output region.
-/

namespace BuyAtBulkTight.Solver.ExecutableInputWriter

open WordRAM MinCostFlow.Scaling.Machine ExecutableInputLayout ExecutableIntegerInput

/-- Arguments `[input, base, output]`. -/
def tokenBody (integerCall : ℕ) : Stmt :=
  .cond (.bin .eq (.load (.reg 0)) (.const 0))
    (.store (.reg 2) (.load (.bin .add (.reg 0) (.const 2))) ;;
     .ret (.bin .add (.reg 2) (.const 1)))
    (.call 3 integerCall [.load (.bin .add (.reg 0) (.const 1)),
      .load (.bin .add (.reg 0) (.const 2)), .reg 1, .reg 2] ;;
     .ret (.reg 3))

def tokenModule (b : ℕ) : List Stmt := tokenBody (b + 1) :: integerModule (b + 1)

theorem tokenModule_noRand (b : ℕ) : ∀ body ∈ tokenModule b, body.NoRand := by
  intro body member
  rcases List.mem_cons.mp member with rfl | member
  · simp only [tokenBody, Stmt.NoRand, and_self]
  · exact integerModule_noRand _ _ member

def tokenContract (w h : ℕ) (token : Token) : Contract where
  pre args mem := ∃ input output, args = [input, 2 ^ h, output] ∧
    ListAt mem input token.words ∧ input + 3 ≤ output ∧
    output + (token.encode h).length < 2 ^ w ∧ token.value.natAbs < 2 ^ w
  post args mem returned mem' :=
    returned = args.getD 2 0 + (token.encode h).length ∧
    ListAt mem' (args.getD 2 0) (token.encode h) ∧
    ∀ address, address < args.getD 2 0 ∨
      args.getD 2 0 + (token.encode h).length ≤ address → mem' address = mem address
  cost _ _ := 40 * (token.encode h).length + 140

theorem token_meetsContract {w h b : ℕ} {host : Program}
    (smallWords : 2 < 2 ^ w) (baseLarge : 1 < 2 ^ h)
    (installed : host.HasAt b (tokenModule b)) (token : Token) :
    MeetsContract w host b (tokenContract w h token) := by
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨input, output, rfl, recordAt, before, space, valueWord⟩ := pre
  have inputWord : input < 2 ^ w := words input (by simp)
  have outputWord : output < 2 ^ w := words output (by simp)
  have baseWord : 2 ^ h < 2 ^ w := words (2 ^ h) (by simp)
  have signAddressWord : input + 1 < 2 ^ w := by omega
  have valueAddressWord : input + 2 < 2 ^ w := by omega
  cases token with
  | raw value =>
      change ListAt mem input [0, 0, value] at recordAt
      obtain ⟨tagAt, rest⟩ := listAt_cons.mp recordAt
      obtain ⟨signAt, rest⟩ := listAt_cons.mp rest
      obtain ⟨magnitudeAt, _⟩ := listAt_cons.mp rest
      have magnitudeAt' : mem (input + 2) = value := by simpa only [Nat.add_assoc] using magnitudeAt
      change output + 1 < 2 ^ w at space
      change (value : ℤ).natAbs < 2 ^ w at valueWord
      rw [Int.natAbs_natCast] at valueWord
      apply runs_start_le
      unfold tokenBody
      wram_step
      · refine runs_seq_store_le (x := output) (v := value) (by eval_expr) (by eval_expr) ?_
        refine runs_ret_le (v := output + 1) (by eval_expr) ?_ ?_
        · change output + 1 = output + 1 ∧
            ListAt (Function.update mem output value) output [value] ∧
            ∀ address, address < output ∨ output + 1 ≤ address →
              Function.update mem output value address = mem address
          refine ⟨rfl, ?_, ?_⟩
          · rw [listAt_cons]
            exact ⟨Function.update_self _ _ _, listAt_nil _ _⟩
          · intro address outside
            rw [Function.update_of_ne (by omega)]
        · simp only [tokenContract, Token.encode, List.length_cons, List.length_nil,
            Expr.size_bin, Expr.size_load, Expr.size_reg, Expr.size_const]
          omega
      · simp [startState, tagAt] at hcond
  | integer value =>
      change ListAt mem input [1, if value < 0 then 1 else 0, value.natAbs] at recordAt
      obtain ⟨tagAt, rest⟩ := listAt_cons.mp recordAt
      obtain ⟨signAt, rest⟩ := listAt_cons.mp rest
      obtain ⟨magnitudeAt, _⟩ := listAt_cons.mp rest
      have magnitudeAt' : mem (input + 2) = value.natAbs := by simpa only [Nat.add_assoc] using magnitudeAt
      change value.natAbs < 2 ^ w at valueWord
      have signWord : (if value < 0 then 1 else 0 : ℕ) < 2 ^ w := by split <;> omega
      have integerCall := integer_meetsContract (w := w) smallWords baseLarge (hasAt_tail installed) value
      apply runs_start_le
      unfold tokenBody
      wram_step
      · simp [startState, tagAt] at hcond
      · refine runs_seq_call_le integerCall
          (vs := [if value < 0 then 1 else 0, value.natAbs, 2 ^ h, output])
          (by eval_expr) (by wram_words) ⟨output, rfl, space⟩ ?_
        intro returned finalMemory finalPos post
        change returned = output + (MinCostFlow.encodeInt h value).length ∧
          ListAt finalMemory output (MinCostFlow.encodeInt h value) ∧
          (∀ address, address < output ∨ output + (MinCostFlow.encodeInt h value).length ≤ address →
            finalMemory address = mem address) at post
        have returnedWord : returned < 2 ^ w := by rw [post.1]; exact space
        refine runs_ret_le (v := returned) (by eval_expr) post ?_
        simp only [tokenContract, integerContract, Token.encode, MinCostFlow.encodeInt,
          List.length_cons, Expr.size_bin, Expr.size_load, Expr.size_reg, Expr.size_const,
          argsSize_cons, argsSize_nil]
        omega

/-- Arguments `[input, numberOfFields, base, output]`. -/
def arrayBody (self tokenCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 1) (.const 0)) (.ret (.reg 3))
    (.call 4 tokenCall [.reg 0, .reg 2, .reg 3] ;;
     .call 5 self [.bin .add (.reg 0) (.const 3), .bin .sub (.reg 1) (.const 1), .reg 2, .reg 4] ;;
     .ret (.reg 5))

def arrayModule (b : ℕ) : List Stmt := arrayBody b (b + 1) :: tokenModule (b + 1)

theorem arrayModule_noRand (b : ℕ) : ∀ body ∈ arrayModule b, body.NoRand := by
  intro body member
  rcases List.mem_cons.mp member with rfl | member
  · simp only [arrayBody, Stmt.NoRand, and_self]
  · exact tokenModule_noRand _ _ member

def arrayContract (w h : ℕ) (tokens : List Token) : Contract where
  pre args mem := ∃ input output, args = [input, tokens.length, 2 ^ h, output] ∧
    ListAt mem input (records tokens) ∧ input + (records tokens).length ≤ output ∧
    output + (encoding h tokens).length < 2 ^ w ∧
    ∀ token ∈ tokens, token.value.natAbs < 2 ^ w
  post args mem returned mem' :=
    returned = args.getD 3 0 + (encoding h tokens).length ∧
    ListAt mem' (args.getD 3 0) (encoding h tokens) ∧
    ∀ address, address < args.getD 3 0 ∨ args.getD 3 0 + (encoding h tokens).length ≤ address →
      mem' address = mem address
  cost _ _ := 40 * (encoding h tokens).length + 200 * tokens.length + 10

/-- The exact concatenation is written in record order, without computing
any finite-type permutation or assuming an already encoded input list. -/
theorem array_meetsContract {w h b : ℕ} {host : Program}
    (smallWords : 3 < 2 ^ w) (baseLarge : 1 < 2 ^ h)
    (installed : host.HasAt b (arrayModule b)) (tokens : List Token) :
    MeetsContract w host b (arrayContract w h tokens) := by
  induction tokens with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, output, rfl, _, _, _, _⟩ := pre
      have outputWord : output < 2 ^ w := words output (by simp)
      apply runs_start_le
      unfold arrayBody
      wram_step
      · refine runs_ret_le (v := output) (by eval_expr) ?_ ?_
        · exact ⟨rfl, listAt_nil _ _, fun _ _ => rfl⟩
        · simp [arrayContract, encoding, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp [startState] at hcond
  | cons token tokens induction =>
      have tokenCall := token_meetsContract (w := w) (h := h)
        (by omega : 2 < 2 ^ w) baseLarge (hasAt_tail installed) token
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, output, rfl, recordsAt, before, space, valuesWord⟩ := pre
      have inputWord : input < 2 ^ w := words input (by simp)
      have outputWord : output < 2 ^ w := words output (by simp)
      have baseWord : 2 ^ h < 2 ^ w := words (2 ^ h) (by simp)
      have countWord : tokens.length + 1 < 2 ^ w := words _ (by simp)
      have tailCountWord : tokens.length < 2 ^ w := by omega
      have valueWord := valuesWord token (by simp)
      have tailValues : ∀ t ∈ tokens, t.value.natAbs < 2 ^ w :=
        fun t member => valuesWord t (by simp [member])
      have encodedLength : (encoding h (token :: tokens)).length =
          (token.encode h).length + (encoding h tokens).length := List.length_append
      have recordsLength : (records (token :: tokens)).length = 3 + (records tokens).length := by
        simp only [records_cons, List.length_append, Token.words_length]
      have nextInputWord : input + 3 < 2 ^ w := by omega
      have pieces : ListAt mem input token.words ∧
          ListAt mem (input + token.words.length) (records tokens) := listAt_append.mp recordsAt
      have tailAt : ListAt mem (input + 3) (records tokens) := by
        simpa only [Token.words_length] using pieces.2
      apply runs_start_le
      unfold arrayBody
      wram_step
      · simp [startState] at hcond
      · refine runs_seq_call_le tokenCall (vs := [input, 2 ^ h, output])
          (by eval_expr) (by wram_words) ?_ ?_
        · exact ⟨input, output, rfl, pieces.1, by omega, by omega, valueWord⟩
        · intro nextOutput tokenMemory tokenPos tokenPost
          change nextOutput = output + (token.encode h).length ∧
            ListAt tokenMemory output (token.encode h) ∧
            (∀ address, address < output ∨ output + (token.encode h).length ≤ address →
              tokenMemory address = mem address) at tokenPost
          obtain ⟨nextOutput_eq, tokenAt, tokenFrame⟩ := tokenPost
          subst nextOutput
          have nextOutputWord : output + (token.encode h).length < 2 ^ w := by omega
          have tailAt' : ListAt tokenMemory (input + 3) (records tokens) :=
            tailAt.of_agree_below (by omega) (fun address below => tokenFrame address (Or.inl below))
          refine runs_seq_call_le induction
            (vs := [input + 3, tokens.length, 2 ^ h, output + (token.encode h).length])
            (by eval_expr; simp [Expr.eval, BinOp.eval, startState,
              show 1 < 2 ^ w by omega, tailCountWord]) (by wram_words) ?_ ?_
          · exact ⟨input + 3, output + (token.encode h).length, rfl, tailAt', by omega, by omega, tailValues⟩
          · intro returned finalMemory finalPos tailPost
            change returned = output + (token.encode h).length + (encoding h tokens).length ∧
              ListAt finalMemory (output + (token.encode h).length) (encoding h tokens) ∧
              (∀ address, address < output + (token.encode h).length ∨
                output + (token.encode h).length + (encoding h tokens).length ≤ address →
                finalMemory address = tokenMemory address) at tailPost
            obtain ⟨returned_eq, finalTail, tailFrame⟩ := tailPost
            have returnedWord : returned < 2 ^ w := by omega
            refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
            · change returned = output + (encoding h (token :: tokens)).length ∧
                ListAt finalMemory output (encoding h (token :: tokens)) ∧
                ∀ address, address < output ∨ output + (encoding h (token :: tokens)).length ≤ address →
                  finalMemory address = mem address
              refine ⟨by omega, ?_, ?_⟩
              · rw [encoding_cons, listAt_append]
                exact ⟨tokenAt.of_agree_below le_rfl
                  (fun address below => tailFrame address (Or.inl below)), finalTail⟩
              · intro address outside
                exact (tailFrame address (by omega)).trans (tokenFrame address (by omega))
            · simp only [arrayContract, tokenContract, List.length_cons,
                Expr.size_bin, Expr.size_reg, Expr.size_const, argsSize_cons, argsSize_nil]
              omega

end BuyAtBulkTight.Solver.ExecutableInputWriter

#print axioms BuyAtBulkTight.Solver.ExecutableInputWriter.token_meetsContract
#print axioms BuyAtBulkTight.Solver.ExecutableInputWriter.array_meetsContract
