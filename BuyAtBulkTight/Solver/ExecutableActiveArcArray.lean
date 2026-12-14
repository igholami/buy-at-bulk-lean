import BuyAtBulkTight.Solver.ExecutableActiveArc

set_option autoImplicit false

/-!
# A counted residual block built from stored first-flow cells

Each original record and its matching flow word are read once. The output
preserves their order and writes exactly one active forward or reverse
record per input arc. The two arrays may share other memory, but both are
strictly before the fresh output block.
-/

namespace BuyAtBulkTight.Solver.ExecutableActiveArcArray

open WordRAM MinCostFlow.Scaling.Machine ExecutableGraphRecords

def inputWords (items : List (ArcRecord × ℕ)) : List ℕ :=
  items.flatMap (fun item => item.1.words)

def flowWords (items : List (ArcRecord × ℕ)) : List ℕ := items.map Prod.snd

def outputWords (reverse : Bool) (n : ℕ) (items : List (ArcRecord × ℕ)) : List ℕ :=
  items.flatMap (fun item => (ExecutableActiveArc.activeArc reverse n item.1 item.2).words)

theorem inputWords_length (items : List (ArcRecord × ℕ)) :
    (inputWords items).length = 5 * items.length := by
  induction items with
  | nil => rfl
  | cons item items induction =>
      simp only [inputWords, List.flatMap_cons, List.length_append, List.length_cons] at *
      change 5 + _ = _
      omega

theorem flowWords_length (items : List (ArcRecord × ℕ)) :
    (flowWords items).length = items.length := List.length_map _

theorem outputWords_length (reverse : Bool) (n : ℕ) (items : List (ArcRecord × ℕ)) :
    (outputWords reverse n items).length = 5 * items.length := by
  induction items with
  | nil => rfl
  | cons item items induction =>
      simp only [outputWords, List.flatMap_cons, List.length_append, List.length_cons] at *
      change 5 + _ = _
      omega

/-- Arguments `[arcRecords, flowValues, arcCount, vertexCount, output]`. -/
def body (self arcCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 2) (.const 0)) (.ret (.reg 4))
    (.call 5 arcCall [.reg 0, .reg 1, .reg 3, .reg 4] ;;
     .call 6 self [.bin .add (.reg 0) (.const 5), .bin .add (.reg 1) (.const 1),
       .bin .sub (.reg 2) (.const 1), .reg 3, .reg 5] ;;
     .ret (.reg 6))

def module (reverse : Bool) (b : ℕ) : List Stmt :=
  body b (b + 1) :: ExecutableActiveArc.module reverse (b + 1)

def contract (w : ℕ) (reverse : Bool) (n : ℕ) (items : List (ArcRecord × ℕ)) : Contract where
  pre args mem := ∃ input flowInput output, args = [input, flowInput, items.length, n, output] ∧
    ListAt mem input (inputWords items) ∧ ListAt mem flowInput (flowWords items) ∧
    input + (inputWords items).length ≤ output ∧ flowInput + items.length ≤ output ∧
    output + (outputWords reverse n items).length < 2 ^ w ∧ n + 1 < 2 ^ w ∧
    (∀ value ∈ inputWords items, value < 2 ^ w) ∧ ∀ value ∈ flowWords items, value < 2 ^ w
  post args mem returned mem' :=
    returned = args.getD 4 0 + (outputWords reverse n items).length ∧
    ListAt mem' (args.getD 4 0) (outputWords reverse n items) ∧
    ∀ address, address < args.getD 4 0 ∨ args.getD 4 0 + (outputWords reverse n items).length ≤ address →
      mem' address = mem address
  cost _ _ := 300 * items.length + 20

theorem meetsContract {w b : ℕ} {host : Program}
    (smallWords : 5 < 2 ^ w) (reverse : Bool) (installed : host.HasAt b (module reverse b))
    (n : ℕ) (items : List (ArcRecord × ℕ)) :
    MeetsContract w host b (contract w reverse n items) := by
  induction items with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, flowInput, output, rfl, _, _, _, _, _, _, _, _⟩ := pre
      have outputWord : output < 2 ^ w := words output (by simp)
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_ret_le (v := output) (by eval_expr) ?_ ?_
        · exact ⟨rfl, listAt_nil _ _, fun _ _ => rfl⟩
        · simp [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp at hcond
  | cons item items induction =>
      have arcCall := ExecutableActiveArc.meetsContract (w := w) reverse (hasAt_tail installed)
        n item.1 item.2
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, flowInput, output, rfl, inputAt, flowAt, before, flowBefore,
        space, nWord, fieldsWord, flowsWord⟩ := pre
      have inputWord : input < 2 ^ w := words input (by simp)
      have flowInputWord : flowInput < 2 ^ w := words flowInput (by simp)
      have outputWord : output < 2 ^ w := words output (by simp)
      have countWord : items.length + 1 < 2 ^ w := words _ (by simp)
      have tailCountWord : items.length < 2 ^ w := by omega
      have vertexWord : n < 2 ^ w := by omega
      have inputLength : (inputWords (item :: items)).length = 5 + (inputWords items).length := by
        simp only [inputWords, List.flatMap_cons, List.length_append]
        rfl
      have outputLength : (outputWords reverse n (item :: items)).length =
          5 + (outputWords reverse n items).length := by
        simp only [outputWords, List.flatMap_cons, List.length_append]
        rfl
      have nextInputWord : input + 5 < 2 ^ w := by omega
      have nextFlowWord : flowInput + 1 < 2 ^ w := by simp only [List.length_cons] at flowBefore; omega
      have nextOutputWord : output + 5 < 2 ^ w := by omega
      have parts : ListAt mem input item.1.words ∧ ListAt mem (input + 5) (inputWords items) :=
        listAt_append.mp inputAt
      have flowParts : mem flowInput = item.2 ∧ ListAt mem (flowInput + 1) (flowWords items) :=
        listAt_cons.mp flowAt
      have arcWords : ∀ value ∈ item.1.words, value < 2 ^ w := by
        intro value member
        exact fieldsWord value (List.mem_append_left _ member)
      have tailWords : ∀ value ∈ inputWords items, value < 2 ^ w := by
        intro value member
        exact fieldsWord value (List.mem_append_right _ member)
      have currentFlowWord : item.2 < 2 ^ w := flowsWord _ (List.mem_cons_self)
      have tailFlowWords : ∀ value ∈ flowWords items, value < 2 ^ w := by
        intro value member
        exact flowsWord value (List.mem_cons_of_mem _ member)
      apply runs_start_le
      unfold body
      wram_step
      · simp at hcond
      · refine runs_seq_call_le arcCall (vs := [input, flowInput, n, output])
          (by eval_expr) (by wram_words) ?_ ?_
        · exact ⟨input, flowInput, output, rfl, parts.1, flowParts.1, by omega,
            by simp only [List.length_cons] at flowBefore; omega,
            nextOutputWord, nWord, currentFlowWord, arcWords⟩
        · intro nextOutput arcMemory arcPos arcPost
          change nextOutput = output + 5 ∧
            ListAt arcMemory output (ExecutableActiveArc.activeArc reverse n item.1 item.2).words ∧
            (∀ address, address < output ∨ output + 5 ≤ address → arcMemory address = mem address) at arcPost
          obtain ⟨nextOutput_eq, arcAt, arcFrame⟩ := arcPost
          subst nextOutput
          have tailAt : ListAt arcMemory (input + 5) (inputWords items) :=
            parts.2.of_agree_below (by omega) (fun address below => arcFrame address (Or.inl below))
          have tailFlowAt : ListAt arcMemory (flowInput + 1) (flowWords items) :=
            flowParts.2.of_agree_below
              (by rw [flowWords_length]; simp only [List.length_cons] at flowBefore; omega)
              (fun address below => arcFrame address (Or.inl below))
          refine runs_seq_call_le induction (vs := [input + 5, flowInput + 1, items.length, n, output + 5])
            (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState,
              show 1 < 2 ^ w by omega, tailCountWord]) (by wram_words) ?_ ?_
          · exact ⟨input + 5, flowInput + 1, output + 5, rfl, tailAt, tailFlowAt, by omega,
              by simp only [List.length_cons] at flowBefore; omega,
              by omega, nWord, tailWords, tailFlowWords⟩
          · intro returned finalMemory finalPos post
            change returned = output + 5 + (outputWords reverse n items).length ∧
              ListAt finalMemory (output + 5) (outputWords reverse n items) ∧
              (∀ address, address < output + 5 ∨ output + 5 + (outputWords reverse n items).length ≤ address →
                finalMemory address = arcMemory address) at post
            obtain ⟨returned_eq, outputAt, frame⟩ := post
            have returnedWord : returned < 2 ^ w := by omega
            refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
            · change returned = output + (outputWords reverse n (item :: items)).length ∧
                ListAt finalMemory output (outputWords reverse n (item :: items)) ∧
                ∀ address, address < output ∨ output + (outputWords reverse n (item :: items)).length ≤ address →
                  finalMemory address = mem address
              refine ⟨by omega, ?_, ?_⟩
              · change ListAt finalMemory output
                  ((ExecutableActiveArc.activeArc reverse n item.1 item.2).words ++ outputWords reverse n items)
                rw [listAt_append]
                exact ⟨arcAt.of_agree_below le_rfl (fun address below => frame address (Or.inl below)), outputAt⟩
              · intro address outside
                exact (frame address (by omega)).trans (arcFrame address (by omega))
            · simp only [contract, ExecutableActiveArc.contract, List.length_cons,
                Expr.size_bin, Expr.size_reg, Expr.size_const, argsSize_cons, argsSize_nil]
              omega

end BuyAtBulkTight.Solver.ExecutableActiveArcArray

#print axioms BuyAtBulkTight.Solver.ExecutableActiveArcArray.meetsContract
