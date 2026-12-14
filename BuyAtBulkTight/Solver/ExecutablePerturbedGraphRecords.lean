import BuyAtBulkTight.Solver.ExecutablePerturbedEdgeRecords
import BuyAtBulkTight.Solver.ExecutableGraphRecords

set_option autoImplicit false

/-!
# A linear scan constructs every perturbed arc field

The multiplier is an input word. Each original arc is read once and its
five canonical fields are written with the computed cost `K*c+1`. The
order and all endpoint/capacity data are preserved. The cost is linear in
the number of original arc records.
-/

namespace BuyAtBulkTight.Solver.ExecutablePerturbedGraphRecords

open WordRAM MinCostFlow.Scaling.Machine ExecutableInputLayout ExecutableGraphRecords

def perturbedArc (K : ℕ) (arc : ArcRecord) : ArcRecord :=
  { arc with cost := ExecutablePerturbedEdgeRecords.perturbedCost K arc.cost }

def outputWords (K : ℕ) (arcs : List ArcRecord) : List ℕ :=
  ExecutableGraphRecords.outputWords (arcs.map (perturbedArc K))

theorem outputWords_length (K : ℕ) (arcs : List ArcRecord) :
    (outputWords K arcs).length = 15 * arcs.length := by
  simp only [outputWords, ExecutableGraphRecords.outputWords_length, List.length_map]

theorem outputWords_cons (K : ℕ) (arc : ArcRecord) (arcs : List ArcRecord) :
    outputWords K (arc :: arcs) = records (perturbedArc K arc).fields ++ outputWords K arcs := by
  simp only [outputWords, List.map_cons, ExecutableGraphRecords.outputWords_cons]

/-- Arguments `[originalArcs, arcCount, multiplier, output]`. -/
def body (self edgeCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 1) (.const 0)) (.ret (.reg 3))
    (.call 4 edgeCall [.reg 0, .reg 3, .reg 2] ;;
     .call 5 self [.bin .add (.reg 0) (.const 5), .bin .sub (.reg 1) (.const 1), .reg 2, .reg 4] ;;
     .ret (.reg 5))

def module (b : ℕ) : List Stmt := body b (b + 1) :: ExecutablePerturbedEdgeRecords.module (b + 1)

def contract (w K : ℕ) (arcs : List ArcRecord) : Contract where
  pre args mem := ∃ input output, args = [input, arcs.length, K, output] ∧
    ListAt mem input (inputWords arcs) ∧ input + (inputWords arcs).length ≤ output ∧
    output + (outputWords K arcs).length < 2 ^ w ∧
    (∀ value ∈ inputWords arcs, value < 2 ^ w) ∧
    (∀ arc ∈ arcs, 0 ≤ arc.cost) ∧ (∀ arc ∈ arcs, K * arc.cost.natAbs + 1 < 2 ^ w)
  post args mem returned mem' := returned = args.getD 3 0 + (outputWords K arcs).length ∧
    ListAt mem' (args.getD 3 0) (outputWords K arcs) ∧
    ∀ address, address < args.getD 3 0 ∨ args.getD 3 0 + (outputWords K arcs).length ≤ address →
      mem' address = mem address
  cost _ _ := 550 * arcs.length + 10

theorem meetsContract {w b : ℕ} {host : Program}
    (smallWords : 5 < 2 ^ w) (installed : host.HasAt b (module b)) (K : ℕ) (arcs : List ArcRecord) :
    MeetsContract w host b (contract w K arcs) := by
  induction arcs with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, output, rfl, _, _, _, _, _, _⟩ := pre
      have outputWord : output < 2 ^ w := words output (by simp)
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_ret_le (v := output) (by eval_expr) ?_ ?_
        · exact ⟨rfl, listAt_nil _ _, fun _ _ => rfl⟩
        · simp [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp at hcond
  | cons arc arcs induction =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, output, rfl, inputAt, before, space, fieldsWord, nonnegative, perturbedWords⟩ := pre
      have inputWord : input < 2 ^ w := words input (by simp)
      have outputWord : output < 2 ^ w := words output (by simp)
      have KWord : K < 2 ^ w := words K (by simp)
      have countWord : arcs.length + 1 < 2 ^ w := words _ (by simp)
      have tailCountWord : arcs.length < 2 ^ w := by omega
      have inputLength : (inputWords (arc :: arcs)).length = 5 + (inputWords arcs).length := by
        simp only [inputWords, List.flatMap_cons, List.length_append]
        rfl
      have outputLength : (outputWords K (arc :: arcs)).length = 15 + (outputWords K arcs).length := by
        rw [outputWords_cons, List.length_append, arc_output_length]
      have nextInputWord : input + 5 < 2 ^ w := by omega
      have nextOutputWord : output + 15 < 2 ^ w := by omega
      have parts : ListAt mem input arc.words ∧
          ListAt mem (input + 5) (inputWords arcs) := listAt_append.mp inputAt
      have arcWords : ∀ value ∈ arc.words, value < 2 ^ w := by
        intro value member
        exact fieldsWord value (List.mem_append_left _ member)
      have tailWords : ∀ value ∈ inputWords arcs, value < 2 ^ w := by
        intro value member
        exact fieldsWord value (List.mem_append_right _ member)
      have headNonnegative := nonnegative arc List.mem_cons_self
      have tailNonnegative : ∀ arc ∈ arcs, 0 ≤ arc.cost :=
        fun a member => nonnegative a (List.mem_cons_of_mem _ member)
      have headPerturbed := perturbedWords arc List.mem_cons_self
      have tailPerturbed : ∀ arc ∈ arcs, K * arc.cost.natAbs + 1 < 2 ^ w :=
        fun a member => perturbedWords a (List.mem_cons_of_mem _ member)
      have edgeCall := ExecutablePerturbedEdgeRecords.meetsContract (w := w) (hasAt_tail installed)
        arc.tail arc.head arc.capacity K arc.cost headNonnegative
      apply runs_start_le
      unfold body
      wram_step
      · simp at hcond
      · refine runs_seq_call_le edgeCall (vs := [input, output, K]) (by eval_expr) (by wram_words)
          ⟨input, output, rfl, parts.1, by omega, nextOutputWord, arcWords, headPerturbed⟩ ?_
        intro nextOutput arcMemory arcPos arcPost
        change nextOutput = output + 15 ∧ ListAt arcMemory output (records (perturbedArc K arc).fields) ∧
          (∀ address, address < output ∨ output + 15 ≤ address → arcMemory address = mem address) at arcPost
        obtain ⟨nextOutput_eq, arcAt, arcFrame⟩ := arcPost
        subst nextOutput
        have tailAt : ListAt arcMemory (input + 5) (inputWords arcs) :=
          parts.2.of_agree_below (by omega) (fun address below => arcFrame address (Or.inl below))
        refine runs_seq_call_le induction (vs := [input + 5, arcs.length, K, output + 15])
          (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState,
            show 1 < 2 ^ w by omega, tailCountWord]) (by wram_words)
          ⟨input + 5, output + 15, rfl, tailAt, by omega, by omega, tailWords, tailNonnegative, tailPerturbed⟩ ?_
        intro returned finalMemory finalPos post
        change returned = output + 15 + (outputWords K arcs).length ∧
          ListAt finalMemory (output + 15) (outputWords K arcs) ∧
          (∀ address, address < output + 15 ∨ output + 15 + (outputWords K arcs).length ≤ address →
            finalMemory address = arcMemory address) at post
        obtain ⟨returned_eq, outputAt, frame⟩ := post
        have returnedWord : returned < 2 ^ w := by omega
        refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
        · change returned = output + (outputWords K (arc :: arcs)).length ∧
            ListAt finalMemory output (outputWords K (arc :: arcs)) ∧
            ∀ address, address < output ∨ output + (outputWords K (arc :: arcs)).length ≤ address →
              finalMemory address = mem address
          refine ⟨by omega, ?_, ?_⟩
          · rw [outputWords_cons, listAt_append]
            exact ⟨arcAt.of_agree_below (by rw [arc_output_length])
              (fun address below => frame address (Or.inl below)), by simpa only [arc_output_length] using outputAt⟩
          · intro address outside
            exact (frame address (by omega)).trans (arcFrame address (by omega))
        · simp only [contract, ExecutablePerturbedEdgeRecords.contract, List.length_cons,
            Expr.size_bin, Expr.size_reg, Expr.size_const, argsSize_cons, argsSize_nil]
          omega

end BuyAtBulkTight.Solver.ExecutablePerturbedGraphRecords

#print axioms BuyAtBulkTight.Solver.ExecutablePerturbedGraphRecords.meetsContract
