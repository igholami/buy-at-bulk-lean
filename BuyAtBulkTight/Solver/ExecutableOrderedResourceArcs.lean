import BuyAtBulkTight.Solver.ExecutableArcStore
import BuyAtBulkTight.Solver.ExecutableGraphRecords

set_option autoImplicit false

/-!
# The explicitly ordered resource-arc producer

A retained vertex occupies three input cells: opening units, buying cost,
and rental cost. Original vertex `v` has split vertices `2*v` and `2*v+1`.
This loop writes its two resource arcs in that order, using the loaded
opening/rental values and the computed `2*M` capacity and rental-plus-buying
cost. No finite-type equivalence is executed by this producer.
-/

namespace BuyAtBulkTight.Solver.ExecutableOrderedResourceArcs

open WordRAM MinCostFlow.Scaling.Machine ExecutableGraphRecords

structure VertexRecord where
  opening : ℕ
  buying : ℕ
  rental : ℕ

def VertexRecord.words (vertex : VertexRecord) : List ℕ :=
  [vertex.opening, vertex.buying, vertex.rental]

def inputWords (vertices : List VertexRecord) : List ℕ := vertices.flatMap VertexRecord.words

def firstArc (_M index : ℕ) (vertex : VertexRecord) : ArcRecord :=
  ⟨2 * index, 2 * index + 1, vertex.opening, vertex.rental⟩

def secondArc (M index : ℕ) (vertex : VertexRecord) : ArcRecord :=
  ⟨2 * index, 2 * index + 1, 2 * M, (vertex.rental + vertex.buying : ℕ)⟩

def resourceArcs (M start : ℕ) : List VertexRecord → List ArcRecord
  | [] => []
  | vertex :: vertices => firstArc M start vertex :: secondArc M start vertex ::
      resourceArcs M (start + 1) vertices

def outputWords (M start : ℕ) (vertices : List VertexRecord) : List ℕ :=
  ExecutableGraphRecords.inputWords (resourceArcs M start vertices)

theorem firstArc_words (M index : ℕ) (vertex : VertexRecord) :
    (firstArc M index vertex).words =
      [2 * index, 2 * index + 1, vertex.opening, 0, vertex.rental] := by
  have nonnegative : ¬ (vertex.rental : ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg _)
  simp only [firstArc, ArcRecord.words, ExecutableEdgeRecords.edgeWords,
    nonnegative, ↓reduceIte, Int.natAbs_natCast]

theorem secondArc_words (M index : ℕ) (vertex : VertexRecord) :
    (secondArc M index vertex).words =
      [2 * index, 2 * index + 1, 2 * M, 0, vertex.rental + vertex.buying] := by
  have nonnegative : ¬ ((vertex.rental + vertex.buying : ℕ) : ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg _)
  simp only [secondArc, ArcRecord.words, ExecutableEdgeRecords.edgeWords,
    nonnegative, ↓reduceIte, Int.natAbs_natCast]

theorem inputWords_length (vertices : List VertexRecord) : (inputWords vertices).length = 3 * vertices.length := by
  induction vertices with
  | nil => rfl
  | cons vertex vertices induction =>
      simp only [inputWords, List.flatMap_cons, List.length_append, VertexRecord.words,
        List.length_cons, List.length_nil] at *
      omega

theorem resourceArcs_length (M start : ℕ) (vertices : List VertexRecord) :
    (resourceArcs M start vertices).length = 2 * vertices.length := by
  induction vertices generalizing start with
  | nil => rfl
  | cons vertex vertices induction =>
      simp only [resourceArcs, List.length_cons, induction]
      omega

theorem outputWords_cons (M start : ℕ) (vertex : VertexRecord) (vertices : List VertexRecord) :
    outputWords M start (vertex :: vertices) =
      [2 * start, 2 * start + 1, vertex.opening, 0, vertex.rental] ++
      [2 * start, 2 * start + 1, 2 * M, 0, vertex.rental + vertex.buying] ++
      outputWords M (start + 1) vertices := by
  simp only [outputWords, resourceArcs, ExecutableGraphRecords.inputWords, List.flatMap_cons,
    firstArc_words, secondArc_words, List.append_assoc]

theorem outputWords_length (M start : ℕ) (vertices : List VertexRecord) :
    (outputWords M start vertices).length = 10 * vertices.length := by
  rw [outputWords, ExecutableGraphRecords.inputWords_length, resourceArcs_length]
  omega

/-- Arguments `[coefficientRecords, firstVertex, count, M, output]`. -/
def body (self arcCall : ℕ) : Stmt :=
  .cond (.bin .eq (.reg 2) (.const 0)) (.ret (.reg 4))
    (.assign 5 (.load (.reg 0)) ;;
     .assign 6 (.load (.bin .add (.reg 0) (.const 1))) ;;
     .assign 7 (.load (.bin .add (.reg 0) (.const 2))) ;;
     .assign 8 (.bin .mul (.const 2) (.reg 1)) ;;
     .assign 9 (.bin .add (.reg 8) (.const 1)) ;;
     .call 10 arcCall [.reg 8, .reg 9, .reg 5, .const 0, .reg 7, .reg 4] ;;
     .call 11 arcCall [.reg 8, .reg 9, .bin .mul (.const 2) (.reg 3), .const 0,
       .bin .add (.reg 7) (.reg 6), .reg 10] ;;
     .call 12 self [.bin .add (.reg 0) (.const 3), .bin .add (.reg 1) (.const 1),
       .bin .sub (.reg 2) (.const 1), .reg 3, .reg 11] ;;
     .ret (.reg 12))

def module (b : ℕ) : List Stmt := body b (b + 1) :: ExecutableArcStore.module

def contract (w M start : ℕ) (vertices : List VertexRecord) : Contract where
  pre args mem := ∃ input output, args = [input, start, vertices.length, M, output] ∧
    ListAt mem input (inputWords vertices) ∧ input + (inputWords vertices).length ≤ output ∧
    output + 10 * vertices.length < 2 ^ w ∧ 2 * (start + vertices.length) < 2 ^ w ∧
    2 * M < 2 ^ w ∧ (∀ value ∈ inputWords vertices, value < 2 ^ w) ∧
    ∀ vertex ∈ vertices, vertex.rental + vertex.buying < 2 ^ w
  post args mem returned mem' := returned = args.getD 4 0 + 10 * vertices.length ∧
    ListAt mem' (args.getD 4 0) (outputWords M start vertices) ∧
    ∀ address, address < args.getD 4 0 ∨ args.getD 4 0 + 10 * vertices.length ≤ address →
      mem' address = mem address
  cost _ _ := 350 * vertices.length + 20

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module b)) (M start : ℕ) (positive : 0 < M) (vertices : List VertexRecord) :
    MeetsContract w host b (contract w M start vertices) := by
  induction vertices generalizing start with
  | nil =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, output, rfl, _, _, _, _, capacityWord, _, _⟩ := pre
      have outputWord : output < 2 ^ w := words output (by simp)
      have oneWord : 1 < 2 ^ w := by omega
      apply runs_start_le
      unfold body
      wram_step
      · refine runs_ret_le (v := output) (by eval_expr) ?_ ?_
        · exact ⟨rfl, listAt_nil _ _, fun _ _ => rfl⟩
        · simp [contract, Expr.size_bin, Expr.size_reg, Expr.size_const]
      · simp at hcond
  | cons vertex vertices induction =>
      apply meetsContract_of_runs installed.head
      intro args mem pos coins words pre
      obtain ⟨input, output, rfl, inputAt, before, space, indicesWord, capacityWord, fieldsWord, totalsWord⟩ := pre
      have inputWord : input < 2 ^ w := words input (by simp)
      have outputWord : output < 2 ^ w := words output (by simp)
      have MWord : M < 2 ^ w := words M (by simp)
      have startWord : start < 2 ^ w := words start (by simp)
      have countWord : vertices.length + 1 < 2 ^ w := words _ (by simp)
      have tailCountWord : vertices.length < 2 ^ w := by omega
      have oneWord : 1 < 2 ^ w := by omega
      have twoWord : 2 < 2 ^ w := by omega
      have threeWord : 3 < 2 ^ w := by simp only [List.length_cons] at space; omega
      have tailLength := inputWords_length vertices
      have wholeLength := inputWords_length (vertex :: vertices)
      have input1Word : input + 1 < 2 ^ w := by simp only [List.length_cons] at wholeLength; omega
      have input2Word : input + 2 < 2 ^ w := by simp only [List.length_cons] at wholeLength; omega
      have nextInputWord : input + 3 < 2 ^ w := by simp only [List.length_cons] at wholeLength; omega
      have inVertexWord : 2 * start < 2 ^ w := by simp only [List.length_cons] at indicesWord; omega
      have outVertexWord : 2 * start + 1 < 2 ^ w := by simp only [List.length_cons] at indicesWord; omega
      have nextVertexWord : start + 1 < 2 ^ w := by omega
      have parts : ListAt mem input vertex.words ∧ ListAt mem (input + 3) (inputWords vertices) := listAt_append.mp inputAt
      have openingWord : vertex.opening < 2 ^ w := fieldsWord _ (by simp [inputWords, VertexRecord.words])
      have buyingWord : vertex.buying < 2 ^ w := fieldsWord _ (by simp [inputWords, VertexRecord.words])
      have rentalWord : vertex.rental < 2 ^ w := fieldsWord _ (by simp [inputWords, VertexRecord.words])
      have totalWord : vertex.rental + vertex.buying < 2 ^ w := totalsWord _ List.mem_cons_self
      have tailWords : ∀ value ∈ inputWords vertices, value < 2 ^ w :=
        fun value member => fieldsWord value (List.mem_append_right _ member)
      have tailTotals : ∀ vertex ∈ vertices, vertex.rental + vertex.buying < 2 ^ w :=
        fun v member => totalsWord v (List.mem_cons_of_mem _ member)
      obtain ⟨openingAt, rest⟩ := listAt_cons.mp parts.1
      obtain ⟨buyingAt, rest⟩ := listAt_cons.mp rest
      obtain ⟨rentalAt, _⟩ := listAt_cons.mp rest
      have rentalAt' : mem (input + 2) = vertex.rental := by simpa only [Nat.add_assoc] using rentalAt
      have firstCall := ExecutableArcStore.meetsContract (w := w) (hasAt_tail installed)
        (2 * start) (2 * start + 1) vertex.opening 0 vertex.rental
      have secondCall := ExecutableArcStore.meetsContract (w := w) (hasAt_tail installed)
        (2 * start) (2 * start + 1) (2 * M) 0 (vertex.rental + vertex.buying)
      have firstEndWord : output + 5 < 2 ^ w := by simp only [List.length_cons] at space; omega
      have secondEndWord : output + 10 < 2 ^ w := by simp only [List.length_cons] at space; omega
      apply runs_start_le
      unfold body
      wram_step
      · simp at hcond
      · refine runs_seq_assign_le (v := vertex.opening) (by eval_expr) ?_
        refine runs_seq_assign_le (v := vertex.buying) (by eval_expr) ?_
        refine runs_seq_assign_le (v := vertex.rental) (by eval_expr) ?_
        refine runs_seq_assign_le (v := 2 * start) (by eval_expr) ?_
        refine runs_seq_assign_le (v := 2 * start + 1) (by eval_expr) ?_
        refine runs_seq_call_le firstCall
          (vs := [2 * start, 2 * start + 1, vertex.opening, 0, vertex.rental, output])
          (by eval_expr) (by wram_words) ⟨output, rfl, firstEndWord⟩ ?_
        intro firstEnd firstMemory firstPos firstPost
        change firstEnd = output + 5 ∧
          ListAt firstMemory output [2 * start, 2 * start + 1, vertex.opening, 0, vertex.rental] ∧
          (∀ address, address < output ∨ output + 5 ≤ address → firstMemory address = mem address) at firstPost
        obtain ⟨firstEnd_eq, firstAt, firstFrame⟩ := firstPost
        subst firstEnd
        refine runs_seq_call_le secondCall
          (vs := [2 * start, 2 * start + 1, 2 * M, 0, vertex.rental + vertex.buying, output + 5])
          (by eval_expr) (by wram_words) ⟨output + 5, rfl, by omega⟩ ?_
        intro secondEnd secondMemory secondPos secondPost
        change secondEnd = output + 5 + 5 ∧
          ListAt secondMemory (output + 5) [2 * start, 2 * start + 1, 2 * M, 0, vertex.rental + vertex.buying] ∧
          (∀ address, address < output + 5 ∨ output + 5 + 5 ≤ address → secondMemory address = firstMemory address) at secondPost
        obtain ⟨secondEnd_eq, secondAt, secondFrame⟩ := secondPost
        have secondEnd_eq' : secondEnd = output + 10 := by omega
        clear secondEnd_eq
        subst secondEnd
        have pairFrame : ∀ address, address < output ∨ output + 10 ≤ address → secondMemory address = mem address := by
          intro address outside
          exact (secondFrame address (by omega)).trans (firstFrame address (by omega))
        have pairAt : ListAt secondMemory output
            ([2 * start, 2 * start + 1, vertex.opening, 0, vertex.rental] ++
             [2 * start, 2 * start + 1, 2 * M, 0, vertex.rental + vertex.buying]) := by
          rw [listAt_append]
          exact ⟨firstAt.of_agree_below le_rfl (fun address below => secondFrame address (Or.inl below)), secondAt⟩
        have tailAt := parts.2.of_agree_below (h₀ := output)
          (by simp only [List.length_cons] at wholeLength; omega)
          (fun address below => pairFrame address (Or.inl below))
        refine runs_seq_call_le (induction (start + 1))
          (vs := [input + 3, start + 1, vertices.length, M, output + 10])
          (by eval_expr <;> simp [Expr.eval, BinOp.eval, startState, oneWord, tailCountWord])
          (by wram_words)
          ⟨input + 3, output + 10, rfl, tailAt, by simp only [List.length_cons] at wholeLength; omega,
            by simp only [List.length_cons] at space; omega,
            by simp only [List.length_cons] at indicesWord; omega, capacityWord, tailWords, tailTotals⟩ ?_
        intro returned finalMemory finalPos post
        change returned = output + 10 + 10 * vertices.length ∧
          ListAt finalMemory (output + 10) (outputWords M (start + 1) vertices) ∧
          (∀ address, address < output + 10 ∨ output + 10 + 10 * vertices.length ≤ address →
            finalMemory address = secondMemory address) at post
        obtain ⟨returned_eq, outputAt, frame⟩ := post
        have returnedWord : returned < 2 ^ w := by simp only [List.length_cons] at space; omega
        refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
        · refine ⟨by change returned = output + 10 * (vertex :: vertices).length; simp only [List.length_cons]; omega, ?_, ?_⟩
          · change ListAt finalMemory output (outputWords M start (vertex :: vertices))
            rw [outputWords_cons]
            change ListAt finalMemory output
              (([2 * start, 2 * start + 1, vertex.opening, 0, vertex.rental] ++
                [2 * start, 2 * start + 1, 2 * M, 0, vertex.rental + vertex.buying]) ++
                outputWords M (start + 1) vertices)
            rw [listAt_append]
            exact ⟨pairAt.of_agree_below le_rfl (fun address below => frame address (Or.inl below)), outputAt⟩
          · intro address outside
            change address < output ∨ output + 10 * (vertex :: vertices).length ≤ address at outside
            simp only [List.length_cons] at outside
            exact (frame address (by omega)).trans (pairFrame address (by omega))
        · simp only [contract, ExecutableArcStore.contract, List.length_cons, Expr.size_bin,
            Expr.size_reg, Expr.size_const, Expr.size_load, argsSize_cons, argsSize_nil]
          omega

end BuyAtBulkTight.Solver.ExecutableOrderedResourceArcs

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedResourceArcs.meetsContract
