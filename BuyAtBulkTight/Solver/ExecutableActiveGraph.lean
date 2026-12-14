import BuyAtBulkTight.Solver.ExecutableActiveArcArray
import BuyAtBulkTight.Solver.ExecutableSourceArcs

set_option autoImplicit false

/-!
# Constructing the complete active recovery graph in memory

This fixed program reads the original five-word graph records and the
compact first-flow array. It writes the two headers, all active forward
arcs, all active reverse arcs and all source arcs, in exactly that order.
The output construction is linear in the stored vertex and arc counts.
-/

namespace BuyAtBulkTight.Solver.ExecutableActiveGraph

open WordRAM MinCostFlow.Scaling.Machine ExecutableGraphRecords
open ExecutableActiveArcArray

def inputWords (n : ℕ) (items : List (ArcRecord × ℕ)) : List ℕ :=
  n :: items.length :: ExecutableActiveArcArray.inputWords items

def outputWords (n : ℕ) (items : List (ArcRecord × ℕ)) : List ℕ :=
  (n + 1) :: (2 * items.length + n) ::
    (ExecutableActiveArcArray.outputWords false n items ++
      ExecutableActiveArcArray.outputWords true n items ++ ExecutableSourceArcs.outputWords n 0 n)

theorem inputWords_length (n : ℕ) (items : List (ArcRecord × ℕ)) :
    (inputWords n items).length = 2 + 5 * items.length := by
  simp only [inputWords, List.length_cons, ExecutableActiveArcArray.inputWords_length]
  omega

theorem outputWords_length (n : ℕ) (items : List (ArcRecord × ℕ)) :
    (outputWords n items).length = 2 + 10 * items.length + 5 * n := by
  simp only [outputWords, List.length_cons, List.length_append,
    ExecutableActiveArcArray.outputWords_length, ExecutableSourceArcs.outputWords_length]
  omega

/-- Arguments `[originalGraph, flowValues, output]`. -/
def body (forward reverse source : ℕ) : Stmt :=
  .assign 3 (.load (.reg 0)) ;;
  .assign 4 (.load (.bin .add (.reg 0) (.const 1))) ;;
  .store (.reg 2) (.bin .add (.reg 3) (.const 1)) ;;
  .store (.bin .add (.reg 2) (.const 1))
    (.bin .add (.bin .mul (.const 2) (.reg 4)) (.reg 3)) ;;
  .call 5 forward [.bin .add (.reg 0) (.const 2), .reg 1, .reg 4, .reg 3,
    .bin .add (.reg 2) (.const 2)] ;;
  .call 6 reverse [.bin .add (.reg 0) (.const 2), .reg 1, .reg 4, .reg 3, .reg 5] ;;
  .call 7 source [.reg 3, .const 0, .reg 3, .reg 6] ;;
  .ret (.reg 7)

def reverseBase (b : ℕ) : ℕ := b + 1 + (ExecutableActiveArcArray.module false (b + 1)).length

def sourceBase (b : ℕ) : ℕ := reverseBase b + (ExecutableActiveArcArray.module true (reverseBase b)).length

def module (b : ℕ) : List Stmt :=
  body (b + 1) (reverseBase b) (sourceBase b) ::
    (ExecutableActiveArcArray.module false (b + 1) ++
      (ExecutableActiveArcArray.module true (reverseBase b) ++ ExecutableSourceArcs.module (sourceBase b)))

def program : Program := ⟨module 0⟩

def contract (w n : ℕ) (items : List (ArcRecord × ℕ)) : Contract where
  pre args mem := ∃ graph flowInput output, args = [graph, flowInput, output] ∧
    ListAt mem graph (inputWords n items) ∧ ListAt mem flowInput (flowWords items) ∧
    graph + (inputWords n items).length ≤ output ∧ flowInput + items.length ≤ output ∧
    output + (outputWords n items).length < 2 ^ w ∧ n + 1 < 2 ^ w ∧
    (∀ value ∈ inputWords n items, value < 2 ^ w) ∧
    (∀ value ∈ flowWords items, value < 2 ^ w) ∧ 8 < 2 ^ w
  post args mem returned mem' :=
    returned = args.getD 2 0 + (outputWords n items).length ∧
    ListAt mem' (args.getD 2 0) (outputWords n items) ∧
    ∀ address, address < args.getD 2 0 ∨ args.getD 2 0 + (outputWords n items).length ≤ address →
      mem' address = mem address
  cost _ _ := 600 * items.length + 160 * n + 250

private theorem append_blocks {original before after : ℕ → ℕ} {output p q : ℕ}
    {previous block : List ℕ} (previousLength : previous.length = p) (blockLength : block.length = q)
    (previousAt : ListAt before output previous)
    (previousFrame : ∀ address, address < output ∨ output + p ≤ address → before address = original address)
    (blockAt : ListAt after (output + p) block)
    (blockFrame : ∀ address, address < output + p ∨ output + p + q ≤ address → after address = before address) :
    ListAt after output (previous ++ block) ∧
      ∀ address, address < output ∨ output + (p + q) ≤ address → after address = original address := by
  constructor
  · rw [listAt_append, previousLength]
    exact ⟨previousAt.of_agree_below (by rw [previousLength])
      (fun address below => blockFrame address (Or.inl below)), blockAt⟩
  · intro address outside
    exact (blockFrame address (by omega)).trans (previousFrame address (by omega))

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module b)) (n : ℕ) (items : List (ArcRecord × ℕ)) :
    MeetsContract w host b (contract w n items) := by
  have forwardInstalled := hasAt_append_left (hasAt_tail installed)
  have restInstalled := hasAt_append_right (hasAt_tail installed)
  have reverseInstalled := hasAt_append_left restInstalled
  have sourceInstalled := hasAt_append_right restInstalled
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨graph, flowInput, output, rfl, graphAt, flowAt, before, flowBefore,
    space, nWord, fieldsWord, flowsWord, smallWords⟩ := pre
  have forwardCall := ExecutableActiveArcArray.meetsContract (w := w) (by omega) false forwardInstalled n items
  have reverseCall := ExecutableActiveArcArray.meetsContract (w := w) (by omega) true reverseInstalled n items
  have sourceCall := ExecutableSourceArcs.meetsContract (w := w) sourceInstalled n 0 n
  let m := items.length
  have inputLength := inputWords_length n items
  have outputLength := outputWords_length n items
  have forwardLength : (ExecutableActiveArcArray.outputWords false n items).length = 5 * m :=
    ExecutableActiveArcArray.outputWords_length _ _ _
  have reverseLength : (ExecutableActiveArcArray.outputWords true n items).length = 5 * m :=
    ExecutableActiveArcArray.outputWords_length _ _ _
  have sourceLength : (ExecutableSourceArcs.outputWords n 0 n).length = 5 * n :=
    ExecutableSourceArcs.outputWords_length _ _ _
  change (inputWords n items).length = 2 + 5 * m at inputLength
  change (outputWords n items).length = 2 + 10 * m + 5 * n at outputLength
  change flowInput + m ≤ output at flowBefore
  have graphWord : graph < 2 ^ w := words graph (by simp)
  have flowInputWord : flowInput < 2 ^ w := words flowInput (by simp)
  have outputWord : output < 2 ^ w := words output (by simp)
  have vertexWord : n < 2 ^ w := by omega
  have arcWord : m < 2 ^ w := by omega
  have graphHeadWord : graph + 1 < 2 ^ w := by omega
  have graphRecordsWord : graph + 2 < 2 ^ w := by omega
  have outputHeadWord : output + 1 < 2 ^ w := by omega
  have outputRecordsWord : output + 2 < 2 ^ w := by omega
  have doubledWord : 2 * m < 2 ^ w := by omega
  have auxiliaryCountWord : 2 * m + n < 2 ^ w := by omega
  have forwardEndWord : output + 2 + 5 * m < 2 ^ w := by omega
  have reverseEndWord : output + 2 + 10 * m < 2 ^ w := by omega
  have arcWords : ∀ value ∈ ExecutableActiveArcArray.inputWords items, value < 2 ^ w := by
    intro value member
    exact fieldsWord value (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
  obtain ⟨verticesAt, rest⟩ := listAt_cons.mp graphAt
  obtain ⟨arcsAt, recordsAt⟩ := listAt_cons.mp rest
  change mem (graph + 1) = m at arcsAt
  have recordsAt' : ListAt mem (graph + 2) (ExecutableActiveArcArray.inputWords items) := by
    simpa only [Nat.add_assoc] using recordsAt
  apply runs_start_le
  unfold body
  refine runs_seq_assign_le (v := n) (by eval_expr) ?_
  refine runs_seq_assign_le (v := m) (by eval_expr) ?_
  refine runs_seq_store_le (x := output) (v := n + 1) (by eval_expr) (by eval_expr) ?_
  refine runs_seq_store_le (x := output + 1) (v := 2 * m + n) (by eval_expr) (by eval_expr) ?_
  let headerMemory := Function.update (Function.update mem output (n + 1)) (output + 1) (2 * m + n)
  have headerAt : ListAt headerMemory output [n + 1, 2 * m + n] := by
    rw [listAt_cons, listAt_cons]
    refine ⟨?_, ?_, listAt_nil _ _⟩
    · dsimp only [headerMemory]
      rw [Function.update_of_ne (by omega), Function.update_self]
    · dsimp only [headerMemory]
      rw [Function.update_self]
  have headerFrame : ∀ address, address < output ∨ output + 2 ≤ address → headerMemory address = mem address := by
    intro address outside
    dsimp only [headerMemory]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have recordsAfterHeader : ListAt headerMemory (graph + 2) (ExecutableActiveArcArray.inputWords items) :=
    recordsAt'.of_agree_below
      (by rw [ExecutableActiveArcArray.inputWords_length]; change graph + 2 + 5 * m ≤ output; omega)
      (fun address below => headerFrame address (Or.inl below))
  have flowsAfterHeader : ListAt headerMemory flowInput (flowWords items) :=
    flowAt.of_agree_below (by rw [flowWords_length]; exact flowBefore)
      (fun address below => headerFrame address (Or.inl below))
  refine runs_seq_call_le forwardCall (vs := [graph + 2, flowInput, m, n, output + 2])
    (by eval_expr) (by wram_words) ?_ ?_
  · refine ⟨graph + 2, flowInput, output + 2, rfl, recordsAfterHeader, flowsAfterHeader,
      ?_, by omega, ?_, nWord, arcWords, flowsWord⟩
    · rw [ExecutableActiveArcArray.inputWords_length]
      change graph + 2 + 5 * m ≤ output + 2
      omega
    · rw [forwardLength]
      exact forwardEndWord
  · intro forwardEnd forwardMemory forwardPos forwardPost
    change forwardEnd = output + 2 + (ExecutableActiveArcArray.outputWords false n items).length ∧
      ListAt forwardMemory (output + 2) (ExecutableActiveArcArray.outputWords false n items) ∧
      (∀ address, address < output + 2 ∨ output + 2 + (ExecutableActiveArcArray.outputWords false n items).length ≤ address →
        forwardMemory address = headerMemory address) at forwardPost
    rw [forwardLength] at forwardPost
    obtain ⟨forwardEnd_eq, forwardAt, forwardFrame⟩ := forwardPost
    subst forwardEnd
    have joinedForward := append_blocks (p := 2) (q := 5 * m) rfl forwardLength headerAt headerFrame forwardAt forwardFrame
    have recordsAfterForward := recordsAfterHeader.of_agree_below
      (show graph + 2 + (ExecutableActiveArcArray.inputWords items).length ≤ output + 2 from by
        rw [ExecutableActiveArcArray.inputWords_length]; change graph + 2 + 5 * m ≤ output + 2; omega)
      (fun address below => forwardFrame address (Or.inl below))
    have flowsAfterForward := flowsAfterHeader.of_agree_below
      (show flowInput + (flowWords items).length ≤ output + 2 from by rw [flowWords_length]; change flowInput + m ≤ output + 2; omega)
      (fun address below => forwardFrame address (Or.inl below))
    refine runs_seq_call_le reverseCall (vs := [graph + 2, flowInput, m, n, output + 2 + 5 * m])
      (by eval_expr) (by wram_words) ?_ ?_
    · refine ⟨graph + 2, flowInput, output + 2 + 5 * m, rfl, recordsAfterForward, flowsAfterForward,
        ?_, by omega, ?_, nWord, arcWords, flowsWord⟩
      · rw [ExecutableActiveArcArray.inputWords_length]
        change graph + 2 + 5 * m ≤ output + 2 + 5 * m
        omega
      · rw [reverseLength]
        omega
    · intro reverseEnd reverseMemory reversePos reversePost
      change reverseEnd = output + 2 + 5 * m + (ExecutableActiveArcArray.outputWords true n items).length ∧
        ListAt reverseMemory (output + 2 + 5 * m) (ExecutableActiveArcArray.outputWords true n items) ∧
        (∀ address, address < output + 2 + 5 * m ∨ output + 2 + 5 * m + (ExecutableActiveArcArray.outputWords true n items).length ≤ address →
          reverseMemory address = forwardMemory address) at reversePost
      rw [reverseLength] at reversePost
      obtain ⟨reverseEnd_eq, reverseAt, reverseFrame⟩ := reversePost
      have reverseEnd_eq' : reverseEnd = output + 2 + 10 * m := by omega
      clear reverseEnd_eq
      subst reverseEnd
      have joinedReverse := append_blocks (p := 2 + 5 * m) (q := 5 * m)
        (by simp only [List.length_append, List.length_cons, List.length_nil, forwardLength])
        reverseLength joinedForward.1 joinedForward.2
        (by simpa only [Nat.add_assoc] using reverseAt)
        (by simpa only [Nat.add_assoc] using reverseFrame)
      refine runs_seq_call_le sourceCall (vs := [n, 0, n, output + 2 + 10 * m])
        (by eval_expr) (by wram_words) ⟨output + 2 + 10 * m, rfl, by omega, nWord, by rw [sourceLength]; omega⟩ ?_
      intro returned finalMemory finalPos sourcePost
      change returned = output + 2 + 10 * m + (ExecutableSourceArcs.outputWords n 0 n).length ∧
        ListAt finalMemory (output + 2 + 10 * m) (ExecutableSourceArcs.outputWords n 0 n) ∧
        (∀ address, address < output + 2 + 10 * m ∨ output + 2 + 10 * m + (ExecutableSourceArcs.outputWords n 0 n).length ≤ address →
          finalMemory address = reverseMemory address) at sourcePost
      rw [sourceLength] at sourcePost
      obtain ⟨returned_eq, sourceAt, sourceFrame⟩ := sourcePost
      have joined := append_blocks (p := 2 + 10 * m) (q := 5 * n)
        (by simp only [List.length_append, List.length_cons, List.length_nil, forwardLength, reverseLength]; omega)
        sourceLength joinedReverse.1
        (by intro address outside; exact joinedReverse.2 address (by omega))
        (by simpa only [Nat.add_assoc] using sourceAt)
        (by simpa only [Nat.add_assoc] using sourceFrame)
      have returnedWord : returned < 2 ^ w := by omega
      refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
      · change returned = output + (outputWords n items).length ∧ ListAt finalMemory output (outputWords n items) ∧
          ∀ address, address < output ∨ output + (outputWords n items).length ≤ address → finalMemory address = mem address
        refine ⟨by omega, ?_, ?_⟩
        · simpa only [outputWords, List.append_assoc, List.cons_append, List.nil_append, m] using joined.1
        · intro address outside
          exact joined.2 address (by omega)
      · simp only [contract, ExecutableActiveArcArray.contract, ExecutableSourceArcs.contract,
          Expr.size_reg, Expr.size_bin, Expr.size_load, Expr.size_const, argsSize_cons, argsSize_nil]
        omega

theorem program_meetsContract (w n : ℕ) (items : List (ArcRecord × ℕ)) :
    MeetsContract w program 0 (contract w n items) := meetsContract (hasAt_self (module 0)) n items

end BuyAtBulkTight.Solver.ExecutableActiveGraph

#print axioms BuyAtBulkTight.Solver.ExecutableActiveGraph.meetsContract
