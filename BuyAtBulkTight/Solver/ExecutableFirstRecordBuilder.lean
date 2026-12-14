import BuyAtBulkTight.Solver.ExecutablePerturbedGraphRecords
import BuyAtBulkTight.Solver.ExecutableSTDemandRecords

set_option autoImplicit false

/-!
# The complete first-call record array from original graph records

The program reads the vertex and arc counts, computes `U*m+1`, constructs
the perturbed arc fields, and writes the source/sink demand block. Its
input is the retained original graph, together with the source, sink,
demand and capacity-bound words. Every record write is counted.
-/

namespace BuyAtBulkTight.Solver.ExecutableFirstRecordBuilder

open WordRAM MinCostFlow.Scaling.Machine ExecutableInputLayout ExecutableGraphRecords

def multiplier (U : ℕ) (arcs : List ArcRecord) : ℕ := U * arcs.length + 1

def inputWords (n : ℕ) (arcs : List ArcRecord) : List ℕ :=
  n :: arcs.length :: ExecutableGraphRecords.inputWords arcs

def recordWords (n source target M U : ℕ) (arcs : List ArcRecord) : List ℕ :=
  [0, 0, n] ++ [0, 0, arcs.length] ++
    ExecutablePerturbedGraphRecords.outputWords (multiplier U arcs) arcs ++
    ExecutableSTDemandRecords.outputWords source target M 0 n

theorem inputWords_length (n : ℕ) (arcs : List ArcRecord) :
    (inputWords n arcs).length = 2 + 5 * arcs.length := by
  simp only [inputWords, List.length_cons, ExecutableGraphRecords.inputWords_length]
  omega

theorem recordWords_length (n source target M U : ℕ) (arcs : List ArcRecord) :
    (recordWords n source target M U arcs).length = 6 + 15 * arcs.length + 3 * n := by
  simp only [recordWords, List.length_append, List.length_cons, List.length_nil,
    ExecutablePerturbedGraphRecords.outputWords_length, ExecutableSTDemandRecords.outputWords_length]

/-- Arguments `[originalGraph, source, target, M, U, output]`. -/
def body (recordCall arcsCall demandCall : ℕ) : Stmt :=
  .assign 6 (.load (.reg 0)) ;;
  .assign 7 (.load (.bin .add (.reg 0) (.const 1))) ;;
  .assign 8 (.bin .add (.bin .mul (.reg 4) (.reg 7)) (.const 1)) ;;
  .call 9 recordCall [.const 0, .const 0, .reg 6, .reg 5] ;;
  .call 10 recordCall [.const 0, .const 0, .reg 7, .reg 9] ;;
  .call 11 arcsCall [.bin .add (.reg 0) (.const 2), .reg 7, .reg 8, .reg 10] ;;
  .call 12 demandCall [.const 0, .reg 6, .reg 1, .reg 2, .reg 3, .reg 11] ;;
  .ret (.reg 12)

def demandBase (b : ℕ) : ℕ := b + 2 + (ExecutablePerturbedGraphRecords.module (b + 2)).length

def module (b : ℕ) : List Stmt :=
  body (b + 1) (b + 2) (demandBase b) ::
    (ExecutableRecordStore.module ++ (ExecutablePerturbedGraphRecords.module (b + 2) ++
      ExecutableSTDemandRecords.module (demandBase b)))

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

def contract (w n source target M U : ℕ) (arcs : List ArcRecord) : Contract where
  pre args mem := ∃ graph output, args = [graph, source, target, M, U, output] ∧
    ListAt mem graph (inputWords n arcs) ∧ graph + (inputWords n arcs).length ≤ output ∧
    output + (recordWords n source target M U arcs).length < 2 ^ w ∧
    (∀ value ∈ inputWords n arcs, value < 2 ^ w) ∧
    (∀ arc ∈ arcs, 0 ≤ arc.cost) ∧ multiplier U arcs < 2 ^ w ∧
    (∀ arc ∈ arcs, multiplier U arcs * arc.cost.natAbs + 1 < 2 ^ w)
  post args mem returned mem' :=
    returned = args.getD 5 0 + (recordWords n source target M U arcs).length ∧
    ListAt mem' (args.getD 5 0) (recordWords n source target M U arcs) ∧
    ∀ address, address < args.getD 5 0 ∨ args.getD 5 0 + (recordWords n source target M U arcs).length ≤ address →
      mem' address = mem address
  cost _ _ := 550 * arcs.length + 180 * n + 300

theorem meetsContract {w b : ℕ} {host : Program}
    (installed : host.HasAt b (module b)) (n source target M U : ℕ) (arcs : List ArcRecord)
    (positive : 0 < M) : MeetsContract w host b (contract w n source target M U arcs) := by
  have installedRest := hasAt_append_right (hasAt_tail installed)
  have recordInstalled : host.HasAt (b + 1) ExecutableRecordStore.module :=
    hasAt_append_left (hasAt_tail installed)
  have arcsInstalled : host.HasAt (b + 2) (ExecutablePerturbedGraphRecords.module (b + 2)) :=
    hasAt_append_left installedRest
  have demandsInstalled : host.HasAt (demandBase b) (ExecutableSTDemandRecords.module (demandBase b)) :=
    hasAt_append_right installedRest
  let K := multiplier U arcs
  let arcWords := ExecutablePerturbedGraphRecords.outputWords K arcs
  let demandWords := ExecutableSTDemandRecords.outputWords source target M 0 n
  have arcLength : arcWords.length = 15 * arcs.length :=
    ExecutablePerturbedGraphRecords.outputWords_length K arcs
  have demandLength : demandWords.length = 3 * n :=
    ExecutableSTDemandRecords.outputWords_length _ _ _ _ _
  have recordLength := recordWords_length n source target M U arcs
  apply meetsContract_of_runs installed.head
  intro args mem pos coins words pre
  obtain ⟨graph, output, rfl, graphAt, before, space, fieldsWord, nonnegative, KWord, perturbedWords⟩ := pre
  change K < 2 ^ w at KWord
  have graphWord : graph < 2 ^ w := words graph (by simp)
  have sourceWord : source < 2 ^ w := words source (by simp)
  have targetWord : target < 2 ^ w := words target (by simp)
  have MWord : M < 2 ^ w := words M (by simp)
  have UWord : U < 2 ^ w := words U (by simp)
  have outputWord : output < 2 ^ w := words output (by simp)
  have smallWords : 5 < 2 ^ w := by omega
  have zeroWord : 0 < 2 ^ w := by omega
  have oneWord : 1 < 2 ^ w := by omega
  have twoWord : 2 < 2 ^ w := by omega
  have nWord : n < 2 ^ w := fieldsWord n (by simp [inputWords])
  have mWord : arcs.length < 2 ^ w := fieldsWord arcs.length (by simp [inputWords])
  have productWord : U * arcs.length < 2 ^ w := by unfold K multiplier at KWord; omega
  have graphLength : (inputWords n arcs).length = 2 + (ExecutableGraphRecords.inputWords arcs).length := by
    simp only [inputWords, List.length_cons]
    omega
  have graphHeadWord : graph + 1 < 2 ^ w := by omega
  have graphArcsWord : graph + 2 < 2 ^ w := by omega
  obtain ⟨nAt, rest⟩ := listAt_cons.mp graphAt
  obtain ⟨mAt, arcInputAt⟩ := listAt_cons.mp rest
  have arcInputAt' : ListAt mem (graph + 2) (ExecutableGraphRecords.inputWords arcs) := by
    simpa only [Nat.add_assoc] using arcInputAt
  have arcInputWords : ∀ value ∈ ExecutableGraphRecords.inputWords arcs, value < 2 ^ w :=
    fun value member => fieldsWord value (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
  have arcsCall := ExecutablePerturbedGraphRecords.meetsContract smallWords arcsInstalled K arcs
  have demandsCall := ExecutableSTDemandRecords.meetsContract (w := w) demandsInstalled source target M 0 n positive
  have endHeader1 : output + 3 < 2 ^ w := by omega
  have endHeader2 : output + 6 < 2 ^ w := by omega
  have endArcs : output + 6 + 15 * arcs.length < 2 ^ w := by omega
  have endFinal : output + 6 + 15 * arcs.length + 3 * n < 2 ^ w := by omega
  apply runs_start_le
  unfold body
  refine runs_seq_assign_le (v := n) (by eval_expr) ?_
  refine runs_seq_assign_le (v := arcs.length) (by eval_expr) ?_
  refine runs_seq_assign_le (v := K) (by unfold K multiplier; eval_expr) ?_
  refine runs_seq_call_le (ExecutableRecordStore.meetsContract (w := w) recordInstalled 0 0 n)
    (vs := [0, 0, n, output]) (by eval_expr) (by wram_words) ⟨output, rfl, endHeader1⟩ ?_
  intro next firstMemory firstPos firstPost
  change next = output + 3 ∧ ListAt firstMemory output [0, 0, n] ∧
    (∀ address, address < output ∨ output + 3 ≤ address → firstMemory address = mem address) at firstPost
  obtain ⟨next_eq, firstAt, firstFrame⟩ := firstPost
  subst next
  refine runs_seq_call_le (ExecutableRecordStore.meetsContract (w := w) recordInstalled 0 0 arcs.length)
    (vs := [0, 0, arcs.length, output + 3]) (by eval_expr) (by wram_words)
    ⟨output + 3, rfl, by omega⟩ ?_
  intro next secondMemory secondPos secondPost
  change next = output + 3 + 3 ∧ ListAt secondMemory (output + 3) [0, 0, arcs.length] ∧
    (∀ address, address < output + 3 ∨ output + 3 + 3 ≤ address → secondMemory address = firstMemory address) at secondPost
  obtain ⟨next_eq, secondAt, secondFrame⟩ := secondPost
  have next_eq' : next = output + 6 := by omega
  clear next_eq
  subst next
  have headers := append_blocks (p := 3) (q := 3) rfl rfl firstAt firstFrame secondAt secondFrame
  have inputAt : ListAt secondMemory (graph + 2) (ExecutableGraphRecords.inputWords arcs) :=
    arcInputAt'.of_agree_below (by omega) (fun address below => headers.2 address (Or.inl below))
  refine runs_seq_call_le arcsCall (vs := [graph + 2, arcs.length, K, output + 6])
    (by eval_expr) (by wram_words)
    ⟨graph + 2, output + 6, rfl, inputAt, by omega, by change output + 6 + arcWords.length < 2 ^ w; omega,
      arcInputWords, nonnegative, perturbedWords⟩ ?_
  intro next arcMemory arcPos arcPost
  change next = output + 6 + arcWords.length ∧ ListAt arcMemory (output + 6) arcWords ∧
    (∀ address, address < output + 6 ∨ output + 6 + arcWords.length ≤ address →
      arcMemory address = secondMemory address) at arcPost
  rw [arcLength] at arcPost
  obtain ⟨next_eq, arcsAt, arcsFrame⟩ := arcPost
  subst next
  have withArcs := append_blocks (p := 6) (q := 15 * arcs.length) (by rfl) arcLength
    headers.1 headers.2 arcsAt arcsFrame
  refine runs_seq_call_le demandsCall (vs := [0, n, source, target, M, output + 6 + 15 * arcs.length])
    (by eval_expr) (by wram_words)
    ⟨output + 6 + 15 * arcs.length, rfl, by simpa only [Nat.zero_add] using nWord, endFinal⟩ ?_
  intro returned finalMemory finalPos finalPost
  change returned = output + 6 + 15 * arcs.length + 3 * n ∧
    ListAt finalMemory (output + 6 + 15 * arcs.length) demandWords ∧
    (∀ address, address < output + 6 + 15 * arcs.length ∨ output + 6 + 15 * arcs.length + 3 * n ≤ address →
      finalMemory address = arcMemory address) at finalPost
  obtain ⟨returned_eq, demandsAt, demandsFrame⟩ := finalPost
  have complete := append_blocks (p := 6 + 15 * arcs.length) (q := 3 * n)
    (by simp only [List.length_append, List.length_cons, List.length_nil, arcLength]) demandLength
    withArcs.1 withArcs.2 (by simpa only [Nat.add_assoc] using demandsAt)
    (by simpa only [Nat.add_assoc] using demandsFrame)
  have returnedWord : returned < 2 ^ w := by omega
  refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
  · refine ⟨by change returned = output + (recordWords n source target M U arcs).length; omega, ?_, ?_⟩
    · exact complete.1
    · intro address outside
      change address < output ∨ output + (recordWords n source target M U arcs).length ≤ address at outside
      exact complete.2 address (by omega)
  · simp only [contract, ExecutableRecordStore.contract, ExecutablePerturbedGraphRecords.contract,
      ExecutableSTDemandRecords.contract, Expr.size_reg, Expr.size_bin, Expr.size_load,
      Expr.size_const, argsSize_cons, argsSize_nil]
    omega

end BuyAtBulkTight.Solver.ExecutableFirstRecordBuilder

#print axioms BuyAtBulkTight.Solver.ExecutableFirstRecordBuilder.meetsContract
