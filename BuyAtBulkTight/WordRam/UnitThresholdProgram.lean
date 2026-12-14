import BuyAtBulkTight.WordRam.UnitThresholdInput

/-! A closed threshold decision procedure: actual workspace initialization,
queue clearing, unit-cost Dijkstra, and the actual stamp/distance test are
executed in one memory.  The input contains CSR records and coefficient keys,
not an optimum, a shortest path, or a reachability answer. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep MinCostFlow.LowStretch

wram_def unitThresholdTest (initializer clear runner finite : ℕ)
    (keys, base, vertices, arcs, source, target, threshold) {
  result := initializer(keys, base + 2 * vertices + arcs, vertices, arcs, threshold)
  result := clear(base + 8 * vertices + 3 * arcs, 1, vertices + 1)
  result := runner(base + 8 * vertices + 3 * arcs, 1, arcs + 1, vertices + 1,
    base, base + vertices, base + 2 * vertices, base + 2 * vertices + arcs,
    base + 2 * vertices + 2 * arcs, base + 2 * vertices + 3 * arcs, 1,
    base + 3 * vertices + 3 * arcs, vertices, 1, base + 8 * vertices + 5 * arcs + 9, source)
  answer := finite(base + 3 * vertices + 3 * arcs, vertices, target)
  return answer
}

def unitThresholdC (w : ℕ) (input : UnitThresholdInput) (threshold : ℕ) : Contract where
  pre args memory := args = input.args threshold ∧ input.Foundation w memory
  post _ before value after := (value = 0 ∨ value = 1) ∧
    (value = 1 ↔ input.predicate threshold) ∧ input.Foundation w after ∧
    ∀ address, address < input.layout.CS ∨ input.scratch + 2 ≤ address → after address = before address
  cost _ _ := 10000 * (input.vertexKeys.length + input.dartKeys.length + 1)

theorem unitThresholdTest_meets {w : ℕ} {program : Program} {entry initializer reader clear runner finite : ℕ}
    (placed : program.procs[entry]? = some (unitThresholdTest initializer clear runner finite))
    (initializerPlaced : program.procs[initializer]? = some (initializeUnitWorkspace reader))
    (readerPlaced : program.procs[reader]? = some readUnitInitialWord)
    (clearCorrect : MeetsContract w program clear (pqClearC w))
    (runCorrect : MeetsContract w program runner (dijRunC w))
    (finitePlaced : program.procs[finite]? = some readUnitFinite)
    (input : UnitThresholdInput) (threshold : ℕ) :
    MeetsContract w program entry (unitThresholdC w input threshold) := by
  apply meetsContract_of_runs placed
  intro args memory position coins words pre
  obtain ⟨rfl, initial⟩ := pre
  obtain ⟨valid, topology, keysAt, memoryWords⟩ := initial
  have initial : input.Foundation w memory := ⟨valid, topology, keysAt, memoryWords⟩
  have space := valid.space
  have keyBefore := valid.keyBefore
  have sourceBound := valid.sourceBound
  have targetBound := valid.targetBound
  have thresholdWord : threshold < 2 ^ w := words threshold (by simp [UnitThresholdInput.args])
  have keyWord : input.keyBase < 2 ^ w := words input.keyBase (by simp [UnitThresholdInput.args])
  let snapshot := unitInitSnapshot memory input.vertexKeys input.dartKeys.length threshold input.keyBase input.layout.CS
  have initPre : (nativeUnitInitC w snapshot).pre
      [input.keyBase, input.layout.CS, input.vertexKeys.length, input.dartKeys.length, threshold] memory :=
    unitInitSnapshot_pre keysAt (by simp only [UnitThresholdInput.layout, unitCSRLayout]; omega)
      valid.initSpace memoryWords
  have initCorrect := NativeArrays.meets_withWords
    (nativeUnitInit_meets (w := w) initializerPlaced readerPlaced snapshot)
  have safeClear := NativeArrays.meets_withWords clearCorrect
  have safeRun := NativeArrays.meets_withWords runCorrect
  have initEnd : input.layout.CS + unitInitLength input.vertexKeys.length input.dartKeys.length = input.scratch := by
    simp only [UnitThresholdInput.layout, unitCSRLayout, unitInitLength, UnitThresholdInput.scratch, unitCSRScratch]
    omega
  apply runs_start_le
  unfold unitThresholdTest
  refine runs_seq_call_le initCorrect
    (vs := [input.keyBase, input.layout.CS, input.vertexKeys.length, input.dartKeys.length, threshold])
    (by simp only [UnitThresholdInput.args, UnitThresholdInput.layout, unitCSRLayout]; eval_expr)
    (by simp only [UnitThresholdInput.layout, unitCSRLayout]; wram_words)
    ⟨initPre, memoryWords⟩ ?_
  intro ignored prepared preparedPosition initializedPost
  obtain ⟨⟨_, _, initialized, initFrame⟩, preparedWords⟩ := initializedPost
  change ListAt prepared input.layout.CS (unitInitialWords input.vertexKeys input.dartKeys.length threshold) at initialized
  have initKept : ∀ address < input.layout.CS, prepared address = memory address := by
    intro address bound
    apply initFrame address
    change address ∉ Set.Ico input.layout.CS (input.layout.CS + snapshot.old.length)
    simp only [Set.mem_Ico, not_and]
    omega
  have preparedTopology := topology.congr initKept
  have arrays := unitInitialWords_arrays preparedTopology initialized
  have shape := arrays.shape (by omega) valid.dartBounds valid.space
  have headers := unitInitialWords_header (base := input.base) (dartKeys := input.dartKeys) initialized
  refine runs_seq_call_le safeClear (vs := [input.layout.D, 1, input.vertexKeys.length + 1])
    (by simp only [UnitThresholdInput.args, UnitThresholdInput.layout, unitCSRLayout]; eval_expr)
    (by simp only [UnitThresholdInput.layout, unitCSRLayout]; wram_words)
    ⟨valid.clearPre initialized, preparedWords⟩ ?_
  intro ignoredClear cleared clearedPosition clearPost
  obtain ⟨clearPost, clearedWords⟩ := clearPost
  have clearedFacts := clearPost input.layout.D 1 (input.dartKeys.length + 1)
    (input.vertexKeys.length + 1) rfl headers.2.1
  have clearedBelow : ∀ address < input.layout.D, cleared address = prepared address := by
    intro address bound
    exact clearedFacts.2.2 address (by unfold pqOut; omega)
  have clearedGraph : input.layout.g cleared = input.layout.g prepared :=
    input.layout.g_congr shape (fun address bound => clearedBelow address (by
      simp only [UnitThresholdInput.layout, unitCSRLayout] at bound ⊢
      omega))
  have ready := valid.runPre preparedTopology initialized clearedFacts
  have runWords : ∀ value ∈ input.layout.argsS input.scratch input.source, value < 2 ^ w := by
    simp only [DL.argsS, UnitThresholdInput.layout, unitCSRLayout, UnitThresholdInput.scratch, unitCSRScratch]
    wram_words
  have runBound := dijkstra_runCost_bound ready.2.2.2.1 input.scratch input.source
  have runBound' : runCost (input.layout.argsS input.scratch input.source) cleared ≤
      2400 * (input.dartKeys.length + input.vertexKeys.length + 2) := by
    change runCost (input.layout.argsS input.scratch input.source) cleared ≤
      (200 * (Nat.log 2 1 + 2) + 2000) * ((input.dartKeys.length + 1) + input.vertexKeys.length + 1) at runBound
    simp only [show Nat.log 2 1 = 0 by decide, Nat.reduceAdd, Nat.reduceMul] at runBound
    convert runBound using 1 <;> congr 1 <;> omega
  refine runs_seq_call_le safeRun (vs := input.layout.argsS input.scratch input.source)
    (by simp only [UnitThresholdInput.args, UnitThresholdInput.layout, unitCSRLayout,
      UnitThresholdInput.scratch, unitCSRScratch, DL.argsS]; eval_expr)
    runWords ⟨⟨input.run threshold, ready⟩, clearedWords⟩ ?_
  intro ignoredRun completedMemory completedPosition runPostcondition
  obtain ⟨runPostcondition, completedWords⟩ := runPostcondition
  have completed : runPost w (input.run threshold)
      (input.layout.argsS input.scratch input.source) cleared 0 completedMemory :=
    runPostcondition (input.run threshold) ready
  have truth : unitTent completedMemory input.layout.TS input.vertexKeys.length input.target <
      input.vertexKeys.length + 1 ↔ input.predicate threshold := by
    change input.layout.tentOf completedMemory input.target < input.layout.INF ↔ _
    have reach : input.layout.tentOf completedMemory input.target < input.layout.INF ↔
        ∃ cost, (input.layout.g cleared).Reach input.source input.target cost ∧ cost < input.layout.INF :=
      dijkstra_runPost_reachable completed (valid.allowed threshold).2
    rw [reach]
    rw [clearedGraph]
    exact arrays.thresholdReach_iff input.source input.target sourceBound targetBound valid.sourceFree valid.targetFree
  have preserved : ∀ address, address < input.layout.CS ∨ input.scratch + 2 ≤ address →
      completedMemory address = memory address := by
    intro address outside
    obtain ⟨state, invariant, _⟩ := completed
    have keep : input.layout.KeepS input.scratch address := by
      rcases outside with low | high
      · left
        simp only [UnitThresholdInput.layout, unitCSRLayout] at low ⊢
        omega
      · exact Or.inr (Or.inr ⟨by rw [input.queueEnd]; omega, by omega, by omega⟩)
    have first := invariant.2.2.2.2.2.2.2.2 address keep
    have second := clearedFacts.2.2 address (by
      simp only [pqOut, UnitThresholdInput.layout, unitCSRLayout, UnitThresholdInput.scratch, unitCSRScratch] at outside ⊢
      omega)
    have third : prepared address = memory address := by
      apply initFrame address
      change address ∉ Set.Ico input.layout.CS (input.layout.CS + snapshot.old.length)
      have oldLength : snapshot.old.length = unitInitLength input.vertexKeys.length input.dartKeys.length :=
        List.length_ofFn
      rw [oldLength, initEnd]
      simp only [Set.mem_Ico, not_and]
      omega
    exact first.trans (second.trans third)
  have finiteCorrect := readUnitFinite_meets (w := w) finitePlaced input.layout.TS input.vertexKeys.length input.target
  refine runs_seq_call_le finiteCorrect (vs := [input.layout.TS, input.vertexKeys.length, input.target])
    (by simp only [UnitThresholdInput.args, UnitThresholdInput.layout, unitCSRLayout]; eval_expr)
    (by simp only [UnitThresholdInput.layout, unitCSRLayout]; wram_words)
    ⟨rfl, targetBound, by simp only [UnitThresholdInput.layout, unitCSRLayout]; omega, completedWords⟩ ?_
  intro returned finalMemory finalPosition finalPost
  obtain ⟨boolean, answer, rfl⟩ := finalPost
  have returnedWord : returned < 2 ^ w := by omega
  refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
  · exact ⟨boolean, answer.trans truth,
      initial.congr (fun address bound => preserved address (Or.inl bound)) completedWords, preserved⟩
  · simp only [NativeArrays.withWords, nativeUnitInitC, pqClearC, dijRunC, ghostC, unitFiniteC,
      unitThresholdC, snapshot, unitInitSnapshot, unitInitLength, Expr.size_reg, Expr.size_bin,
      Expr.size_const, argsSize_cons, argsSize_nil, List.getD_cons_zero, List.getD_cons_succ, startState]
    omega

def unitThresholdProgram : Program :=
  ⟨[unitThresholdTest 1 3 4 10, initializeUnitWorkspace 2, readUnitInitialWord, pqClear,
    dijRun 5 6, pqPush 9, dijStep 7 8, pqPop 9, relaxAll 5, ttUpdate, readUnitFinite]⟩

private theorem threshold_one_placement {program : Program} {entry : ℕ} {body : Stmt}
    (placed : program.procs[entry]? = some body) : program.HasAt entry [body] := by
  intro i bound
  have zero : i = 0 := by simpa only [List.length_singleton, Nat.lt_one_iff] using bound
  subst i
  simpa only [Nat.add_zero, List.getElem_cons_zero] using placed

theorem unitThresholdProgram_meets (w : ℕ) (input : UnitThresholdInput) (threshold : ℕ) :
    MeetsContract w unitThresholdProgram 0 (unitThresholdC w input threshold) := by
  have tree : MeetsContract w unitThresholdProgram 9 (ttUpdateC w) :=
    ttUpdate_spec (threshold_one_placement (by rfl))
  have push : MeetsContract w unitThresholdProgram 5 (pqPushC w) :=
    pqPush_spec (threshold_one_placement (by rfl)) tree
  have pop : MeetsContract w unitThresholdProgram 7 (pqPopC w) :=
    pqPop_spec (threshold_one_placement (by rfl)) tree
  have relax : MeetsContract w unitThresholdProgram 8 (relaxAllC w) :=
    relaxAll_spec (threshold_one_placement (by rfl)) push
  have step : MeetsContract w unitThresholdProgram 6 (dijStepC w) :=
    dijStep_spec (threshold_one_placement (by rfl)) pop relax
  have runner : MeetsContract w unitThresholdProgram 4 (dijRunC w) :=
    dijRun_spec (threshold_one_placement (by rfl)) push step
  have clear : MeetsContract w unitThresholdProgram 3 (pqClearC w) :=
    pqClear_spec (threshold_one_placement (by rfl))
  exact unitThresholdTest_meets (by rfl) (by rfl) (by rfl) clear runner (by rfl) input threshold

theorem unitThresholdProgram_deterministic : unitThresholdProgram.IsDeterministic := by
  simp [unitThresholdProgram, Program.IsDeterministic, unitThresholdTest, initializeUnitWorkspace,
    readUnitInitialWord, readUnitFinite, forRange, forUp, Stmt.NoRand,
    dijRun_noRand, pqPush_noRand, dijStep_noRand, pqPop_noRand, relaxAll_noRand, ttUpdate_noRand, pqClear_noRand]

#print axioms unitThresholdProgram_meets

end BuyAtBulkTight.WordRam
