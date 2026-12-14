import BuyAtBulkTight.WordRam.DijkstraMachine
import BuyAtBulkTight.WordRam.ParentPathSnapshot

/-! Dijkstra followed by actual forward path output, in one memory and one
closed program.  The reachability premise is an ordinary below-sentinel
walk, not an optimum or a supplied shortest-path oracle.  Final reporting
will obtain it from the surviving witness path.  The separate reachability
test in `DijkstraMachine` also covers infeasible threshold searches. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep MinCostFlow.LowStretch

def dijkstraAndRead (runner reader : ℕ) : Stmt :=
  .call 18 runner [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6, .reg 7,
    .reg 8, .reg 9, .reg 10, .reg 11, .reg 12, .reg 13, .reg 14, .reg 15] ;;
  .call 19 reader [.bin .add (.reg 11) (.bin .mul (.const 3) (.reg 12)),
    .reg 15, .reg 16, .reg 12, .reg 17] ;;
  .ret (.reg 19)

def dijkstraPathArgs (G : RunG) (target output : ℕ) : List ℕ :=
  G.L.argsS G.R G.s ++ [target, output]

def dijkstraPathC (w : ℕ) (G : RunG) (original : AG) (target output : ℕ) : Contract where
  pre args memory := args = dijkstraPathArgs G target output ∧
    runPre w G (G.L.argsS G.R G.s) memory ∧
    HopPerturbation.Encoding G.L.NN original (G.L.g memory) ∧ target ∈ G.Nodes ∧
    (∃ cost, (G.L.g memory).Reach G.s target cost ∧ cost < G.L.INF) ∧
    G.R + 2 ≤ output ∧ output + G.L.NN ≤ 2 ^ w ∧ ∀ a, memory a < 2 ^ w
  post _ before value after := ∃ middle path,
    runPost w G (G.L.argsS G.R G.s) before 0 middle ∧
    traceParentsFuel G.L.NN G.s (G.L.par middle) target = some path ∧
    ParentChain (G.L.par middle) G.s target path ∧ path.Nodup ∧ path.length ≤ G.L.NN ∧
    (∀ v ∈ path, v < G.L.NN) ∧ value = path.length ∧ ListAt after output path.reverse ∧
    HopPerturbation.WalkCost original G.s target
      (path.map (HopPerturbation.incomingCost original G.s (G.L.parc middle))).sum (path.length - 1) ∧
    (∀ total hops, HopPerturbation.WalkCost original G.s target total hops → hops ≤ G.L.NN →
      (path.map (HopPerturbation.incomingCost original G.s (G.L.parc middle))).sum ≤ total) ∧
    (∀ a < output, after a = middle a) ∧ (∀ a < G.L.TS, after a = before a)
  cost _ memory := runCost (G.L.argsS G.R G.s) memory + 200 * G.L.NN + 400

theorem dijkstraAndRead_meets {w : ℕ} {program : Program} {entry runner reader tracer reverse : ℕ}
    (placed : program.procs[entry]? = some (dijkstraAndRead runner reader))
    (runCorrect : MeetsContract w program runner (dijRunC w))
    (readPlaced : program.procs[reader]? = some (traceForwardPath tracer reverse))
    (tracePlaced : program.procs[tracer]? = some traceParentArray)
    (reversePlaced : program.procs[reverse]? = some Std.reverse)
    (G : RunG) (original : AG) (target output : ℕ) :
    MeetsContract w program entry (dijkstraPathC w G original target output) := by
  have safeRun := NativeArrays.meets_withWords runCorrect
  apply meetsContract_of_runs placed
  intro args memory position coins words pre
  obtain ⟨rfl, initial, encoding, allowed, reachable, outputAfter, outputEnd, memoryWords⟩ := pre
  have runWords : ∀ v ∈ G.L.argsS G.R G.s, v < 2 ^ w := by
    intro v member
    exact words v (List.mem_append_left _ member)
  have targetWord : target < 2 ^ w := words target (by simp [dijkstraPathArgs])
  have outputWord : output < 2 ^ w := words output (by simp [dijkstraPathArgs])
  have countWord : G.L.NN < 2 ^ w := runWords G.L.NN (by simp [DL.argsS])
  have sourceWord : G.s < 2 ^ w := runWords G.s (by simp [DL.argsS])
  have queueBefore : G.L.D + pqSize G.L.J G.L.A ≤ G.R := initial.2.1
  have shape : G.L.Shape w memory G.Nodes := initial.2.2.2.1
  have parentBefore : G.L.TS + 3 * G.L.NN + G.L.NN ≤ output := by
    have endState := shape.lay.2.2.2.2.2.2
    omega
  have parentWord : G.L.TS + 3 * G.L.NN < 2 ^ w := by omega
  have multiplyWord : 3 * G.L.NN < 2 ^ w := by omega
  have smallWord : 3 < 2 ^ w := by
    have positive : 0 < G.L.NN := by
      have sourceMember := initial.2.2.2.2.1
      have sourceBound := ((shape.ok_iff G.s).mpr sourceMember).1
      omega
    omega
  apply runs_start_le
  unfold dijkstraAndRead
  refine runs_seq_call_le safeRun (vs := G.L.argsS G.R G.s)
    (by simp only [dijkstraPathArgs, DL.argsS, List.cons_append, List.nil_append]; eval_expr)
    runWords ⟨⟨G, initial⟩, memoryWords⟩ ?_
  intro ignored middle middlePosition runPostcondition
  obtain ⟨ghostPost, middleWords⟩ := runPostcondition
  have completed : runPost w G (G.L.argsS G.R G.s) memory 0 middle := ghostPost G initial
  have finite := (dijkstra_runPost_reachable completed allowed).mpr reachable
  obtain ⟨path, result, chain, nodup, length, vertices, walk, _, minimum⟩ :=
    dijkstra_runPost_parent_path completed encoding allowed finite
  let input := parentPathSnapshot middle (G.L.TS + 3 * G.L.NN) G.s target G.L.NN output path
  have inputLength : input.parents.length = G.L.NN := by
    simp only [input, parentPathSnapshot, List.length_ofFn]
  have inputPre : (nativeParentPathC w input).pre
      [G.L.TS + 3 * G.L.NN, G.s, target, G.L.NN, output] middle :=
    parentPathSnapshot_pre chain length vertices parentBefore outputEnd middleWords
  have readCorrect := nativeParentPath_meets (w := w) readPlaced tracePlaced reversePlaced input
  refine runs_seq_call_le readCorrect
    (vs := [G.L.TS + 3 * G.L.NN, G.s, target, G.L.NN, output])
    (by simp only [dijkstraPathArgs, DL.argsS, List.cons_append, List.nil_append]; eval_expr)
    (by wram_words) inputPre ?_
  intro returned finalMemory finalPosition readPostcondition
  obtain ⟨returnedValue, _, pathAt, frame⟩ := readPostcondition
  change returned = path.length at returnedValue
  have returnedWord : returned < 2 ^ w := by omega
  have outputPrefix : ListAt finalMemory output path.reverse := (listAt_append.mp pathAt).1
  have finalFrame : ∀ a < output, finalMemory a = middle a := by
    intro address below
    apply frame address
    change address ∉ Set.Ico output (output + input.old.length)
    simp only [Set.mem_Ico, not_and]
    omega
  have oldFrame : ∀ a < G.L.TS, finalMemory a = memory a := by
    intro address below
    obtain ⟨x, state, _⟩ := completed
    have kept := state.2.2.2.2.2.2.2.2 address (Or.inl below)
    have belowOutput : address < output := by omega
    exact (finalFrame address belowOutput).trans kept
  refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
  · exact ⟨middle, path, completed, result, chain, nodup, length, vertices, returnedValue,
      outputPrefix, walk, minimum, finalFrame, oldFrame⟩
  · simp only [NativeArrays.withWords, dijRunC, ghostC, nativeParentPathC,
      dijkstraPathC, Expr.size_reg, Expr.size_bin, Expr.size_const, argsSize_cons, argsSize_nil,
      inputLength, startState]
    omega

def dijkstraPathProgram : Program :=
  ⟨[dijkstraAndRead 1 8, dijRun 2 3, pqPush 6, dijStep 4 5, pqPop 6, relaxAll 2, ttUpdate,
    pqClear, traceForwardPath 9 10, traceParentArray, Std.reverse]⟩

private theorem one_placement {p : Program} {entry : ℕ} {body : Stmt}
    (placed : p.procs[entry]? = some body) : p.HasAt entry [body] := by
  intro i bound
  have zero : i = 0 := by simpa only [List.length_singleton, Nat.lt_one_iff] using bound
  subst i
  simpa only [Nat.add_zero, List.getElem_cons_zero] using placed

theorem dijkstraPathProgram_meets (w : ℕ) (G : RunG) (original : AG) (target output : ℕ) :
    MeetsContract w dijkstraPathProgram 0 (dijkstraPathC w G original target output) := by
  have tree : MeetsContract w dijkstraPathProgram 6 (ttUpdateC w) :=
    ttUpdate_spec (one_placement (by rfl))
  have push : MeetsContract w dijkstraPathProgram 2 (pqPushC w) :=
    pqPush_spec (one_placement (by rfl)) tree
  have pop : MeetsContract w dijkstraPathProgram 4 (pqPopC w) :=
    pqPop_spec (one_placement (by rfl)) tree
  have relax : MeetsContract w dijkstraPathProgram 5 (relaxAllC w) :=
    relaxAll_spec (one_placement (by rfl)) push
  have step : MeetsContract w dijkstraPathProgram 3 (dijStepC w) :=
    dijStep_spec (one_placement (by rfl)) pop relax
  have runner : MeetsContract w dijkstraPathProgram 1 (dijRunC w) :=
    dijRun_spec (one_placement (by rfl)) push step
  exact dijkstraAndRead_meets (by rfl) runner (by rfl) (by rfl) (by rfl) G original target output

theorem dijkstraPathProgram_deterministic : dijkstraPathProgram.IsDeterministic := by
  simp [dijkstraPathProgram, Program.IsDeterministic, dijkstraAndRead, traceForwardPath,
    traceParentArray, Std.reverse, Stmt.NoRand, forRange, forUp,
    dijRun_noRand, pqPush_noRand, dijStep_noRand, pqPop_noRand, relaxAll_noRand, ttUpdate_noRand,
    pqClear_noRand]

#print axioms dijkstraPathProgram_meets
#print axioms dijkstraPathProgram_deterministic

end BuyAtBulkTight.WordRam
