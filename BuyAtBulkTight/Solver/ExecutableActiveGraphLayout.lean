import BuyAtBulkTight.Solver.ExecutableActiveGraph

set_option autoImplicit false

/-!
# The constructed graph is the exact recovery input of the first result

The original arc records retain the unperturbed costs. The compact flow
array retains the original encoded arc order. These lemmas identify the
linear builder's complete output with `FiniteNetwork.recoveryGraph`,
including inactive zero-capacity slots and the ordered source arc block.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableActiveGraphLayout

open WordRAM MinCostFlow MinCostFlow.Scaling MinCostFlow.Scaling.Machine
open ExecutableGraphRecords ExecutableActiveRecoveryLayout

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A) (flow : A → ℤ)

def originalArc (e : Fin N.toInstance.m) : ArcRecord where
  tail := (N.toInstance.edge e).tail
  head := (N.toInstance.edge e).head
  capacity := (N.toInstance.edge e).upper.toNat
  cost := (N.toInstance.edge e).cost

def items : List (ArcRecord × ℕ) :=
  List.ofFn (fun e => (originalArc N e, (N.encodeFlow flow e).toNat))

theorem items_length : (items N flow).length = N.toInstance.m := List.length_ofFn

theorem input_words :
    ExecutableActiveGraph.inputWords N.toInstance.n (items N flow) =
      N.toInstance.n :: N.toInstance.m :: (List.ofFn (originalWords N)).flatten := by
  simp only [ExecutableActiveGraph.inputWords,
    ExecutableActiveArcArray.inputWords, items, List.flatMap, List.map_ofFn,
    List.length_ofFn, Function.comp_def, originalArc, ArcRecord.words, ExecutableEdgeRecords.edgeWords]
  rfl

theorem flow_words :
    ExecutableActiveArcArray.flowWords (items N flow) =
      List.ofFn (fun e => (N.encodeFlow flow e).toNat) := by
  simp only [ExecutableActiveArcArray.flowWords, items, List.map_ofFn, Function.comp_def]

theorem forward_words :
    ExecutableActiveArcArray.outputWords false N.toInstance.n (items N flow) =
      (List.ofFn (forwardWords N flow)).flatten := by
  simp only [ExecutableActiveArcArray.outputWords, items, List.flatMap, List.map_ofFn,
    Function.comp_def, ExecutableActiveArc.activeArc, originalArc, ArcRecord.words,
    ExecutableEdgeRecords.edgeWords, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem reverse_words :
    ExecutableActiveArcArray.outputWords true N.toInstance.n (items N flow) =
      (List.ofFn (reverseWords N flow)).flatten := by
  simp only [ExecutableActiveArcArray.outputWords, items, List.flatMap, List.map_ofFn,
    Function.comp_def, ExecutableActiveArc.activeArc, originalArc, ArcRecord.words,
    ExecutableEdgeRecords.edgeWords, ↓reduceIte, Int.natAbs_neg, negatedCostSign_eq]
  rfl

private theorem source_words (n : ℕ) :
    (List.ofFn (fun v : Fin n => [n, v.val, n + 1, 0, 0])).flatten =
      ExecutableSourceArcs.outputWords n 0 n := by
  have indices : List.ofFn (fun v : Fin n => v.val) = List.range' 0 n := by
    apply List.ext_getElem
    · simp
    · intro i first second
      simp
  have mapped : List.ofFn (fun v : Fin n => [n, v.val, n + 1, 0, 0]) =
      (List.ofFn (fun v : Fin n => v.val)).map (fun i => [n, i, n + 1, 0, 0]) := by
    rw [List.map_ofFn]
    rfl
  rw [mapped, indices]
  rfl

private theorem castLE_eq_castAdd {m n : ℕ} (h : m ≤ m + n) (e : Fin m) :
    Fin.castLE h e = Fin.castAdd n e := by
  apply Fin.ext
  rfl

/-- Exact equality, with no permutation or dropped zero-capacity slots. -/
theorem output_words (zeroLower : ∀ a, N.lower a = 0)
    (feasible : N.Feasible (fun a => (flow a : ℝ))) :
    ExecutableActiveGraph.outputWords N.toInstance.n (items N flow) =
      (N.recoveryGraph (fun a => (flow a : ℝ))).solverWords := by
  rw [ExecutableActiveGraph.outputWords, items_length, forward_words, reverse_words]
  unfold Circulation.solverWords
  rw [List.flatMap, ← List.ofFn_eq_map, List.ofFn_add, List.flatten_append,
    List.ofFn_add, List.flatten_append]
  simp_rw [castLE_eq_castAdd, forward_graph_record N flow zeroLower feasible,
    reverse_graph_record N flow zeroLower feasible, source_graph_record N flow]
  change (N.toInstance.n + 1) :: (2 * N.toInstance.m + N.toInstance.n) ::
    ((List.ofFn (forwardWords N flow)).flatten ++ (List.ofFn (reverseWords N flow)).flatten ++
      ExecutableSourceArcs.outputWords N.toInstance.n 0 N.toInstance.n) =
    (N.toInstance.n + 1) :: (N.toInstance.m + N.toInstance.m + N.toInstance.n) ::
      (((List.ofFn (forwardWords N flow)).flatten ++ (List.ofFn (reverseWords N flow)).flatten) ++
        (List.ofFn (sourceWords N)).flatten)
  rw [show 2 * N.toInstance.m = N.toInstance.m + N.toInstance.m by omega]
  congr 2
  rw [show (List.ofFn (sourceWords N)).flatten =
    ExecutableSourceArcs.outputWords N.toInstance.n 0 N.toInstance.n from source_words _]

/-- The fixed graph builder's actual output is the exact network that the
second result and recovered-potential expression consume. -/
theorem network_meetsContract (w : ℕ) (zeroLower : ∀ a, N.lower a = 0)
    (feasible : N.Feasible (fun a => (flow a : ℝ))) :
    let certified := ExecutableActiveGraph.contract w N.toInstance.n (items N flow)
    MeetsContract w ExecutableActiveGraph.program 0
      { pre := certified.pre
        post := fun args mem returned mem' =>
          returned = args.getD 2 0 + (N.recoveryGraph (fun a => (flow a : ℝ))).solverWords.length ∧
          ListAt mem' (args.getD 2 0) (N.recoveryGraph (fun a => (flow a : ℝ))).solverWords ∧
          ∀ address, address < args.getD 2 0 ∨
              args.getD 2 0 + (N.recoveryGraph (fun a => (flow a : ℝ))).solverWords.length ≤ address →
            mem' address = mem address
        cost := certified.cost } := by
  dsimp only
  have original := ExecutableActiveGraph.program_meetsContract w N.toInstance.n (items N flow)
  have same := output_words N flow zeroLower feasible
  intro args mem pos coins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ :=
    original args mem pos coins words pre
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ?_, bound⟩
  change outcome.value = args.getD 2 0 + (ExecutableActiveGraph.outputWords N.toInstance.n (items N flow)).length ∧
    ListAt finalState.mem (args.getD 2 0) (ExecutableActiveGraph.outputWords N.toInstance.n (items N flow)) ∧
    (∀ address, address < args.getD 2 0 ∨
      args.getD 2 0 + (ExecutableActiveGraph.outputWords N.toInstance.n (items N flow)).length ≤ address →
      finalState.mem address = mem address) at post
  simpa only [same] using post

end BuyAtBulkTight.Solver.ExecutableActiveGraphLayout

#print axioms BuyAtBulkTight.Solver.ExecutableActiveGraphLayout.output_words
#print axioms BuyAtBulkTight.Solver.ExecutableActiveGraphLayout.network_meetsContract
