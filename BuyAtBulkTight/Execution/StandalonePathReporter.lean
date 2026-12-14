import BuyAtBulkTight.Execution.ExplicitPathReporter

/-!
# A uniform standalone path-reporting program

The machine input is `maxLabel :: walk`. It computes the last-occurrence table in
fresh memory, emits the simple path, copies it to the standard output region, and
returns its length. `standalone_reports` is a `WordRAM.RunsTo` theorem for one fixed
deterministic program and the standard uniform word size `WordRAM.wordSize 2 input`.
The bound includes table construction, output reporting, copying, and the entry call.
-/

namespace BuyAtBulkTight.Execution.LastOccurrence

open WordRAM
open scoped WordRAM

def copyOutput : Stmt :=
  forRange 7 (.const 0) (.reg 6)
    (.store (.reg 7) (.load (.bin .add (.reg 3) (.reg 7))))

theorem copyOutput_runs {w : Nat} (program : Program) (ω : Nat → Bool)
    (st : State) (src : Nat) (ys : List Nat)
    (h3 : st.regs 3 = src) (h6 : st.regs 6 = ys.length)
    (hlist : ListAt st.mem src ys) (hsep : ys.length ≤ src)
    (hroom : src + ys.length + 1 < 2 ^ w) :
    ∃ result cost, Runs w program ω copyOutput st .normal result cost ∧
      result.regs 6 = ys.length ∧ ListAt result.mem 0 ys ∧
      (∀ k, ys.length ≤ k → result.mem k = st.mem k) ∧
      result.pos = st.pos ∧ cost ≤ 15 * ys.length + 7 := by
  let Inv (i : Nat) (s : State) : Prop :=
    s.regs 3 = src ∧ s.regs 6 = ys.length ∧ s.regs 7 = i ∧ s.pos = st.pos ∧
    ListAt s.mem src ys ∧ ListAt s.mem 0 (ys.take i) ∧
    (∀ k, i ≤ k → s.mem k = st.mem k)
  have hloop := Triple.forRange_const (p := program) (r := 7) (lo := .const 0) (hi := .reg 6)
    (body := .store (.reg 7) (.load (.bin .add (.reg 3) (.reg 7)))) (Inv := Inv)
    (P := fun s => s = st) 6 0 ys.length (by omega) (by omega : 1 < 2 ^ w) (fun _ => by omega)
    (fun s hs => by
      subst s
      refine ⟨by eval_expr, ?_⟩
      refine ⟨by simp [h3], by simp [h6], by simp, rfl, hlist, ?_, fun _ _ => rfl⟩
      simp)
    (fun _ _ _ _ hi => hi.2.2.1)
    (fun _ s _ _ hi => by
      have hr : s.regs 6 = ys.length := hi.2.1
      eval_expr)
    (fun i _ hi => by
      intro s ω hs
      rcases hs with ⟨hs3, hs6, hs7, hspos, hsrc, hprefix, hframe⟩
      let result : State := {s with mem := Function.update s.mem i ys[i]}
      refine ⟨.normal, result, 6, ?_, ?_, le_rfl⟩
      · exact runs_store_iff.mpr ⟨i, ys[i], by eval_expr,
          by apply Expr.eval_load_of_eq (by eval_expr); exact hsrc i hi, rfl, rfl, rfl⟩
      · refine ⟨?_, hs7⟩
        refine ⟨by simp [result, hs3], by simp [result, hs6], by simp, hspos,
          hsrc.update_lt (by omega), ?_, ?_⟩
        · have ht : ys.take (i + 1) = ys.take i ++ [ys[i]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hi]
            rfl
          change ListAt (Function.update s.mem i ys[i]) 0 (ys.take (i + 1))
          rw [ht]
          simpa only [List.length_take, Nat.min_eq_left hi.le, Nat.zero_add] using hprefix.snoc ys[i]
        · intro k hk
          change Function.update s.mem i ys[i] k = st.mem k
          rw [Function.update_of_ne (by omega)]
          exact hframe k (by omega))
  obtain ⟨o, result, cost, hr, hp, hc⟩ := hloop st ω rfl
  cases o with
  | returned v => exact False.elim hp
  | normal =>
    refine ⟨result, cost, hr, hp.2.1, ?_, hp.2.2.2.2.2.2, hp.2.2.2.1, ?_⟩
    · simpa using hp.2.2.2.2.2.1
    · simpa [Nat.mul_comm] using hc

/-- Procedure zero takes the total encoded input length in register zero, as required by
`WordRAM.run`; it reads the maximum label from the first input cell. -/
def standaloneEntry : Stmt :=
  .assign 1 (.bin .sub (.reg 0) (.const 1)) ;;
  .assign 2 (.load (.const 0)) ;;
  .assign 3 (.bin .add (.bin .add (.reg 0) (.reg 2)) (.const 1)) ;;
  .call 4 1 [.const 1, .reg 1, .reg 0] ;;
  .call 5 2 [.const 1, .reg 1, .reg 0, .reg 3] ;;
  .assign 6 (.bin .sub (.reg 5) (.reg 3)) ;;
  copyOutput ;;
  .ret (.reg 6)

def standaloneProgram : Program := ⟨[standaloneEntry, buildIndex, reportIndexed]⟩

theorem standaloneProgram_deterministic : standaloneProgram.IsDeterministic := by
  simp [standaloneProgram, standaloneEntry, copyOutput, forRange, forUp,
    Program.IsDeterministic, Stmt.NoRand]

private theorem encoded_listAt (maxLabel : Nat) (xs : List Nat) :
    ListAt (initMem (maxLabel :: xs)) 1 xs := by
  intro i hi
  calc initMem (maxLabel :: xs) (1 + i) = xs.getD i 0 := by simp [initMem, Nat.add_comm]
    _ = xs[i] := List.getD_eq_getElem _ _ hi

private theorem encoded_zero (maxLabel : Nat) (xs : List Nat) (k : Nat)
    (hk : xs.length + 1 ≤ k) : initMem (maxLabel :: xs) k = 0 := by
  exact List.getD_eq_default _ _ (by simpa using hk)

theorem standaloneEntry_runs {w : Nat} (ω : Nat → Bool) (maxLabel : Nat) (xs : List Nat)
    (hlabels : ∀ v ∈ xs, v ≤ maxLabel)
    (hroom : 2 * xs.length + maxLabel + 3 < 2 ^ w) :
    ∃ result cost,
      Runs w standaloneProgram ω standaloneEntry
        (startState [xs.length + 1] (initMem (maxLabel :: xs)) 0)
        (.returned (indexedErase xs).length) result cost ∧
      ListAt result.mem 0 (indexedErase xs) ∧ result.pos = 0 ∧
      cost ≤ 22 * xs.length + 39 * (indexedErase xs).length + 62 := by
  let inputMem := initMem (maxLabel :: xs)
  let outputBase := xs.length + maxLabel + 2
  have hq := (indexedErase_correct xs).2.1.length_le
  obtain ⟨built, cb, hbRun, hbList, hbTable, hbFrame, hbPos, hbCost⟩ :=
    buildIndex_runs (w := w) standaloneProgram ω inputMem 0 1 (xs.length + 1) maxLabel xs
      (encoded_listAt maxLabel xs) hlabels (by omega) (by omega)
      (fun _ _ => encoded_zero _ _ _ (by omega))
  obtain ⟨reported, hrRun, hrList, hrFrame, hrPos⟩ :=
    reportIndexed_runs (w := w) standaloneProgram ω built.mem built.pos 1 (xs.length + 1)
      outputBase maxLabel xs hbList hlabels hbTable (by dsimp [outputBase]; omega)
      (by dsimp [outputBase]; omega) (by dsimp [outputBase]; omega)
  let st₀ := startState [xs.length + 1] inputMem 0
  let st₁ : State := {st₀ with regs := Function.update st₀.regs 1 xs.length}
  let st₂ : State := {st₁ with regs := Function.update st₁.regs 2 maxLabel}
  let st₃ : State := {st₂ with regs := Function.update st₂.regs 3 outputBase}
  let st₄ : State := {built with regs := Function.update st₃.regs 4 0}
  let st₅ : State :=
    {reported with regs := Function.update st₄.regs 5 (outputBase + (indexedErase xs).length)}
  let st₆ : State := {st₅ with regs := Function.update st₅.regs 6 (indexedErase xs).length}
  have hcopy3 : st₆.regs 3 = outputBase := by simp [st₆, st₅, st₄, st₃]
  have hcopy6 : st₆.regs 6 = (indexedErase xs).length := by simp [st₆]
  obtain ⟨result, cc, hcRun, hc6, hcList, hcFrame, hcPos, hcCost⟩ :=
    copyOutput_runs (w := w) standaloneProgram ω st₆ outputBase (indexedErase xs)
      hcopy3 hcopy6 hrList (by dsimp [outputBase]; omega) (by dsimp [outputBase]; omega)
  have hbCall : Runs w standaloneProgram ω (.call 4 1 [.const 1, .reg 1, .reg 0])
      st₃ .normal st₄ (cb + 4) := by
    apply runs_call_iff.mpr
    refine ⟨[1, xs.length, xs.length + 1], buildIndex, .returned 0, built, cb, ?_,
      by simp [standaloneProgram], hbRun, rfl, rfl, by simp; omega⟩
    have hconst : 1 < 2 ^ w := by omega
    simp [evalArgs, Expr.eval, hconst, st₃, st₂, st₁, st₀, startState]
  have hrCall : Runs w standaloneProgram ω (.call 5 2 [.const 1, .reg 1, .reg 0, .reg 3])
      st₄ .normal st₅ (24 * (indexedErase xs).length + 15) := by
    apply runs_call_iff.mpr
    refine ⟨[1, xs.length, xs.length + 1, outputBase], reportIndexed,
      .returned (outputBase + (indexedErase xs).length), reported,
      24 * (indexedErase xs).length + 10, ?_, by simp [standaloneProgram], hrRun,
      rfl, rfl, by simp; omega⟩
    have hconst : 1 < 2 ^ w := by omega
    simp [evalArgs, Expr.eval, hconst, st₄, st₃, st₂, st₁, st₀, startState]
  refine ⟨result, cb + 24 * (indexedErase xs).length + cc + 45,
    ?_, hcList, hcPos.trans (hrPos.trans hbPos), by omega⟩
  unfold standaloneEntry
  apply runs_seq_iff.mpr
  right
  refine ⟨st₁, 4, cb + 24 * (indexedErase xs).length + cc + 40, ?_, ?_, by omega⟩
  · apply runs_assign_iff.mpr
    refine ⟨xs.length, ?_, rfl, rfl, rfl⟩
    have he : (Expr.bin .sub (.reg 0) (.const 1)).eval w
        (startState [xs.length + 1] (initMem (maxLabel :: xs)) 0) =
        some (xs.length + 1 - 1) := by eval_expr
    simpa using he
  · apply runs_seq_iff.mpr
    right
    refine ⟨st₂, 3, cb + 24 * (indexedErase xs).length + cc + 36, ?_, ?_, by omega⟩
    · exact runs_assign_iff.mpr ⟨maxLabel,
        by apply Expr.eval_load_of_eq (by eval_expr); rfl, rfl, rfl, rfl⟩
    · apply runs_seq_iff.mpr
      right
      refine ⟨st₃, 6, cb + 24 * (indexedErase xs).length + cc + 29, ?_, ?_, by omega⟩
      · have hs0 : st₂.regs 0 = xs.length + 1 := by simp [st₂, st₁, st₀, startState]
        have hs2 : st₂.regs 2 = maxLabel := by simp [st₂]
        apply runs_assign_iff.mpr
        refine ⟨outputBase, ?_, rfl, rfl, rfl⟩
        have he : (Expr.bin .add (.bin .add (.reg 0) (.reg 2)) (.const 1)).eval w st₂ =
            some (xs.length + 1 + maxLabel + 1) := by eval_expr
        simpa [outputBase, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he
      · apply runs_seq_iff.mpr
        right
        refine ⟨st₄, cb + 4, 24 * (indexedErase xs).length + cc + 24, hbCall, ?_, by omega⟩
        apply runs_seq_iff.mpr
        right
        refine ⟨st₅, 24 * (indexedErase xs).length + 15, cc + 8, hrCall, ?_, by omega⟩
        apply runs_seq_iff.mpr
        right
        refine ⟨st₆, 4, cc + 3, ?_, ?_, by omega⟩
        · have hs3 : st₅.regs 3 = outputBase := by simp [st₅, st₄, st₃]
          have hs5 : st₅.regs 5 = outputBase + (indexedErase xs).length := by simp [st₅]
          apply runs_assign_iff.mpr
          refine ⟨(indexedErase xs).length, ?_, rfl, rfl, rfl⟩
          simpa using Expr.eval_sub (Expr.eval_reg_of_eq hs5) (Expr.eval_reg_of_eq hs3)
            (show outputBase + (indexedErase xs).length < 2 ^ w by dsimp [outputBase]; omega)
        · apply runs_seq_iff.mpr
          right
          refine ⟨result, cc, 2, hcRun, ?_, rfl⟩
          exact runs_ret_iff.mpr ⟨(indexedErase xs).length, Expr.eval_reg_of_eq hc6,
            rfl, rfl, rfl⟩

private theorem max_fold_le (maxLabel : Nat) (xs : List Nat)
    (hlabels : ∀ v ∈ xs, v ≤ maxLabel) : xs.foldr max 0 ≤ maxLabel := by
  induction xs with
  | nil => simp
  | cons v tail ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨hlabels v (by simp), ih (fun x hx => hlabels x (by simp [hx]))⟩

theorem standalone_word_bound (maxLabel : Nat) (xs : List Nat)
    (hlabels : ∀ v ∈ xs, v ≤ maxLabel) :
    2 * xs.length + maxLabel + 3 < 2 ^ wordSize 2 (maxLabel :: xs) := by
  have hm : (maxLabel :: xs).foldr max 0 = maxLabel := by
    simp [Nat.max_eq_left (max_fold_le maxLabel xs hlabels)]
  have hp := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : Nat)) (xs.length + maxLabel + 3)
  simp only [wordSize, List.length_cons, hm]
  rw [show xs.length + 1 + maxLabel + 2 = xs.length + maxLabel + 3 by omega]
  rw [show 2 * (Nat.log 2 (xs.length + maxLabel + 3) + 1) =
      (Nat.log 2 (xs.length + maxLabel + 3) + 1) * 2 by omega, pow_mul, pow_two]
  simp only [Nat.succ_eq_add_one] at hp
  nlinarith

/-- Uniform machine-level input/output theorem. Input encoding, fresh index allocation,
all output writes, and the standard top-level procedure call are included in the bound. -/
theorem standalone_reports (ω : Nat → Bool) (maxLabel : Nat) (xs : List Nat)
    (hlabels : ∀ v ∈ xs, v ≤ maxLabel) :
    ∃ cost,
      RunsTo (wordSize 2 (maxLabel :: xs)) standaloneProgram (maxLabel :: xs) ω
        (indexedErase xs) cost ∧
      cost ≤ 22 * xs.length + 39 * (indexedErase xs).length + 64 := by
  let w := wordSize 2 (maxLabel :: xs)
  obtain ⟨result, cost, hrun, hlist, hpos, hcost⟩ :=
    standaloneEntry_runs (w := w) ω maxLabel xs hlabels (standalone_word_bound _ _ hlabels)
  let initial : State := {mem := initMem (maxLabel :: xs), regs := fun _ => 0, pos := 0}
  let final : State := {result with regs := Function.update initial.regs 0 (indexedErase xs).length}
  have hcall : Runs w standaloneProgram ω (.call 0 0 [.const (maxLabel :: xs).length])
      initial .normal final (cost + 2) := by
    apply runs_call_iff.mpr
    refine ⟨[xs.length + 1], standaloneEntry, .returned (indexedErase xs).length,
      result, cost, ?_, by simp [standaloneProgram], hrun, rfl, rfl, by simp; omega⟩
    have hn : xs.length + 1 < 2 ^ w := by
      have := standalone_word_bound maxLabel xs hlabels
      change 2 * xs.length + maxLabel + 3 < 2 ^ w at this
      omega
    simp [evalArgs, Expr.eval, hn]
  have hout : (List.range (indexedErase xs).length).map result.mem = indexedErase xs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simpa using hlist i hj
  obtain ⟨fuel, hfuel⟩ := hcall
  refine ⟨cost + 2, ⟨fuel, ?_⟩, by omega⟩
  dsimp [w, initial] at hfuel
  rw [run]
  simp only [List.length_cons]
  rw [hfuel]
  simp [initial, final, hout]

/-- The forest expansion permits consecutive copies with the same original label. This
path construction erases those dummy steps and has the original endpoints in its type. -/
def reportedExpandedPath {G : SimpleGraph Nat} {xs : List Nat} (hne : xs ≠ [])
    (hxs : xs.IsChain (fun x y => x = y ∨ G.Adj x y)) :
    G.Walk (xs.head hne) (xs.getLast hne) :=
  (SimpleGraph.Walk.ofSupport (indexedErase xs) (indexedErase_nonempty hne)
    (indexedErase_chain_of_eq_or hxs)).copy (indexedErase_head hne) (indexedErase_last hne)

theorem reportedExpandedPath_support {G : SimpleGraph Nat} {xs : List Nat} (hne : xs ≠ [])
    (hxs : xs.IsChain (fun x y => x = y ∨ G.Adj x y)) :
    (reportedExpandedPath hne hxs).support = indexedErase xs := by
  simp [reportedExpandedPath, SimpleGraph.Walk.support_ofSupport]

theorem reportedExpandedPath_isPath {G : SimpleGraph Nat} {xs : List Nat} (hne : xs ≠ [])
    (hxs : xs.IsChain (fun x y => x = y ∨ G.Adj x y)) :
    (reportedExpandedPath hne hxs).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, reportedExpandedPath_support]
  exact (indexedErase_correct xs).1

/-- End-to-end graph and machine theorem, including equal-label dummy forest edges. -/
theorem standalone_reports_path (ω : Nat → Bool) (maxLabel : Nat) {G : SimpleGraph Nat}
    (xs : List Nat) (hne : xs ≠ [])
    (hxs : xs.IsChain (fun x y => x = y ∨ G.Adj x y))
    (hlabels : ∀ v ∈ xs, v ≤ maxLabel) :
    ∃ cost,
      RunsTo (wordSize 2 (maxLabel :: xs)) standaloneProgram (maxLabel :: xs) ω
        (reportedExpandedPath hne hxs).support cost ∧
      (reportedExpandedPath hne hxs).IsPath ∧
      List.Sublist (reportedExpandedPath hne hxs).support xs ∧
      cost ≤ 22 * xs.length + 39 * (reportedExpandedPath hne hxs).support.length + 64 := by
  obtain ⟨cost, hrun, hcost⟩ := standalone_reports ω maxLabel xs hlabels
  refine ⟨cost, ?_, reportedExpandedPath_isPath hne hxs, ?_, ?_⟩
  · simpa [reportedExpandedPath_support] using hrun
  · simpa [reportedExpandedPath_support] using (indexedErase_correct xs).2.1
  · simpa [reportedExpandedPath_support] using hcost

end BuyAtBulkTight.Execution.LastOccurrence
