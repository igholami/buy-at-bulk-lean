import BuyAtBulkTight.Execution.OccurrenceIndexMachine

/-!
# Output-sensitive execution of last-occurrence reporting

`reportIndexed` reads an actual indexed walk and its machine-built last-occurrence
table. Every iteration emits one label and jumps over all subsequent occurrences of
that label. Its exact WordRAM cost is `24 * Q + 10`, where `Q` is the number of labels
actually emitted, even when the input walk contains arbitrarily many repeated labels.
The occurrence-table construction is charged separately by `buildIndex_runs`.
-/

namespace BuyAtBulkTight.Execution.LastOccurrence

open WordRAM
open scoped WordRAM

def reportStep : Stmt :=
  .assign 5 (.load (.bin .add (.reg 0) (.reg 4))) ;;
  .store (.reg 3) (.reg 5) ;;
  .assign 4 (.load (.bin .add (.reg 2) (.reg 5))) ;;
  .assign 3 (.bin .add (.reg 3) (.const 1))

def reportLoop : Stmt := .loop (.bin .lt (.reg 4) (.reg 1)) reportStep

/-- Arguments are input address, input length, table address, and output address. The
returned value is the first address after the output. -/
def reportIndexed : Stmt :=
  .assign 4 (.const 0) ;;
  reportLoop ;;
  .ret (.reg 3)

@[simp] theorem reportIndexed_noRand : reportIndexed.NoRand := by
  simp [reportIndexed, reportLoop, reportStep, Stmt.NoRand]

theorem reportLoop_runs {w : Nat} (program : Program) (ω : Nat → Bool)
    {xs : List Nat} {table : Nat → Nat} {i : Nat} {ys : List Nat}
    (htrace : Report xs (fun j => table (xs.getD j 0)) i ys)
    (a b maxLabel : Nat) (hlabels : ∀ v ∈ xs, v ≤ maxLabel)
    (st : State) (out : Nat)
    (h0 : st.regs 0 = a) (h1 : st.regs 1 = xs.length) (h2 : st.regs 2 = b)
    (h3 : st.regs 3 = out) (h4 : st.regs 4 = i)
    (hinput : ListAt st.mem a xs)
    (htable : ∀ v ≤ maxLabel, st.mem (b + v) = table v)
    (hsep : a + xs.length ≤ out) (hsepTable : b + maxLabel < out)
    (hroom : out + ys.length < 2 ^ w) :
    ∃ result, Runs w program ω reportLoop st .normal result (24 * ys.length + 4) ∧
      result.regs 0 = a ∧ result.regs 1 = xs.length ∧ result.regs 2 = b ∧
      result.regs 3 = out + ys.length ∧ ListAt result.mem out ys ∧
      (∀ k, k < out ∨ out + ys.length ≤ k → result.mem k = st.mem k) ∧
      result.pos = st.pos := by
  induction htrace generalizing st out with
  | done hi =>
    refine ⟨st, ?_, h0, h1, h2, by simpa using h3, listAt_nil _ _, fun _ _ => rfl, rfl⟩
    apply runs_loop_iff.mpr
    left
    refine ⟨?_, rfl, rfl, rfl⟩
    exact Expr.eval_lt_false (Expr.eval_reg_of_eq h4) (Expr.eval_reg_of_eq h1) hi (by omega)
  | @step i tail hi rest ih =>
    have houtNext : out + 1 < 2 ^ w := by
      simp only [List.length_cons] at hroom
      omega
    let v := xs.getD i 0
    have hv : v ∈ xs := by
      dsimp [v]
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    have hvmax := hlabels v hv
    have hload : st.mem (a + i) = v := by
      rw [hinput i hi]
      exact (List.getD_eq_getElem _ _ hi).symm
    let loaded : State := {st with regs := Function.update st.regs 5 v}
    let stored : State := {loaded with mem := Function.update st.mem out v}
    let jumped : State := {stored with regs := Function.update stored.regs 4 (table v)}
    let advanced : State := {jumped with regs := Function.update jumped.regs 3 (out + 1)}
    have hl2 : loaded.regs 2 = b := by simp [loaded, h2]
    have hs2 : stored.regs 2 = b := hl2
    have hs5 : stored.regs 5 = v := by simp [stored, loaded]
    have hj3 : jumped.regs 3 = out := by simp [jumped, stored, loaded, h3]
    have hreadTable : stored.mem (b + v) = table v := by
      change Function.update st.mem out v (b + v) = table v
      rw [Function.update_of_ne (by omega)]
      exact htable v hvmax
    have hstep : Runs w program ω reportStep st .normal advanced 20 := by
      unfold reportStep
      apply runs_seq_iff.mpr
      right
      refine ⟨loaded, 5, 14, ?_, ?_, rfl⟩
      · exact runs_assign_iff.mpr ⟨v,
          by apply Expr.eval_load_of_eq (by eval_expr); exact hload, rfl, rfl, rfl⟩
      · apply runs_seq_iff.mpr
        right
        refine ⟨stored, 3, 10, ?_, ?_, rfl⟩
        · exact runs_store_iff.mpr ⟨out, v, by eval_expr, by eval_expr, rfl, rfl, rfl⟩
        · apply runs_seq_iff.mpr
          right
          refine ⟨jumped, 5, 4, ?_, ?_, rfl⟩
          · exact runs_assign_iff.mpr ⟨table v,
              by apply Expr.eval_load_of_eq (by eval_expr); exact hreadTable, rfl, rfl, rfl⟩
          · exact runs_assign_iff.mpr ⟨out + 1, by eval_expr, rfl, rfl, rfl⟩
    have ha0 : advanced.regs 0 = a := by simp [advanced, jumped, stored, loaded, h0]
    have ha1 : advanced.regs 1 = xs.length := by simp [advanced, jumped, stored, loaded, h1]
    have ha2 : advanced.regs 2 = b := by simp [advanced, jumped, stored, loaded, h2]
    have ha3 : advanced.regs 3 = out + 1 := by simp [advanced]
    have ha4 : advanced.regs 4 = table (xs.getD i 0) := by simp [advanced, jumped, v]
    have hinput' : ListAt advanced.mem a xs := hinput.update_ge hsep
    have htable' : ∀ x ≤ maxLabel, advanced.mem (b + x) = table x := by
      intro x hx
      change Function.update st.mem out v (b + x) = table x
      rw [Function.update_of_ne (by omega)]
      exact htable x hx
    obtain ⟨result, hrun, hr0, hr1, hr2, hr3, hlist, hframe, hpos⟩ :=
      ih advanced (out + 1) ha0 ha1 ha2 ha3 ha4 hinput' htable'
        (by omega) (by omega) (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hroom)
    refine ⟨result, ?_, hr0, hr1, hr2, ?_, ?_, ?_, hpos⟩
    · apply runs_loop_iff.mpr
      right
      right
      refine ⟨1, advanced, 20, 24 * tail.length + 4, ?_, by decide, hstep, hrun, ?_⟩
      · exact Expr.eval_lt_true (Expr.eval_reg_of_eq h4) (Expr.eval_reg_of_eq h1) hi (by omega)
      · simp only [Expr.size_bin, Expr.size_reg, List.length_cons]
        omega
    · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr3
    · apply listAt_cons.mpr
      refine ⟨?_, hlist⟩
      rw [hframe out (Or.inl (by omega))]
      change Function.update st.mem out v out = xs.getD i 0
      simp [v]
    · intro k hk
      rw [hframe k (by simp only [List.length_cons] at hk; omega)]
      change Function.update st.mem out v k = st.mem k
      exact Function.update_of_ne (by simp only [List.length_cons] at hk; omega) _ _

/-- The loop's output-sensitive bound includes initialization and the returned pointer. -/
theorem reportIndexed_runs {w : Nat} (program : Program) (ω : Nat → Bool)
    (mem : Nat → Nat) (pos a b out maxLabel : Nat) (xs : List Nat)
    (hinput : ListAt mem a xs) (hlabels : ∀ v ∈ xs, v ≤ maxLabel)
    (htable : ∀ v ≤ maxLabel, mem (b + v) = index xs xs.length v)
    (hsep : a + xs.length ≤ out) (hsepTable : b + maxLabel < out)
    (hroom : out + (indexedErase xs).length < 2 ^ w) :
    ∃ result, Runs w program ω reportIndexed (startState [a, xs.length, b, out] mem pos)
      (.returned (out + (indexedErase xs).length)) result (24 * (indexedErase xs).length + 10) ∧
      ListAt result.mem out (indexedErase xs) ∧
      (∀ k, k < out ∨ out + (indexedErase xs).length ≤ k → result.mem k = mem k) ∧
      result.pos = pos := by
  let st := startState [a, xs.length, b, out] mem pos
  let initial : State := {st with regs := Function.update st.regs 4 0}
  have htrace := erase_report (index_valid xs xs.length).nextSpec xs.length 0 (by omega)
  obtain ⟨result, hrun, h0, h1, h2, h3, hlist, hframe, hp⟩ :=
    reportLoop_runs program ω htrace a b maxLabel hlabels initial out
      (by simp [initial, st, startState]) (by simp [initial, st, startState])
      (by simp [initial, st, startState]) (by simp [initial, st, startState])
      (by simp [initial]) hinput htable hsep hsepTable hroom
  refine ⟨result, ?_, hlist, hframe, hp⟩
  unfold reportIndexed
  apply runs_seq_iff.mpr
  right
  refine ⟨initial, 2, 24 * (indexedErase xs).length + 7, ?_, ?_, by omega⟩
  · exact runs_assign_iff.mpr ⟨0, by eval_expr, rfl, rfl, rfl⟩
  · apply runs_seq_iff.mpr
    right
    refine ⟨result, 24 * (indexedErase xs).length + 4, 2, hrun, ?_, by omega⟩
    exact runs_ret_iff.mpr ⟨out + (indexedErase xs).length, Expr.eval_reg_of_eq h3, rfl, rfl, rfl⟩

end BuyAtBulkTight.Execution.LastOccurrence
