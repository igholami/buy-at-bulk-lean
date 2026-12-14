import BuyAtBulkTight.Execution.PersistentSequences
import BuyAtBulkTight.External.WordRAM.Logic

/-!
# Executed reporting of immutable sequence DAGs

`report` is one fixed deterministic WordRAM procedure. It follows stored child pointers,
emits one label at every leaf, and never enumerates unrelated roots. The proof is against
`WordRAM.exec`, through `Runs`, and gives the exact cost `39 * Q - 25` for `Q` emitted
labels. It also proves that every heap cell and every cell outside the output is unchanged.

This is an expansion kernel, not a claim that a walk is already simple. Last-occurrence
cycle erasure and the construction of dynamic-tree witnesses are separate obligations.
-/

namespace BuyAtBulkTight.Execution.PersistentSequence

open WordRAM
open scoped WordRAM

/-- Arguments are a saved root and the first free output address. Procedure index `self`
is fixed at linking time. Each recursive call has two arguments and a constant frame. -/
def report (self : Nat) : Stmt :=
  .cond (.load (.reg 0))
    (.assign 2 (.load (.bin .add (.reg 0) (.const 1))) ;;
     .assign 3 (.load (.bin .add (.reg 0) (.const 2))) ;;
     .call 4 self [.reg 2, .reg 1] ;;
     .call 5 self [.reg 3, .reg 4] ;;
     .ret (.reg 5))
    (.store (.reg 1) (.load (.bin .add (.reg 0) (.const 1))) ;;
     .ret (.bin .add (.reg 1) (.const 1)))

@[simp] theorem report_noRand (self : Nat) : (report self).NoRand := by
  simp [report, Stmt.NoRand]

/-- The three stores for a node, returning the new heap frontier. The caller retains the
old frontier as the root. -/
def allocate : Stmt :=
  .store (.reg 0) (.reg 1) ;;
  .store (.bin .add (.reg 0) (.const 1)) (.reg 2) ;;
  .store (.bin .add (.reg 0) (.const 2)) (.reg 3) ;;
  .ret (.bin .add (.reg 0) (.const 3))

@[simp] theorem allocate_noRand : allocate.NoRand := by simp [allocate, Stmt.NoRand]

/-- Allocation performs exactly twenty primitive WordRAM operations, including expression
evaluation, sequencing, and the return. -/
theorem allocate_runs {w : Nat} (program : Program) (ω : Nat → Bool)
    (mem : Nat → Nat) (pos p tag a b : Nat) (hroom : p + 3 < 2 ^ w)
    (_htag : tag < 2 ^ w) (_ha : a < 2 ^ w) (_hb : b < 2 ^ w) :
    Runs w program ω allocate (startState [p, tag, a, b] mem pos)
      (.returned (p + 3))
      { mem := putNode mem p tag a b,
        regs := (startState [p, tag, a, b] mem pos).regs, pos := pos } 20 := by
  let st₀ := startState [p, tag, a, b] mem pos
  let st₁ : State := {st₀ with mem := Function.update mem p tag}
  let st₂ : State := {st₁ with mem := Function.update st₁.mem (p + 1) a}
  let st₃ : State := {st₂ with mem := Function.update st₂.mem (p + 2) b}
  unfold allocate
  apply runs_seq_iff.mpr
  right
  refine ⟨st₁, 3, 16, ?_, ?_, rfl⟩
  · exact runs_store_iff.mpr ⟨p, tag, by eval_expr, by eval_expr, rfl, rfl, rfl⟩
  · apply runs_seq_iff.mpr
    right
    refine ⟨st₂, 5, 10, ?_, ?_, rfl⟩
    · exact runs_store_iff.mpr ⟨p + 1, a, by eval_expr, by eval_expr, rfl, rfl, rfl⟩
    · apply runs_seq_iff.mpr
      right
      refine ⟨st₃, 5, 4, ?_, ?_, rfl⟩
      · exact runs_store_iff.mpr ⟨p + 2, b, by eval_expr, by eval_expr, rfl, rfl, rfl⟩
      · exact runs_ret_iff.mpr ⟨p + 3, by eval_expr, rfl, rfl, rfl⟩

/-- Actual execution expands exactly the represented sequence. The cost equality counts
instructions in `WordRAM.exec`; no cost oracle or externally supplied counter occurs. -/
theorem report_runs {w : Nat} {program : Program} {self : Nat}
    (hself : program.procs[self]? = some (report self))
    {mem : Nat → Nat} {limit root out pos : Nat} {xs : List Nat}
    (hspells : Spells mem limit root xs) (hheap : limit ≤ out)
    (hroom : out + xs.length < 2 ^ w) (hlabels : ∀ v ∈ xs, v < 2 ^ w)
    (ω : Nat → Bool) :
    ∃ st' c, Runs w program ω (report self) (startState [root, out] mem pos)
      (.returned (out + xs.length)) st' c ∧
      ListAt st'.mem out xs ∧
      (∀ k, k < out ∨ out + xs.length ≤ k → st'.mem k = mem k) ∧
      st'.pos = pos ∧ c + 25 = 39 * xs.length := by
  induction root using Nat.strong_induction_on generalizing mem limit xs out pos with
  | h root ih =>
    cases hspells with
    | @leaf root v hroot htag hvalue =>
      have hval := hlabels v (by simp)
      let st := startState [root, out] mem pos
      let final : State := {st with mem := Function.update mem out v}
      refine ⟨final, 14, ?_, ?_, ?_, rfl, by simp⟩
      · apply runs_cond_iff.mpr
        refine ⟨0, 11, ?_, ?_, rfl⟩
        · change (Expr.load (.reg 0)).eval w st = some 0
          exact Expr.eval_load_of_eq (by simp [Expr.eval, st, startState]) htag
        · simp only [ite_true]
          apply runs_seq_iff.mpr
          right
          refine ⟨final, 6, 4, ?_, ?_, rfl⟩
          · exact runs_store_iff.mpr ⟨out, v, by eval_expr,
              by apply Expr.eval_load_of_eq (by eval_expr); exact hvalue, rfl, rfl, rfl⟩
          · exact runs_ret_iff.mpr ⟨out + 1, by eval_expr, rfl, rfl, rfl⟩
      · apply listAt_singleton.mpr
        simp [final]
      · intro k hk
        exact Function.update_of_ne (by simp only [List.length_singleton] at hk; omega) _ _
    | @join root l r left right hroot htag hleft hright hle hre hl hr =>
      have hlen : (left ++ right).length = left.length + right.length := List.length_append
      have hlabelsL : ∀ v ∈ left, v < 2 ^ w := fun v hv => hlabels v (by simp [hv])
      have hlabelsR : ∀ v ∈ right, v < 2 ^ w := fun v hv => hlabels v (by simp [hv])
      obtain ⟨resultL, costL, runL, listL, frameL, posL, countL⟩ :=
        ih l hle (pos := pos) hl hheap
          (by simp only [List.length_append] at hroom; omega) hlabelsL
      have hr' : Spells resultL.mem limit r right :=
        hr.congr fun k hk => frameL k (Or.inl (by omega))
      obtain ⟨resultR, costR, runR, listR, frameR, posR, countR⟩ :=
        ih r hre hr' (out := out + left.length) (pos := resultL.pos)
          (by omega) (by simpa [List.length_append, Nat.add_assoc] using hroom) hlabelsR
      let st := startState [root, out] mem pos
      let loadedL : State := {st with regs := Function.update st.regs 2 l}
      let loadedR : State := {loadedL with regs := Function.update loadedL.regs 3 r}
      have loadedL_root : loadedL.regs 0 = root := by simp [loadedL, st, startState]
      let afterL : State := {resultL with regs := Function.update loadedR.regs 4 (out + left.length)}
      let afterR : State :=
        {resultR with regs := Function.update afterL.regs 5 (out + left.length + right.length)}
      have callL : Runs w program ω (.call 4 self [.reg 2, .reg 1]) loadedR .normal
          afterL (costL + 3) := by
        apply runs_call_iff.mpr
        refine ⟨[l, out], report self, .returned (out + left.length), resultL,
          costL, ?_, hself, ?_, rfl, rfl, by simp; omega⟩
        · simp [evalArgs, Expr.eval, loadedR, loadedL, st, startState]
        · exact runL
      have callR : Runs w program ω (.call 5 self [.reg 3, .reg 4]) afterL .normal
          afterR (costR + 3) := by
        apply runs_call_iff.mpr
        refine ⟨[r, out + left.length], report self,
          .returned (out + left.length + right.length), resultR,
          costR, ?_, hself, ?_, rfl, rfl, by simp; omega⟩
        · simp [evalArgs, Expr.eval, afterL, loadedR, loadedL]
        · exact runR
      refine ⟨afterR, costL + costR + 25, ?_, ?_, ?_, ?_, ?_⟩
      · apply runs_cond_iff.mpr
        refine ⟨1, costL + costR + 22, ?_, ?_, by simp; omega⟩
        · exact Expr.eval_load_of_eq (by simp [Expr.eval, startState]) htag
        · simp only [show ¬ (1 : Nat) = 0 by decide, ite_false]
          apply runs_seq_iff.mpr
          right
          refine ⟨loadedL, 5, costL + costR + 16, ?_, ?_, by omega⟩
          · exact runs_assign_iff.mpr ⟨l,
              by apply Expr.eval_load_of_eq (by eval_expr); exact hleft, rfl, rfl, rfl⟩
          · apply runs_seq_iff.mpr
            right
            refine ⟨loadedR, 5, costL + costR + 10, ?_, ?_, by omega⟩
            · exact runs_assign_iff.mpr ⟨r,
                by apply Expr.eval_load_of_eq (by eval_expr); exact hright, rfl, rfl, rfl⟩
            · apply runs_seq_iff.mpr
              right
              refine ⟨afterL, costL + 3, costR + 6, callL, ?_, by omega⟩
              apply runs_seq_iff.mpr
              right
              refine ⟨afterR, costR + 3, 2, callR, ?_, by omega⟩
              apply runs_ret_iff.mpr
              refine ⟨out + left.length + right.length, ?_, ?_, rfl, rfl⟩
              · simp [Expr.eval, afterR]
              · simp [List.length_append, Nat.add_assoc]
      · apply listAt_append.mpr
        refine ⟨?_, listR⟩
        exact listL.congr fun k hk hk' => frameR k (Or.inl hk')
      · intro k hk
        change resultR.mem k = mem k
        rw [frameR k (by simp only [List.length_append] at hk; omega),
          frameL k (by simp only [List.length_append] at hk; omega)]
      · exact posR.trans posL
      · simp only [List.length_append]
        omega

/-- A concrete closed program containing both kernels. -/
def sequenceProgram : Program := ⟨[report 0, allocate]⟩

theorem sequenceProgram_deterministic : sequenceProgram.IsDeterministic := by
  simp [sequenceProgram, Program.IsDeterministic]

/-- The heap and all labels fit in logarithmically many bits. The chosen size is an
explicit bound in the actual output address, output length, and largest allowed label. -/
def reportingWordSize (out count maxLabel : Nat) : Nat :=
  Nat.log 2 (out + count + maxLabel + 4) + 1

theorem report_logarithmic_words {mem : Nat → Nat} {limit root out maxLabel : Nat}
    {xs : List Nat} (hspells : Spells mem limit root xs) (hheap : limit ≤ out)
    (hlabels : ∀ v ∈ xs, v ≤ maxLabel) (pos : Nat) (ω : Nat → Bool) :
    ∃ st' c,
      Runs (reportingWordSize out xs.length maxLabel) sequenceProgram ω (report 0)
        (startState [root, out] mem pos) (.returned (out + xs.length)) st' c ∧
      ListAt st'.mem out xs ∧
      (∀ k, k < out ∨ out + xs.length ≤ k → st'.mem k = mem k) ∧
      st'.pos = pos ∧ c + 25 = 39 * xs.length := by
  have hb := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : Nat))
    (out + xs.length + maxLabel + 4)
  apply report_runs (by simp [sequenceProgram]) hspells hheap
  · simpa [reportingWordSize] using (show out + xs.length <
        2 ^ (Nat.log 2 (out + xs.length + maxLabel + 4) + 1) by omega)
  · intro v hv
    have := hlabels v hv
    simpa [reportingWordSize] using (show v <
        2 ^ (Nat.log 2 (out + xs.length + maxLabel + 4) + 1) by omega)

end BuyAtBulkTight.Execution.PersistentSequence
