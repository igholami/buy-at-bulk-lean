import BuyAtBulkTight.Execution.LastOccurrence
import BuyAtBulkTight.External.WordRAM.Logic

/-!
# A machine-built last-occurrence table

The input walk is stored as an indexed array. A fresh zero-filled table, addressed by
vertex label, receives one one-based position per input occurrence. The procedure below
performs the actual stores and is proved against WordRAM execution. Its cost is at most
`22 * A + 10`, where `A` is the supplied array length. It preserves that array and every
cell outside the table. This explicit-array component does not charge a compact walk as
though its expanded occurrences had already been stored for free.
-/

namespace BuyAtBulkTight.Execution.LastOccurrence

open WordRAM
open scoped WordRAM

def indexStep : Stmt :=
  .assign 4 (.load (.bin .add (.reg 0) (.reg 3))) ;;
  .store (.bin .add (.reg 2) (.reg 4)) (.bin .add (.reg 3) (.const 1))

/-- Arguments: input-array address, input length, and fresh table address. -/
def buildIndex : Stmt :=
  forRange 3 (.const 0) (.reg 1) indexStep ;;
  .ret (.const 0)

@[simp] theorem buildIndex_noRand : buildIndex.NoRand := by
  simp [buildIndex, indexStep, forRange, forUp, Stmt.NoRand]

/-- The table is computed, not supplied as an oracle. Fresh memory supplies its initial
zeros; a non-fresh table can first be initialized by the verified array-fill procedure. -/
theorem buildIndex_runs {w : Nat} (program : Program) (ω : Nat → Bool)
    (mem : Nat → Nat) (pos a b maxLabel : Nat) (xs : List Nat)
    (hinput : ListAt mem a xs) (hlabels : ∀ v ∈ xs, v ≤ maxLabel)
    (hsep : a + xs.length ≤ b) (hroom : b + maxLabel + 1 < 2 ^ w)
    (hzero : ∀ v ≤ maxLabel, mem (b + v) = 0) :
    ∃ st' cost, Runs w program ω buildIndex (startState [a, xs.length, b] mem pos)
        (.returned 0) st' cost ∧
      ListAt st'.mem a xs ∧
      (∀ v ≤ maxLabel, st'.mem (b + v) = index xs xs.length v) ∧
      (∀ k, k < b ∨ b + maxLabel < k → st'.mem k = mem k) ∧
      st'.pos = pos ∧ cost ≤ 22 * xs.length + 10 := by
  let Inv (i : Nat) (st : State) : Prop :=
    st.regs 0 = a ∧ st.regs 1 = xs.length ∧ st.regs 2 = b ∧ st.regs 3 = i ∧
    st.pos = pos ∧ ListAt st.mem a xs ∧
    (∀ v ≤ maxLabel, st.mem (b + v) = index xs i v) ∧
    (∀ k, k < b ∨ b + maxLabel < k → st.mem k = mem k)
  have hloop := Triple.forRange_const (p := program) (r := 3) (lo := .const 0) (hi := .reg 1)
    (body := indexStep) (Inv := Inv)
    (P := fun st => st = startState [a, xs.length, b] mem pos)
    13 0 xs.length (by omega) (by omega : 1 < 2 ^ w) (fun _ => by omega)
    (fun st hst => by
      subst st
      refine ⟨by eval_expr, ?_⟩
      refine ⟨by simp [startState], by simp [startState], by simp [startState], by simp,
        rfl, hinput, ?_, fun _ _ => rfl⟩
      simpa [index, startState] using hzero)
    (fun _ st _ _ hi => hi.2.2.2.1)
    (fun _ st _ _ hi => by
      have h1 : st.regs 1 = xs.length := hi.2.1
      eval_expr)
    (fun i _ hi => by
      intro st ω hInv
      rcases hInv with ⟨h0, h1, h2, h3, hpos, hlist, htable, hframe⟩
      let v := xs.getD i 0
      have hv : v ∈ xs := by
        dsimp [v]
        rw [List.getD_eq_getElem _ _ hi]
        exact List.getElem_mem hi
      have hvmax := hlabels v hv
      have hload : st.mem (a + i) = v := by
        rw [hlist i hi]
        exact (List.getD_eq_getElem _ _ hi).symm
      let loaded : State := {st with regs := Function.update st.regs 4 v}
      let stored : State := {loaded with mem := Function.update st.mem (b + v) (i + 1)}
      refine ⟨.normal, stored, 13, ?_, ?_, le_rfl⟩
      · unfold indexStep
        apply runs_seq_iff.mpr
        right
        refine ⟨loaded, 5, 7, ?_, ?_, rfl⟩
        · exact runs_assign_iff.mpr ⟨v,
            by apply Expr.eval_load_of_eq (by eval_expr); exact hload, rfl, rfl, rfl⟩
        · have hl2 : loaded.regs 2 = b := by simp [loaded, h2]
          have hl3 : loaded.regs 3 = i := by simp [loaded, h3]
          exact runs_store_iff.mpr ⟨b + v, i + 1, by eval_expr, by eval_expr, rfl, rfl, rfl⟩
      · change Inv (i + 1) {stored with regs := Function.update stored.regs 3 (i + 1)} ∧
          stored.regs 3 = i
        constructor
        · refine ⟨by simp [stored, loaded, h0], by simp [stored, loaded, h1],
            by simp [stored, loaded, h2], by simp, hpos, ?_, ?_, ?_⟩
          · exact hlist.update_ge (by omega)
          · intro x hx
            change Function.update st.mem (b + v) (i + 1) (b + x) = index xs (i + 1) x
            rw [index]
            by_cases he : x = v
            · subst x
              simp [v]
            · rw [Function.update_of_ne (by omega), Function.update_of_ne he]
              exact htable x hx
          · intro k hk
            change Function.update st.mem (b + v) (i + 1) k = mem k
            rw [Function.update_of_ne (by omega)]
            exact hframe k hk
        · simp [stored, loaded, h3])
  obtain ⟨outcome, result, cost, hrun, hpost, hcost⟩ :=
    hloop (startState [a, xs.length, b] mem pos) ω rfl
  cases outcome with
  | returned v => exact False.elim hpost
  | normal =>
    rcases hpost with ⟨h0, h1, h2, h3, hp, hl, ht, hf⟩
    refine ⟨result, cost + 3, ?_, hl, ht, hf, hp, ?_⟩
    · unfold buildIndex
      apply runs_seq_iff.mpr
      right
      refine ⟨result, cost, 2, hrun, ?_, rfl⟩
      exact runs_ret_iff.mpr ⟨0, by eval_expr, rfl, rfl, rfl⟩
    · simp only [Nat.sub_zero, Expr.size_reg, Expr.size_const] at hcost
      omega

end BuyAtBulkTight.Execution.LastOccurrence
