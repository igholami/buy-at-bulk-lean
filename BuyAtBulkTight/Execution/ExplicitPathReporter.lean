import BuyAtBulkTight.Execution.LastOccurrenceMachine
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# A closed deterministic explicit-walk reporter

This program first builds its occurrence index, then runs the literal last-occurrence
rule. Both calls are linked to the concrete instructions proved in the preceding files.
It reports an explicit simple path in at most `22 * A + 24 * Q + 33` WordRAM operations,
for an input array with `A` labels and an output with `Q` labels. All input vertices and
edges are preserved semantically, and the input array is unchanged physically.

This is a complete explicit-array component. Section 10's compact forest/interval
preprocessing must still be connected to avoid first expanding every request walk.
-/

namespace BuyAtBulkTight.Execution.LastOccurrence

open WordRAM
open scoped WordRAM

def eraseEntry : Stmt :=
  .call 4 1 [.reg 0, .reg 1, .reg 2] ;;
  .call 5 2 [.reg 0, .reg 1, .reg 2, .reg 3] ;;
  .ret (.reg 5)

def explicitEraseProgram : Program := ⟨[eraseEntry, buildIndex, reportIndexed]⟩

theorem explicitEraseProgram_deterministic : explicitEraseProgram.IsDeterministic := by
  simp [explicitEraseProgram, Program.IsDeterministic, eraseEntry, Stmt.NoRand]

/-- Closed execution: the table is constructed by procedure 1 and consumed by procedure 2.
There is no assumed query procedure, decomposition procedure, or cost oracle. -/
theorem explicitErase_runs {w : Nat} (ω : Nat → Bool)
    (mem : Nat → Nat) (pos a b out maxLabel : Nat) (xs : List Nat)
    (hinput : ListAt mem a xs) (hlabels : ∀ v ∈ xs, v ≤ maxLabel)
    (hsep : a + xs.length ≤ b) (hsepTable : b + maxLabel < out)
    (hroom : out + (indexedErase xs).length < 2 ^ w)
    (hzero : ∀ v ≤ maxLabel, mem (b + v) = 0) :
    ∃ result cost,
      Runs w explicitEraseProgram ω eraseEntry (startState [a, xs.length, b, out] mem pos)
        (.returned (out + (indexedErase xs).length)) result cost ∧
      ListAt result.mem out (indexedErase xs) ∧ ListAt result.mem a xs ∧
      (∀ v ≤ maxLabel, result.mem (b + v) = index xs xs.length v) ∧
      (∀ k, (k < b ∨ b + maxLabel < k) →
        (k < out ∨ out + (indexedErase xs).length ≤ k) → result.mem k = mem k) ∧
      result.pos = pos ∧ cost ≤ 22 * xs.length + 24 * (indexedErase xs).length + 33 := by
  obtain ⟨built, buildCost, buildRun, inputBuilt, tableBuilt, frameBuilt, posBuilt, countBuilt⟩ :=
    buildIndex_runs (w := w) explicitEraseProgram ω mem pos a b maxLabel xs hinput hlabels hsep
      (by omega) hzero
  obtain ⟨reported, reportRun, listReported, frameReported, posReported⟩ :=
    reportIndexed_runs (w := w) explicitEraseProgram ω built.mem built.pos a b out maxLabel xs
      inputBuilt hlabels tableBuilt (by omega) hsepTable hroom
  let initial := startState [a, xs.length, b, out] mem pos
  let afterIndex : State := {built with regs := Function.update initial.regs 4 0}
  let afterReport : State :=
    {reported with regs := Function.update afterIndex.regs 5 (out + (indexedErase xs).length)}
  have callIndex : Runs w explicitEraseProgram ω (.call 4 1 [.reg 0, .reg 1, .reg 2])
      initial .normal afterIndex (buildCost + 4) := by
    apply runs_call_iff.mpr
    refine ⟨[a, xs.length, b], buildIndex, .returned 0, built, buildCost, ?_,
      by simp [explicitEraseProgram], buildRun, rfl, rfl, by simp; omega⟩
    simp [evalArgs, Expr.eval, initial, startState]
  have callReport : Runs w explicitEraseProgram ω (.call 5 2 [.reg 0, .reg 1, .reg 2, .reg 3])
      afterIndex .normal afterReport (24 * (indexedErase xs).length + 15) := by
    apply runs_call_iff.mpr
    refine ⟨[a, xs.length, b, out], reportIndexed, .returned (out + (indexedErase xs).length),
      reported, 24 * (indexedErase xs).length + 10, ?_,
      by simp [explicitEraseProgram], reportRun, rfl, rfl, by simp; omega⟩
    simp [evalArgs, Expr.eval, afterIndex, initial, startState]
  refine ⟨afterReport, buildCost + 24 * (indexedErase xs).length + 23, ?_, listReported,
    ?_, ?_, ?_, posReported.trans posBuilt, by omega⟩
  · unfold eraseEntry
    apply runs_seq_iff.mpr
    right
    refine ⟨afterIndex, buildCost + 4, 24 * (indexedErase xs).length + 18,
      callIndex, ?_, by omega⟩
    apply runs_seq_iff.mpr
    right
    refine ⟨afterReport, 24 * (indexedErase xs).length + 15, 2, callReport, ?_, by omega⟩
    exact runs_ret_iff.mpr ⟨out + (indexedErase xs).length,
      by simp [Expr.eval, afterReport], rfl, rfl, rfl⟩
  · exact inputBuilt.congr fun k hk hk' => frameReported k (Or.inl (by omega))
  · intro v hv
    change reported.mem (b + v) = _
    rw [frameReported (b + v) (Or.inl (by omega))]
    exact tableBuilt v hv
  · intro k hkTable hkOut
    change reported.mem k = mem k
    rw [frameReported k hkOut, frameBuilt k hkTable]

/-- Explicit logarithmic word size for every address and value used by the closed program. -/
def explicitWordSize (out inputLength maxLabel : Nat) : Nat :=
  Nat.log 2 (out + inputLength + maxLabel + 4) + 1

theorem explicitErase_logarithmic_words (ω : Nat → Bool)
    (mem : Nat → Nat) (pos a b out maxLabel : Nat) (xs : List Nat)
    (hinput : ListAt mem a xs) (hlabels : ∀ v ∈ xs, v ≤ maxLabel)
    (hsep : a + xs.length ≤ b) (hsepTable : b + maxLabel < out)
    (hzero : ∀ v ≤ maxLabel, mem (b + v) = 0) :
    ∃ result cost,
      Runs (explicitWordSize out xs.length maxLabel) explicitEraseProgram ω eraseEntry
        (startState [a, xs.length, b, out] mem pos)
        (.returned (out + (indexedErase xs).length)) result cost ∧
      ListAt result.mem out (indexedErase xs) ∧ ListAt result.mem a xs ∧
      (∀ v ≤ maxLabel, result.mem (b + v) = index xs xs.length v) ∧
      (∀ k, (k < b ∨ b + maxLabel < k) →
        (k < out ∨ out + (indexedErase xs).length ≤ k) → result.mem k = mem k) ∧
      result.pos = pos ∧ cost ≤ 22 * xs.length + 24 * (indexedErase xs).length + 33 := by
  apply explicitErase_runs ω mem pos a b out maxLabel xs hinput hlabels hsep hsepTable
    (hzero := hzero)
  have hn := (indexedErase_correct xs).2.1.length_le
  have hb := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : Nat))
    (out + xs.length + maxLabel + 4)
  unfold explicitWordSize
  omega

/-! ## Original graph semantics of the output -/

theorem indexedErase_chain {xs : List Nat} {R : Nat → Nat → Prop}
    (hxs : xs.IsChain R) : (indexedErase xs).IsChain R :=
  (erase_report (index_valid xs xs.length).nextSpec xs.length 0 (by omega)).isChain
    (index_valid xs xs.length).nextSpec hxs

theorem indexedErase_nonempty {xs : List Nat} (hne : xs ≠ []) : indexedErase xs ≠ [] := by
  intro he
  have hh := (indexedErase_correct xs).2.2.2.1
  rw [he] at hh
  cases xs <;> simp_all

theorem indexedErase_head {xs : List Nat} (hne : xs ≠ []) :
    (indexedErase xs).head (indexedErase_nonempty hne) = xs.head hne := by
  apply Option.some.inj
  rw [← List.head?_eq_some_head, ← List.head?_eq_some_head]
  exact (indexedErase_correct xs).2.2.2.1

theorem indexedErase_last {xs : List Nat} (hne : xs ≠ []) :
    (indexedErase xs).getLast (indexedErase_nonempty hne) = xs.getLast hne := by
  apply Option.some.inj
  rw [← List.getLast?_eq_some_getLast, ← List.getLast?_eq_some_getLast]
  exact (indexedErase_correct xs).2.2.2.2

/-- Equal-label dummy steps, used by the paper's expanded forest, disappear as well. -/
theorem indexedErase_chain_of_eq_or {G : SimpleGraph Nat} {xs : List Nat}
    (hxs : xs.IsChain (fun x y => x = y ∨ G.Adj x y)) :
    (indexedErase xs).IsChain G.Adj := by
  have hc := indexedErase_chain hxs
  apply List.isChain_iff_getElem.mpr
  intro i hi
  rcases List.isChain_iff_getElem.mp hc i hi with he | he
  · have := (indexedErase_correct xs).1.getElem_inj_iff.mp he
    omega
  · exact he

theorem indexedErase_sum_le {M : Type*} [AddMonoid M] [Preorder M]
    [AddLeftMono M] [AddRightMono M] (xs : List Nat) (cost : Nat → M)
    (hnonneg : ∀ v ∈ xs, 0 ≤ cost v) :
    ((indexedErase xs).map cost).sum ≤ (xs.map cost).sum := by
  apply ((indexedErase_correct xs).2.1.map cost).sum_le_sum
  intro x hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  exact hnonneg v hv

/-- A nonempty graph walk is reported as a genuine `SimpleGraph.Walk.IsPath`, with
exactly the sequence written by the closed machine program as its support. -/
def reportedPath {G : SimpleGraph Nat} {xs : List Nat} (hne : xs ≠ [])
    (hxs : xs.IsChain G.Adj) :
    G.Walk ((indexedErase xs).head (indexedErase_nonempty hne))
      ((indexedErase xs).getLast (indexedErase_nonempty hne)) :=
  .ofSupport (indexedErase xs) (indexedErase_nonempty hne) (indexedErase_chain hxs)

theorem reportedPath_support {G : SimpleGraph Nat} {xs : List Nat} (hne : xs ≠ [])
    (hxs : xs.IsChain G.Adj) : (reportedPath hne hxs).support = indexedErase xs :=
  SimpleGraph.Walk.support_ofSupport _ _

theorem reportedPath_isPath {G : SimpleGraph Nat} {xs : List Nat} (hne : xs ≠ [])
    (hxs : xs.IsChain G.Adj) : (reportedPath hne hxs).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, reportedPath_support]
  exact (indexedErase_correct xs).1

theorem reportedPath_support_sublist {G : SimpleGraph Nat} {xs : List Nat} (hne : xs ≠ [])
    (hxs : xs.IsChain G.Adj) : List.Sublist (reportedPath hne hxs).support xs := by
  rw [reportedPath_support]
  exact (indexedErase_correct xs).2.1

/-- The same reported path with the original input endpoints in its type. -/
def originalReportedPath {G : SimpleGraph Nat} {xs : List Nat} (hne : xs ≠ [])
    (hxs : xs.IsChain G.Adj) : G.Walk (xs.head hne) (xs.getLast hne) :=
  (reportedPath hne hxs).copy (indexedErase_head hne) (indexedErase_last hne)

theorem originalReportedPath_support {G : SimpleGraph Nat} {xs : List Nat} (hne : xs ≠ [])
    (hxs : xs.IsChain G.Adj) : (originalReportedPath hne hxs).support = indexedErase xs := by
  simp [originalReportedPath, reportedPath_support]

theorem originalReportedPath_isPath {G : SimpleGraph Nat} {xs : List Nat} (hne : xs ≠ [])
    (hxs : xs.IsChain G.Adj) : (originalReportedPath hne hxs).IsPath := by
  simpa [originalReportedPath] using reportedPath_isPath hne hxs

end BuyAtBulkTight.Execution.LastOccurrence
