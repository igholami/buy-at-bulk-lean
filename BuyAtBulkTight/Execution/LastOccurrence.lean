import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The last-occurrence reporting rule

The rule in Section 10 emits the current label, skips to its final occurrence in the
remaining walk, and continues at that occurrence's successor. `NextSpec` states the
meaning of the queried successor; it does not stipulate any execution cost. This file
proves termination, simplicity, endpoints, ordered support, and actual input-edge
preservation. Machine implementations of the queries and reporter are separate.
-/

namespace BuyAtBulkTight.Execution.LastOccurrence

/-- `next i` is one past the final occurrence of the label at position `i`. -/
def NextSpec (xs : List Nat) (next : Nat → Nat) : Prop :=
  ∀ i < xs.length,
    i < next i ∧ next i ≤ xs.length ∧
    xs.getD (next i - 1) 0 = xs.getD i 0 ∧
    ∀ j, next i ≤ j → j < xs.length → xs.getD j 0 ≠ xs.getD i 0

/-- Finite execution of the reporting rule, recording the emitted labels. -/
inductive Report (xs : List Nat) (next : Nat → Nat) : Nat → List Nat → Prop
  | done {i : Nat} (h : xs.length ≤ i) : Report xs next i []
  | step {i : Nat} {tail : List Nat} (h : i < xs.length)
      (rest : Report xs next (next i) tail) : Report xs next i (xs.getD i 0 :: tail)

/-- A total executable reference function. The fuel is a termination guard, not a
running-time claim. `erase_report` shows the input length always suffices. -/
def erase (xs : List Nat) (next : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, i =>
      if i < xs.length then xs.getD i 0 :: erase xs next fuel (next i) else []

theorem erase_report {xs : List Nat} {next : Nat → Nat} (hs : NextSpec xs next)
    (fuel i : Nat) (hf : xs.length - i ≤ fuel) :
    Report xs next i (erase xs next fuel i) := by
  induction fuel generalizing i with
  | zero => exact .done (by omega)
  | succ fuel ih =>
    by_cases hi : i < xs.length
    · rw [erase, ite_eq_left hi]
      apply Report.step hi
      have hn := (hs i hi).1
      exact ih _ (by omega)
    · rw [erase, ite_eq_right hi]
      exact .done (by omega)

theorem Report.eq_nil_of_ge {xs : List Nat} {next : Nat → Nat} {i : Nat} {out : List Nat}
    (h : Report xs next i out) (hi : xs.length ≤ i) : out = [] := by
  cases h with
  | done => rfl
  | step h _ => omega

theorem Report.head {xs : List Nat} {next : Nat → Nat} {i : Nat} {out : List Nat}
    (h : Report xs next i out) :
    out.head? = if i < xs.length then some (xs.getD i 0) else none := by
  cases h with
  | done hi => simp [Nat.not_lt.mpr hi]
  | step hi _ => simp [hi]

theorem Report.mem {xs : List Nat} {next : Nat → Nat} (hs : NextSpec xs next)
    {i : Nat} {out : List Nat} (h : Report xs next i out) {v : Nat} (hv : v ∈ out) :
    ∃ j, i ≤ j ∧ j < xs.length ∧ v = xs.getD j 0 := by
  induction h with
  | done => simp at hv
  | @step i tail hi rest ih =>
    rcases List.mem_cons.mp hv with he | ht
    · exact ⟨i, le_rfl, hi, he⟩
    · obtain ⟨j, hj, hjn, hvj⟩ := ih ht
      exact ⟨j, by have := (hs i hi).1; omega, hjn, hvj⟩

theorem Report.nodup {xs : List Nat} {next : Nat → Nat} (hs : NextSpec xs next)
    {i : Nat} {out : List Nat} (h : Report xs next i out) : out.Nodup := by
  induction h with
  | done => simp
  | @step i tail hi rest ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih⟩
    intro hv
    obtain ⟨j, hj, hjn, he⟩ := rest.mem hs hv
    exact (hs i hi).2.2.2 j hj hjn he.symm

/-- The output keeps input occurrences in order, so all nonnegative per-occurrence costs
can only decrease. -/
theorem Report.sublist_drop {xs : List Nat} {next : Nat → Nat} (hs : NextSpec xs next)
    {i : Nat} {out : List Nat} (h : Report xs next i out) : List.Sublist out (xs.drop i) := by
  induction h with
  | done => exact List.nil_sublist _
  | @step i tail hi rest ih =>
    rw [List.drop_eq_getElem_cons hi]
    rw [List.getD_eq_getElem _ _ hi]
    apply List.Sublist.cons_cons
    exact ih.trans (List.drop_sublist_drop_left xs (by have := (hs i hi).1; omega))

theorem Report.sublist {xs : List Nat} {next : Nat → Nat} (hs : NextSpec xs next)
    {i : Nat} {out : List Nat} (h : Report xs next i out) : List.Sublist out xs :=
  (h.sublist_drop hs).trans (List.drop_sublist _ _)

theorem Report.length_le {xs : List Nat} {next : Nat → Nat} (hs : NextSpec xs next)
    {i : Nat} {out : List Nat} (h : Report xs next i out) : out.length ≤ xs.length - i := by
  simpa using (h.sublist_drop hs).length_le

theorem Report.last {xs : List Nat} {next : Nat → Nat} (hs : NextSpec xs next)
    {i : Nat} {out : List Nat} (h : Report xs next i out) :
    out.getLast? = if i < xs.length then some (xs.getD (xs.length - 1) 0) else none := by
  induction h with
  | done hi => simp [Nat.not_lt.mpr hi]
  | @step i tail hi rest ih =>
    rw [ite_eq_left hi]
    by_cases hn : next i < xs.length
    · have ht : tail ≠ [] := by
        intro he
        have hh := rest.head
        simp [he, hn] at hh
      rw [List.getLast?_cons_of_ne_nil ht, ih, ite_eq_left hn]
    · have hn' : next i = xs.length := by have := (hs i hi).2.1; omega
      have ht := rest.eq_nil_of_ge (by omega)
      subst tail
      simpa [hn'] using congrArg some (hs i hi).2.2.1.symm

/-- An actual adjacent pair of labels in the input sequence. -/
def EdgeIn (xs : List Nat) (a b : Nat) : Prop :=
  ∃ j, j + 1 < xs.length ∧ xs.getD j 0 = a ∧ xs.getD (j + 1) 0 = b

/-- Every emitted edge is an original input edge. A jump itself is never reported as an
edge: the label before the jump equals the final occurrence's label. -/
theorem Report.edges {xs : List Nat} {next : Nat → Nat} (hs : NextSpec xs next)
    {i : Nat} {out : List Nat} (h : Report xs next i out) : out.IsChain (EdgeIn xs) := by
  induction h with
  | done => exact .nil
  | @step i tail hi rest ih =>
    apply ih.cons
    intro v hv
    rw [rest.head] at hv
    split_ifs at hv with hn
    · have hv' : v = xs.getD (next i) 0 := by simpa using hv.symm
      have hpos := (hs i hi).1
      refine ⟨next i - 1, by omega, (hs i hi).2.2.1, ?_⟩
      simpa [show next i - 1 + 1 = next i by omega] using hv'.symm
    · simp at hv

theorem Report.isChain {xs : List Nat} {next : Nat → Nat} (hs : NextSpec xs next)
    {i : Nat} {out : List Nat} (h : Report xs next i out)
    {R : Nat → Nat → Prop} (hxs : xs.IsChain R) : out.IsChain R := by
  apply (h.edges hs).imp
  intro a b hab
  obtain ⟨j, hj, ha, hb⟩ := hab
  subst a
  subst b
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
  exact List.isChain_iff_getElem.mp hxs j hj

/-- Complete mathematical contract of the literal reporting rule. -/
theorem erase_correct {xs : List Nat} {next : Nat → Nat} (hs : NextSpec xs next) :
    let out := erase xs next xs.length 0
    out.Nodup ∧ List.Sublist out xs ∧ out.IsChain (EdgeIn xs) ∧
      out.head? = xs.head? ∧ out.getLast? = xs.getLast? := by
  let h := erase_report hs xs.length 0 (by omega)
  refine ⟨h.nodup hs, h.sublist hs, h.edges hs, ?_, ?_⟩
  · rw [h.head]
    cases xs <;> simp
  · rw [h.last hs]
    cases xs with
    | nil => simp
    | cons a tail =>
      simp only [List.length_cons, Nat.zero_lt_succ, ite_true]
      rw [List.getLast?_eq_getElem?]
      simp

/-! ## A computable last-occurrence index -/

/-- A partially built table stores a one-based last position for every encountered
label. Unencountered labels may have zero. -/
structure IndexValid (xs : List Nat) (stop : Nat) (table : Nat → Nat) : Prop where
  bound : ∀ v, table v ≤ stop
  hit : ∀ v, 0 < table v → xs.getD (table v - 1) 0 = v
  latest : ∀ i < stop, i < table (xs.getD i 0)

/-- The exact table produced by one left-to-right pass of indexed stores. -/
def index (xs : List Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | i + 1 => Function.update (index xs i) (xs.getD i 0) (i + 1)

theorem IndexValid.step {xs : List Nat} {stop : Nat} {table : Nat → Nat}
    (h : IndexValid xs stop table) :
    IndexValid xs (stop + 1) (Function.update table (xs.getD stop 0) (stop + 1)) := by
  constructor
  · intro v
    by_cases he : v = xs.getD stop 0
    · simp [he]
    · rw [Function.update_of_ne he]
      exact (h.bound v).trans (Nat.le_succ stop)
  · intro v hv
    by_cases he : v = xs.getD stop 0
    · simp [he]
    · simp only [Function.update_of_ne he] at hv ⊢
      exact h.hit v hv
  · intro i hi
    by_cases he : xs.getD i 0 = xs.getD stop 0
    · rw [he]
      simpa only [Function.update_self] using hi
    · rw [Function.update_of_ne he]
      have hi' : i < stop := by
        by_contra hn
        have : i = stop := by omega
        subst i
        exact he rfl
      exact h.latest i hi'

theorem index_valid (xs : List Nat) (stop : Nat) : IndexValid xs stop (index xs stop) := by
  induction stop with
  | zero =>
    exact ⟨fun _ => le_rfl, fun _ h => by simp [index] at h, fun _ h => by omega⟩
  | succ stop ih => exact ih.step

theorem IndexValid.nextSpec {xs : List Nat} {table : Nat → Nat}
    (h : IndexValid xs xs.length table) : NextSpec xs (fun i => table (xs.getD i 0)) := by
  intro i hi
  have hpos := h.latest i hi
  refine ⟨hpos, h.bound _, h.hit _ (by omega), ?_⟩
  intro j hj hjn he
  change table (xs.getD i 0) ≤ j at hj
  have hh := h.latest j hjn
  rw [he] at hh
  omega

/-- The reporting rule with its own constructed index needs no last-occurrence oracle. -/
def indexedErase (xs : List Nat) : List Nat :=
  erase xs (fun i => index xs xs.length (xs.getD i 0)) xs.length 0

theorem indexedErase_correct (xs : List Nat) :
    (indexedErase xs).Nodup ∧ List.Sublist (indexedErase xs) xs ∧
      (indexedErase xs).IsChain (EdgeIn xs) ∧
      (indexedErase xs).head? = xs.head? ∧ (indexedErase xs).getLast? = xs.getLast? :=
  erase_correct (index_valid xs xs.length).nextSpec

end BuyAtBulkTight.Execution.LastOccurrence
