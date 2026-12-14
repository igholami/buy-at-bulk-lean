import BuyAtBulkTight.External.WordRAM.Std.Array

/-! A five-row table writer with an exact minimum accumulator.  The callback
contract records actual memory writes.  The event-specific module discharges
that contract using its denominator-and-drop computation. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def eventTableMinimum (mass : ℕ) (denominators : Fin 5 → ℕ) (i : ℕ) : ℕ :=
  ((List.ofFn denominators).take i).foldl min mass

@[simp] theorem eventTableMinimum_zero (mass : ℕ) (denominators : Fin 5 → ℕ) :
    eventTableMinimum mass denominators 0 = mass := rfl

theorem eventTableMinimum_succ (mass : ℕ) (denominators : Fin 5 → ℕ)
    (i : ℕ) (index : i < 5) :
    eventTableMinimum mass denominators (i + 1) =
      min (eventTableMinimum mass denominators i) (denominators ⟨i, index⟩) := by
  unfold eventTableMinimum
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using index)]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_ofFn]

private theorem fold_min_le (xs : List ℕ) (initial : ℕ) : xs.foldl min initial ≤ initial := by
  induction xs generalizing initial with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih (min initial x)).trans (min_le_left _ _)

theorem eventTableMinimum_le (mass : ℕ) (denominators : Fin 5 → ℕ) (i : ℕ) :
    eventTableMinimum mass denominators i ≤ mass := fold_min_le _ _

def eventTableStepSpec (w n code : ℕ) (denominators decrements : Fin 5 → ℕ) :
    Spec (Fin 5 × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (s, current, oldn, oldq, oldd) args => ⨆ (pn : ℕ) (pq : ℕ) (pd : ℕ),
    ⌜args = [n, code, 6 ^ s.val, s.val, current, pn, pq, pd] ∧ current < 2 ^ w⌝ *
      (pn ↦ oldn) * (pq ↦ oldq) * (pd ↦ oldd)
  post := fun (s, current, _, _, _) args value => ⨆ (pn : ℕ) (pq : ℕ) (pd : ℕ),
    ⌜args = [n, code, 6 ^ s.val, s.val, current, pn, pq, pd] ∧
      value = min current (denominators s)⌝ *
      (pn ↦ 2 ^ 42 * n) * (pq ↦ denominators s) * (pd ↦ decrements s)

wram_def writeEventTable (writer : ℕ) (n, code, pn, pq, pd) {
  smallest := 4398046511104 * n
  offset := 1
  for i in 0 .. 5 {
    smallest := writer(n, code, offset, i, smallest, pn + i, pq + i, pd + i)
    offset := offset * 6
  }
  return smallest
}

def writeEventTableSpec (w n code : ℕ) (denominators decrements : Fin 5 → ℕ) :
    Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (oldn, oldq, oldd) args => ⨆ (pn : ℕ) (pq : ℕ) (pd : ℕ),
    ⌜args = [n, code, pn, pq, pd] ∧ oldn.length = 5 ∧ oldq.length = 5 ∧ oldd.length = 5 ∧
      8192 < 2 ^ w ∧ 2 ^ 42 < 2 ^ w ∧ 2 ^ 42 * n < 2 ^ w⌝ *
      Assn.list pn oldn * Assn.list pq oldq * Assn.list pd oldd
  post := fun _ args value => ⨆ (pn : ℕ) (pq : ℕ) (pd : ℕ),
    ⌜args = [n, code, pn, pq, pd] ∧ value = eventTableMinimum (2 ^ 42 * n) denominators 5⌝ *
      Assn.list pn (List.replicate 5 (2 ^ 42 * n)) *
      Assn.list pq (List.ofFn denominators) * Assn.list pd (List.ofFn decrements)

theorem writeEventTable_meets {w b n code : ℕ} {denominators decrements : Fin 5 → ℕ}
    {p : Program} {f writer : ℕ}
    (placed : p.procs[f]? = some (writeEventTable writer))
    (writerCorrect : Meets w p writer
      ((eventTableStepSpec w n code denominators decrements).withCost fun _ _ => 12 * b + 1080)) :
    Meets w p f ((writeEventTableSpec w n code denominators decrements).withCost fun _ _ => 60 * b + 5900) := by
  sep_enter ⟨oldn, oldq, oldd⟩
  have nLength : oldn.length = 5 := h
  have qLength : oldq.length = 5 := h_1
  have dLength : oldd.length = 5 := h_2
  have largeWord : 8192 < 2 ^ w := h_3
  have scaleWord : 2 ^ 42 < 2 ^ w := h_4
  have massWord : 2 ^ 42 * n < 2 ^ w := h_5
  clear h h_1 h_2 h_3 h_4 h_5 placed
  sep_run
  sep_for fun i => ⟨[n, code, pn, pq, pd, eventTableMinimum (2 ^ 42 * n) denominators i, 6 ^ i, i],
    i ≤ 5, (5 - i) * (1150 + 12 * b) + 50,
    [Assn.list pn ((List.replicate 5 (2 ^ 42 * n)).take i ++ oldn.drop i),
      Assn.list pq ((List.ofFn denominators).take i ++ oldq.drop i),
      Assn.list pd ((List.ofFn decrements).take i ++ oldd.drop i)]⟩
  · have nextOffset : (6 : ℕ) ^ i * 6 < 2 ^ w := by
      have limit := Nat.pow_le_pow_right (by decide : 0 < (6 : ℕ)) (show i + 1 ≤ 5 by omega)
      rw [pow_succ] at limit
      norm_num at limit
      omega
    have next := eventTableMinimum_succ (2 ^ 42 * n) denominators i hhi
    have baseBound := (eventTableMinimum_le (2 ^ 42 * n) denominators i).trans_lt massWord
    let bn := (List.replicate 5 (2 ^ 42 * n)).take i ++ oldn.drop i
    let bq := (List.ofFn denominators).take i ++ oldq.drop i
    let bd := (List.ofFn decrements).take i ++ oldd.drop i
    have nb : i < bn.length := by simp only [bn, List.length_append, List.length_take, List.length_replicate,
      List.length_drop, nLength]; omega
    have qb : i < bq.length := by simp only [bq, List.length_append, List.length_take, List.length_ofFn,
      List.length_drop, qLength]; omega
    have db : i < bd.length := by simp only [bd, List.length_append, List.length_take, List.length_ofFn,
      List.length_drop, dLength]; omega
    have updateN : bn.set i (2 ^ 42 * n) =
        (List.replicate 5 (2 ^ 42 * n)).take (i + 1) ++ oldn.drop (i + 1) :=
      Std.set_take_append_drop (by simpa using hhi) (by simp [nLength])
        (by simp only [List.getElem_replicate])
    have updateQ : bq.set i (denominators ⟨i, hhi⟩) =
        (List.ofFn denominators).take (i + 1) ++ oldq.drop (i + 1) :=
      Std.set_take_append_drop (by simpa using hhi) (by simp [qLength])
        (by simp only [List.getElem_ofFn])
    have updateD : bd.set i (decrements ⟨i, hhi⟩) =
        (List.ofFn decrements).take (i + 1) ++ oldd.drop (i + 1) :=
      Std.set_take_append_drop (by simpa using hhi) (by simp [dLength])
        (by simp only [List.getElem_ofFn])
    have credits : (5 - i) * (1150 + 12 * b) =
        (5 - (i + 1)) * (1150 + 12 * b) + (1150 + 12 * b) := by
      rw [show 5 - i = (5 - (i + 1)) + 1 by omega, Nat.add_mul, one_mul]
    have creditsInt : ((5 - i : ℕ) : ℤ) * (1150 + 12 * (b : ℤ)) =
        ((5 - (i + 1) : ℕ) : ℤ) * (1150 + 12 * (b : ℤ)) + (1150 + 12 * (b : ℤ)) := by
      exact_mod_cast credits
    sep_apply Assn.list_eq_mid (a := pn) nb
    sep_apply Assn.list_eq_mid (a := pq) qb
    sep_apply Assn.list_eq_mid (a := pd) db
    sep_step from ((⟨i, hhi⟩ : Fin 5), eventTableMinimum (2 ^ 42 * n) denominators i, bn[i], bq[i], bd[i])
    sep_apply (Assn.list_set_eq_mid (a := pn) nb (2 ^ 42 * n)).symm
    sep_apply (Assn.list_set_eq_mid (a := pq) qb (denominators ⟨i, hhi⟩)).symm
    sep_apply (Assn.list_set_eq_mid (a := pd) db (decrements ⟨i, hhi⟩)).symm
    simp only [updateN, updateQ, updateD]
    sep_run
  · sep_run

theorem writeEventTable_noRand (writer : ℕ) : (writeEventTable writer).NoRand := by
  simp [writeEventTable, Stmt.NoRand, forRange, forUp]

#print axioms writeEventTable_meets
#print axioms writeEventTable_noRand

end BuyAtBulkTight.WordRam
