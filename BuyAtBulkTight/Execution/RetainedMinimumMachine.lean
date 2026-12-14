import BuyAtBulkTight.Execution.OrderedMassMachine

/-!
# A linear executed cheapest retained-record selection

The actual retained-ID array is scanned once. Every comparison reads the buying
value of the corresponding original record. The returned value is an original
record ID, and its minimum property is proved over the same input ID list.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open WordRAM WordRAM.Sep

wram_def minimumRetainedID (values, indices, count) {
  best := 0
  minimum := mem[values + mem[indices]]
  i := 1
  while i < count {
    if mem[values + mem[indices + i]] < minimum {
      minimum := mem[values + mem[indices + i]]
      best := i
    }
    i := i + 1
  }
  return mem[indices + best]
}

def minimumRetainedSpec (w : Nat) : Spec (List Nat × List Nat) where
  pre := fun (values, ids) args => ⨆ (p : Nat) (indices : Nat),
    ⌜args = [p, indices, ids.length] ∧ 0 < ids.length ∧
      (∀ i ∈ ids, i < values.length) ∧ 2 < 2 ^ w⌝ * Assn.list p values * Assn.list indices ids
  post := fun (values, ids) args chosen => ⨆ (p : Nat) (indices : Nat),
    ⌜args = [p, indices, ids.length] ∧ chosen ∈ ids ∧
      (∀ i ∈ ids, values.getD chosen 0 ≤ values.getD i 0)⌝ *
      Assn.list p values * Assn.list indices ids

theorem minimumRetainedID_meets {w : Nat} {program : Program} {proc : Nat}
    (hp : program.procs[proc]? = some minimumRetainedID) :
    Meets w program proc ((minimumRetainedSpec w).withCost fun input _ => 60 * input.2.length + 50) := by
  sep_enter ⟨values, ids⟩ with hnonempty hvalid hcap
  have hfirst : ids[0] < values.length := hvalid _ (List.getElem_mem hnonempty)
  sep_run
  sep_while (fun q : Nat × Nat => (⟨[p, indices, ids.length, q.2,
      values.getD (ids.getD q.2 0) 0, q.1],
    q.2 < q.1 ∧ q.1 ≤ ids.length ∧
      (∀ j < q.1, values.getD (ids.getD q.2 0) 0 ≤ values.getD (ids.getD j 0) 0),
    60 * (ids.length - q.1) + 15, [Assn.list p values, Assn.list indices ids]⟩ : SInv))
    (fun q => ids.length - q.1) from (1, 0) with ⟨i, best⟩
  · have hcurrent : ids[i] < values.length := hvalid _ (List.getElem_mem hcond)
    have hbest : best < ids.length := by omega
    have hbestValue : ids[best] < values.length := hvalid _ (List.getElem_mem hbest)
    have hcurrentID : ids.getD i 0 = ids[i] := List.getD_eq_getElem ids 0 hcond
    have hbestID : ids.getD best 0 = ids[best] := List.getD_eq_getElem ids 0 hbest
    have hcurrentCost : values.getD (ids.getD i 0) 0 = values[ids[i]] := by
      rw [hcurrentID, List.getD_eq_getElem values 0 hcurrent]
    have hbestCost : values.getD (ids.getD best 0) 0 = values[ids[best]] := by
      rw [hbestID, List.getD_eq_getElem values 0 hbestValue]
    sep_run
    · intro j hj
      rcases Nat.lt_or_ge j i with hji | hji
      · exact (show values.getD (ids.getD i 0) 0 ≤ values.getD (ids.getD best 0) 0 by
          rw [hcurrentCost]
          exact hcond_1.le).trans (hinv_2 j hji)
      · rw [show j = i by omega]
    · intro j hj
      rcases Nat.lt_or_ge j i with hji | hji
      · exact hinv_2 j hji
      · rw [show j = i by omega, hcurrentCost]
        exact hcond_1
  · have hb : best < ids.length := by omega
    have hbestID : ids.getD best 0 = ids[best] := List.getD_eq_getElem ids 0 hb
    have hmember : ids[best] ∈ ids := List.getElem_mem hb
    have hminimum : ∀ j ∈ ids, values.getD ids[best] 0 ≤ values.getD j 0 := by
      intro j hj
      obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hj
      subst j
      have hh := hinv_2 k (by omega)
      simpa only [hbestID, List.getD_eq_getElem ids 0 hk] using hh
    sep_run

def minimumRetainedProgram : Program := ⟨[minimumRetainedID]⟩

theorem minimumRetainedProgram_correct (w : Nat) :
    Meets w minimumRetainedProgram 0
      ((minimumRetainedSpec w).withCost fun input _ => 60 * input.2.length + 50) :=
  minimumRetainedID_meets (by simp [minimumRetainedProgram])

theorem minimumRetainedProgram_deterministic : minimumRetainedProgram.IsDeterministic := by
  simp [minimumRetainedProgram, Program.IsDeterministic, minimumRetainedID, Stmt.NoRand]

end BuyAtBulkTight.Execution.ExactRational
