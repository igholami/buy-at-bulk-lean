import BuyAtBulkTight.Execution.OrderedQuantile

/-!
# An executed retained-record writer with all cutoff ties

The output is the stable filter of the actual original-ID array. A record is
written exactly when its mass is positive and its length is at most the cutoff.
The unused output tail is accounted for and preserved. No selected list is
supplied as an independent machine input.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open WordRAM WordRAM.Sep

theorem write_after_prefix (saved old : List Nat) (value : Nat)
    (hroom : saved.length < old.length) :
    (saved ++ old.drop saved.length).set saved.length value =
      (saved ++ [value]) ++ old.drop (saved.length + 1) := by
  rw [List.set_append_right _ _ le_rfl, Nat.sub_self, List.drop_eq_getElem_cons hroom,
    List.set_cons_zero, List.append_assoc, List.singleton_append]

theorem retainedRecordIDs_step (lengths masses ids : List Nat) (cutoff : Nat)
    {i : Nat} (hi : i < ids.length) :
    retainedRecordIDs lengths masses (ids.take (i + 1)) cutoff =
      if 0 < masses.getD ids[i] 0 ∧ lengths.getD ids[i] 0 ≤ cutoff then
        retainedRecordIDs lengths masses (ids.take i) cutoff ++ [ids[i]]
      else retainedRecordIDs lengths masses (ids.take i) cutoff := by
  simp only [retainedRecordIDs, List.take_add_one, List.getElem?_eq_getElem hi,
    Option.toList_some, List.filter_append, List.filter_singleton]
  split <;> simp_all

theorem retainedRecordIDs_length_le (lengths masses ids : List Nat) (cutoff : Nat) :
    (retainedRecordIDs lengths masses ids cutoff).length ≤ ids.length :=
  List.length_filter_le _ _

wram_def writeRetainedIDs (lengths, masses, indices, count, cutoff, out) {
  kept := 0
  for i in 0 .. count {
    if 0 < mem[masses + mem[indices + i]] {
      if cutoff < mem[lengths + mem[indices + i]] {
      } else {
        mem[out + kept] := mem[indices + i]
        kept := kept + 1
      }
    }
  }
  return kept
}

def retainedIDsSpec (w : Nat) : Spec (List Nat × List Nat × List Nat × Nat × List Nat) where
  pre := fun (lengths, masses, ids, cutoff, old) args =>
    ⨆ (pl : Nat) (pm : Nat) (pi : Nat) (out : Nat),
    ⌜args = [pl, pm, pi, ids.length, cutoff, out] ∧ old.length = ids.length ∧
      (∀ i ∈ ids, i < lengths.length ∧ i < masses.length) ∧ ids.length + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pl lengths * Assn.list pm masses * Assn.list pi ids * Assn.list out old
  post := fun (lengths, masses, ids, cutoff, old) args count =>
    ⨆ (pl : Nat) (pm : Nat) (pi : Nat) (out : Nat),
    ⌜args = [pl, pm, pi, ids.length, cutoff, out] ∧
      count = (retainedRecordIDs lengths masses ids cutoff).length⌝ *
      Assn.list pl lengths * Assn.list pm masses * Assn.list pi ids *
      Assn.list out (retainedRecordIDs lengths masses ids cutoff ++ old.drop count)

set_option maxHeartbeats 1000000 in
theorem writeRetainedIDs_meets {w : Nat} {program : Program} {proc : Nat}
    (hp : program.procs[proc]? = some writeRetainedIDs) :
    Meets w program proc ((retainedIDsSpec w).withCost fun input _ => 90 * input.2.2.1.length + 40) := by
  sep_enter ⟨lengths, masses, ids, cutoff, old⟩ with hlen hvalid hcount hcap
  sep_step
  sep_for fun i => ⟨[pl, pm, pi, ids.length, cutoff, out,
      (retainedRecordIDs lengths masses (ids.take i) cutoff).length, i],
    i ≤ ids.length, 80 * (ids.length - i) + 10,
    [Assn.list pl lengths, Assn.list pm masses, Assn.list pi ids,
      Assn.list out (retainedRecordIDs lengths masses (ids.take i) cutoff ++
        old.drop (retainedRecordIDs lengths masses (ids.take i) cutoff).length)]⟩
  · have hi := hvalid ids[i] (List.getElem_mem hhi)
    have hgL := List.getD_eq_getElem lengths 0 hi.1
    have hgM := List.getD_eq_getElem masses 0 hi.2
    have hsmall := retainedRecordIDs_length_le lengths masses (ids.take i) cutoff
    have hroom : (retainedRecordIDs lengths masses (ids.take i) cutoff).length < old.length := by
      simp only [List.length_take] at hsmall
      omega
    have houtlen : (retainedRecordIDs lengths masses (ids.take i) cutoff ++
        old.drop (retainedRecordIDs lengths masses (ids.take i) cutoff).length).length = ids.length := by
      simp only [List.length_append, List.length_drop]
      omega
    have hstep := retainedRecordIDs_step lengths masses ids cutoff hhi
    have hset := write_after_prefix (retainedRecordIDs lengths masses (ids.take i) cutoff) old ids[i] hroom
    by_cases hm : 0 < masses[ids[i]]
    · by_cases hl : lengths[ids[i]] ≤ cutoff
      · have hnext : retainedRecordIDs lengths masses (ids.take (i + 1)) cutoff =
            retainedRecordIDs lengths masses (ids.take i) cutoff ++ [ids[i]] := by
          simpa only [hgL, hgM, hm, hl, and_self, ite_true] using hstep
        sep_run
      · have hnext : retainedRecordIDs lengths masses (ids.take (i + 1)) cutoff =
            retainedRecordIDs lengths masses (ids.take i) cutoff := by
          simpa only [hgL, hgM, hm, hl, and_false, ite_false] using hstep
        sep_run
    · have hnext : retainedRecordIDs lengths masses (ids.take (i + 1)) cutoff =
          retainedRecordIDs lengths masses (ids.take i) cutoff := by
        simpa only [hgL, hgM, hm, false_and, ite_false] using hstep
      sep_run
  · sep_run

def retainedIDsProgram : Program := ⟨[writeRetainedIDs]⟩

theorem retainedIDsProgram_correct (w : Nat) :
    Meets w retainedIDsProgram 0 ((retainedIDsSpec w).withCost fun input _ => 90 * input.2.2.1.length + 40) :=
  writeRetainedIDs_meets (by simp [retainedIDsProgram])

theorem retainedIDsProgram_deterministic : retainedIDsProgram.IsDeterministic := by
  simp [retainedIDsProgram, Program.IsDeterministic, writeRetainedIDs, forRange, forUp, Stmt.NoRand]

end BuyAtBulkTight.Execution.ExactRational
