import BuyAtBulkTight.Execution.RationalSortWords
import BuyAtBulkTight.External.WordRAM.Std.Array
import BuyAtBulkTight.External.WordRAM.Std.Search
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Executed gathering and prefix masses in a prescribed record order

The gather pass follows the actual index array and multiplies every selected
mass by the supplied denominator of the retention fraction. Its overflow bound
is derived from the total mass. The in-place prefix pass and binary search use
the verified WordRAM implementations, with their actual instruction costs.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open WordRAM WordRAM.Sep

def gatheredValues (values ids : List Nat) (factor : Nat) : List Nat :=
  ids.map fun i => values.getD i 0 * factor

@[simp] theorem gatheredValues_length (values ids : List Nat) (factor : Nat) :
    (gatheredValues values ids factor).length = ids.length := by simp [gatheredValues]

theorem map_range_getD (values : List Nat) :
    (List.range values.length).map (fun i => values.getD i 0) = values := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem values 0 hi'

theorem gatheredValues_sum_perm {values ids : List Nat} (factor : Nat)
    (hp : ids.Perm (List.range values.length)) :
    (gatheredValues values ids factor).sum = values.sum * factor := by
  have he := (hp.map (fun i => values.getD i 0 * factor)).sum_eq
  change (ids.map (fun i => values.getD i 0 * factor)).sum = _
  rw [he, List.sum_map_mul_right, map_range_getD]

wram_def gatherMasses (source, indices, count, factor, out) {
  for i in 0 .. count {
    mem[out + i] := mem[source + mem[indices + i]] * factor
  }
  return 0
}

def gatherMassesSpec (w : Nat) : Spec (List Nat × List Nat × Nat × List Nat) where
  pre := fun (values, ids, factor, old) args => ⨆ (source : Nat) (indices : Nat) (out : Nat),
    ⌜args = [source, indices, ids.length, factor, out] ∧ old.length = ids.length ∧
      (∀ i ∈ ids, i < values.length) ∧ (gatheredValues values ids factor).sum < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list source values * Assn.list indices ids * Assn.list out old
  post := fun (values, ids, factor, _) args value => ⨆ (source : Nat) (indices : Nat) (out : Nat),
    ⌜args = [source, indices, ids.length, factor, out] ∧ value = 0⌝ *
      Assn.list source values * Assn.list indices ids * Assn.list out (gatheredValues values ids factor)

theorem gatherMasses_meets {w : Nat} {program : Program} {proc : Nat}
    (hp : program.procs[proc]? = some gatherMasses) :
    Meets w program proc ((gatherMassesSpec w).withCost fun input _ => 40 * input.2.1.length + 30) := by
  sep_enter ⟨values, ids, factor, old⟩ with hlen hvalid htotal hcap
  have houtlen := gatheredValues_length values ids factor
  sep_for fun i => ⟨[source, indices, ids.length, factor, out, i], i ≤ ids.length,
    30 * (ids.length - i) + 5,
    [Assn.list source values, Assn.list indices ids,
      Assn.list out ((gatheredValues values ids factor).take i ++ old.drop i)]⟩
  · have hi : ids[i] < values.length := hvalid _ (List.getElem_mem hhi)
    have hg : values.getD ids[i] 0 = values[ids[i]] := List.getD_eq_getElem values 0 hi
    have hval : (gatheredValues values ids factor)[i]'(by omega) = values[ids[i]] * factor := by
      simp only [gatheredValues, List.getElem_map, hg]
    have hm : values[ids[i]] * factor ∈ gatheredValues values ids factor := by
      rw [← hval]
      exact List.getElem_mem (by omega)
    have hbound := (member_le_sum hm).trans_lt htotal
    have hset := WordRAM.Std.set_take_append_drop (Y := old) (by omega) (by omega) hval
    sep_run
  · sep_run
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]

theorem prefixSumList_sorted (values : List Nat) :
    (WordRAM.Std.prefixSumList values).Pairwise (· ≤ ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  rw [WordRAM.Std.getElem_prefixSumList, WordRAM.Std.getElem_prefixSumList]
  exact List.monotone_sum_take values (by omega)

structure FirstMassIndex (values : List Nat) (target position : Nat) : Prop where
  valid : position < values.length
  before : (values.take position).sum < target
  reached : target ≤ (values.take (position + 1)).sum

theorem prefix_search_success {values : List Nat} {target position : Nat}
    (hpositive : 0 < target) (hfull : target ≤ values.sum)
    (hposition : position ≤ values.length)
    (hbelow : ∀ j < position, (WordRAM.Std.prefixSumList values).getD j 0 < target)
    (habove : ∀ j, position ≤ j → j < values.length →
      target ≤ (WordRAM.Std.prefixSumList values).getD j 0) :
    FirstMassIndex values target position := by
  have hnonempty : 0 < values.length := by
    by_contra h
    have hz : values = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hz] at hfull
    omega
  have hvalid : position < values.length := by
    by_contra h
    have he : position = values.length := by omega
    have hh := hbelow (values.length - 1) (by omega)
    rw [List.getD_eq_getElem (WordRAM.Std.prefixSumList values) 0 (by simp; omega),
      WordRAM.Std.getElem_prefixSumList,
      show values.length - 1 + 1 = values.length by omega, List.take_length] at hh
    omega
  refine ⟨hvalid, ?_, ?_⟩
  · by_cases hz : position = 0
    · simpa [hz] using hpositive
    · have hh := hbelow (position - 1) (by omega)
      rw [List.getD_eq_getElem (WordRAM.Std.prefixSumList values) 0 (by simp; omega),
        WordRAM.Std.getElem_prefixSumList, show position - 1 + 1 = position by omega] at hh
      exact hh
  · have hh := habove position le_rfl hvalid
    simpa only [List.getD_eq_getElem (WordRAM.Std.prefixSumList values) 0 (by simpa using hvalid),
      WordRAM.Std.getElem_prefixSumList] using hh

wram_def orderedMassSearch (gather summer search : Nat) (values, indices, count, factor, target, temporary) {
  ignored := gather(values, indices, count, factor, temporary)
  ignored := summer(temporary, count)
  position := search(temporary, count, target)
  return position
}

def orderedMassSearchSpec (w : Nat) : Spec (List Nat × List Nat × Nat × Nat × List Nat) where
  pre := fun (values, ids, factor, target, old) args =>
    ⨆ (source : Nat) (indices : Nat) (temporary : Nat),
    ⌜args = [source, indices, ids.length, factor, target, temporary] ∧
      old.length = ids.length ∧ (∀ i ∈ ids, i < values.length) ∧
      0 < target ∧ target ≤ (gatheredValues values ids factor).sum ∧
      (gatheredValues values ids factor).sum < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list source values * Assn.list indices ids * Assn.list temporary old
  post := fun (values, ids, factor, target, _) args position =>
    ⨆ (source : Nat) (indices : Nat) (temporary : Nat),
    ⌜args = [source, indices, ids.length, factor, target, temporary] ∧
      FirstMassIndex (gatheredValues values ids factor) target position⌝ *
      Assn.list source values * Assn.list indices ids *
      Assn.list temporary (WordRAM.Std.prefixSumList (gatheredValues values ids factor))

def orderedMassSearchCost (n : Nat) : Nat := 62 * n + 24 * Nat.clog 2 (n + 1) + 150

theorem orderedMassSearch_meets {w : Nat} {program : Program} {proc gather summer search : Nat}
    (hp : program.procs[proc]? = some (orderedMassSearch gather summer search))
    (hg : program.procs[gather]? = some gatherMasses)
    (hf : program.procs[summer]? = some WordRAM.Std.prefixSums)
    (hs : program.procs[search]? = some WordRAM.Std.lowerBound) :
    Meets w program proc ((orderedMassSearchSpec w).withCost
      fun input _ => orderedMassSearchCost input.2.1.length) := by
  have hgather := gatherMasses_meets (w := w) hg
  have hprefix := WordRAM.Std.prefixSums_meets (w := w) hf
  have hsearch := WordRAM.Std.lowerBound_meets (w := w) hs
  sep_enter ⟨values, ids, factor, target, old⟩ with hlen hvalid hpositive hfull htotal hcap
  have hgl := gatheredValues_length values ids factor
  have hpl := WordRAM.Std.length_prefixSumList (gatheredValues values ids factor)
  have hsorted := prefixSumList_sorted (gatheredValues values ids factor)
  sep_step from (values, ids, factor, old)
  sep_step from (gatheredValues values ids factor)
  sep_step from (WordRAM.Std.prefixSumList (gatheredValues values ids factor), target)
  sep_run
  all_goals try simp only [orderedMassSearchCost, gatheredValues_length,
    WordRAM.Std.length_prefixSumList, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
  all_goals try omega
  exact prefix_search_success hpositive hfull
    (by simpa only [gatheredValues_length] using h) h_3
    (by simpa only [gatheredValues_length] using h_4)

def orderedMassSearchProgram : Program :=
  ⟨[orderedMassSearch 1 2 3, gatherMasses, WordRAM.Std.prefixSums, WordRAM.Std.lowerBound]⟩

theorem orderedMassSearchProgram_correct (w : Nat) :
    Meets w orderedMassSearchProgram 0 ((orderedMassSearchSpec w).withCost
      fun input _ => orderedMassSearchCost input.2.1.length) :=
  orderedMassSearch_meets (gather := 1) (summer := 2) (search := 3)
    (by simp [orderedMassSearchProgram]) (by simp [orderedMassSearchProgram])
    (by simp [orderedMassSearchProgram]) (by simp [orderedMassSearchProgram])

theorem orderedMassSearchProgram_deterministic : orderedMassSearchProgram.IsDeterministic := by
  simp [orderedMassSearchProgram, Program.IsDeterministic, orderedMassSearch, gatherMasses,
    WordRAM.Std.prefixSums, WordRAM.Std.lowerBound, forRange, forUp, Stmt.NoRand]

end BuyAtBulkTight.Execution.ExactRational
