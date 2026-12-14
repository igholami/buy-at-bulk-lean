import BuyAtBulkTight.Execution.PrefixBranchMachine

/-!
# Constructing a private branch from a slice of the shared input array

This wrapper keeps the whole input array owned and unchanged while the verified
constructor reads only the requested slice. Different branches may therefore use
overlapping prefixes of the same original input array without duplicating that input
or imposing disjointness on read-only slices.
-/

namespace BuyAtBulkTight.Execution.PrefixBranch

open BuyAtBulkTight.Execution.HeavyTree
open WordRAM WordRAM.Sep

private theorem split_list (a : Nat) {xs : List Nat} {n : Nat} (hn : n ≤ xs.length) :
    Assn.list a xs = Assn.list a (xs.take n) * Assn.list (a + n) (xs.drop n) := by
  conv_lhs => rw [← List.take_append_drop n xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hn]

def slice (xs : List Nat) (start count : Nat) : List Nat := (xs.drop start).take count

theorem slice_length {xs : List Nat} {start count : Nat} (h : start + count ≤ xs.length) :
    (slice xs start count).length = count := by
  simp only [slice, List.length_take, List.length_drop]
  omega

wram_def buildSlice (builder : Nat) (source, start, count, base) {
  result := builder(source + start, count, base)
  return result
}

def sliceSpec (w : Nat) : Spec (List Nat × List Nat × Nat × Nat) where
  pre := fun (xs, old, start, count) args => ⨆ (source : Nat) (base : Nat),
    ⌜args = [source, start, count, base] ∧ old.length = 4 * count ∧
      start + count ≤ xs.length ∧ 0 < base ∧ source + xs.length < 2 ^ w ∧
      base + old.length < 2 ^ w ∧ 4 < 2 ^ w⌝ * Assn.list source xs * Assn.list base old
  post := fun (xs, _, start, count) args value => ⨆ (source : Nat) (base : Nat),
    ⌜args = [source, start, count, base] ∧ value = (chain (slice xs start count) base).root⌝ *
      Assn.list source xs * (chain (slice xs start count) base).own w false

theorem buildSlice_meets {w : Nat} {program : Program} {proc builder : Nat}
    (hp : program.procs[proc]? = some (buildSlice builder))
    (hb : program.procs[builder]? = some (buildChain builder)) :
    Meets w program proc ((sliceSpec w).withCost fun x _ => 100 * x.2.2.2 + 30) := by
  have hbuilder := buildChain_meets (w := w) hb
  sep_enter ⟨xs, old, start, count⟩ with hlen hvalid hbase hsource hroom hcap
  have hstart : start ≤ xs.length := by omega
  have hcount : count ≤ (xs.drop start).length := by simp only [List.length_drop]; omega
  have hs : (slice xs start count).length = count := slice_length hvalid
  have hsplit (address : Nat) : Assn.list address xs = Assn.list address (xs.take start) *
      (Assn.list (address + start) (slice xs start count) *
        Assn.list (address + start + count) ((xs.drop start).drop count)) := by
    rw [split_list address hstart, split_list (address + start) hcount]
    rfl
  sep_apply hsplit source
  sep_step from (slice xs start count, old)
  simp only [sliceSpec, Spec.withCost, hsplit]
  sep_run

def sliceProgram : Program := ⟨[buildSlice 1, buildChain 1]⟩

theorem sliceProgram_correct (w : Nat) :
    Meets w sliceProgram 0 ((sliceSpec w).withCost fun x _ => 100 * x.2.2.2 + 30) :=
  buildSlice_meets (builder := 1) (by simp [sliceProgram]) (by simp [sliceProgram])

theorem sliceProgram_deterministic : sliceProgram.IsDeterministic := by
  simp [sliceProgram, Program.IsDeterministic, buildSlice, buildChain, Stmt.NoRand]

end BuyAtBulkTight.Execution.PrefixBranch
