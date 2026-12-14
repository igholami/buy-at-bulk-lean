import BuyAtBulkTight.Execution.PrefixMaximumMachine
import BuyAtBulkTight.Execution.PrefixFanMachine

/-!
# A closed machine that computes maxima and builds the shared private tree

The constructor first scans the actual prefix requests into a maximum-length table,
then passes that same table to the physical tree builder. It neither copies every
request separately nor assumes a table of maxima supplied by an oracle. Its cost
retains the number of input slots, requests, and physical nodes explicitly.
-/

namespace BuyAtBulkTight.Execution.PrefixBranch

open WordRAM WordRAM.Sep
open BuyAtBulkTight.Execution.PrefixMaximum

def maximalSlots (starts : List Nat) (requests : List (Nat × Nat)) : List (Nat × Nat) :=
  starts.zip (maxima (List.replicate starts.length 0) requests)

@[simp] theorem maximalSlots_length (starts : List Nat) (requests : List (Nat × Nat)) :
    (maximalSlots starts requests).length = starts.length := by
  simp [maximalSlots]

@[simp] theorem maximalSlots_starts (starts : List Nat) (requests : List (Nat × Nat)) :
    (maximalSlots starts requests).map Prod.fst = starts :=
  List.map_fst_zip (by simp)

@[simp] theorem maximalSlots_lengths (starts : List Nat) (requests : List (Nat × Nat)) :
    (maximalSlots starts requests).map Prod.snd =
      maxima (List.replicate starts.length 0) requests :=
  List.map_snd_zip (by simp)

@[simp] theorem maximalSlots_size (starts : List Nat) (requests : List (Nat × Nat)) :
    fanSize (maximalSlots starts requests) =
      1 + starts.length + (maxima (List.replicate starts.length 0) requests).sum := by
  simp [fanSize]

structure SharedInput where
  source : List Nat
  starts : List Nat
  requests : List (Nat × Nat)
  oldTable : List Nat
  oldTree : List Nat

def SharedInput.slots (input : SharedInput) : List (Nat × Nat) :=
  maximalSlots input.starts input.requests

wram_def buildShared (maximumBuilder treeBuilder : Nat)
    (source, label, keys, ends, count, starts, table, width, base) {
  r := maximumBuilder(keys, ends, count, table, width)
  r := treeBuilder(source, label, starts, table, width, base)
  return r
}

def sharedSpec (w : Nat) : Spec SharedInput where
  pre := fun input args =>
    ⨆ (source : Nat) (label : Nat) (keys : Nat) (ends : Nat)
      (starts : Nat) (table : Nat) (base : Nat),
    ⌜args = [source, label, keys, ends, input.requests.length, starts, table,
        input.starts.length, base] ∧
      input.oldTable.length = input.starts.length ∧
      input.oldTree.length = 4 * fanSize input.slots ∧
      (∀ request ∈ input.requests, request.1 < input.starts.length ∧ request.2 < 2 ^ w) ∧
      (∀ slot ∈ input.slots, slot.1 + slot.2 ≤ input.source.length) ∧
      0 < base ∧ source + input.source.length < 2 ^ w ∧
      starts + input.starts.length < 2 ^ w ∧ table + input.starts.length < 2 ^ w ∧
      base + input.oldTree.length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list source input.source * Assn.list keys (input.requests.map Prod.fst) *
      Assn.list ends (input.requests.map Prod.snd) * Assn.list starts input.starts *
      Assn.list table input.oldTable * Assn.list base input.oldTree
  post := fun input args value =>
    ⨆ (source : Nat) (label : Nat) (keys : Nat) (ends : Nat)
      (starts : Nat) (table : Nat) (base : Nat),
    ⌜args = [source, label, keys, ends, input.requests.length, starts, table,
        input.starts.length, base] ∧ value = base⌝ *
      Assn.list source input.source * Assn.list keys (input.requests.map Prod.fst) *
      Assn.list ends (input.requests.map Prod.snd) * Assn.list starts input.starts *
      Assn.list table (maxima (List.replicate input.starts.length 0) input.requests) *
      (fan input.source label input.slots base).own w false

def sharedCost (input : SharedInput) : Nat :=
  14 * input.starts.length + 100 * input.requests.length + 200 * fanSize input.slots + 200

theorem buildShared_meets {w : Nat} {program : Program}
    {proc maximumBuilder initializer scanner treeBuilder sliceBuilder chainBuilder : Nat}
    (hp : program.procs[proc]? = some (buildShared maximumBuilder treeBuilder))
    (hm : program.procs[maximumBuilder]? = some (buildMaximums initializer scanner))
    (hi : program.procs[initializer]? = some WordRAM.Std.fill)
    (hs : program.procs[scanner]? = some scanRequests)
    (ht : program.procs[treeBuilder]? = some (buildFan treeBuilder sliceBuilder))
    (hb : program.procs[sliceBuilder]? = some (buildSlice chainBuilder))
    (hc : program.procs[chainBuilder]? = some (buildChain chainBuilder)) :
    Meets w program proc ((sharedSpec w).withCost fun input _ => sharedCost input) := by
  have hmaximum := buildMaximums_meets (w := w) hm hi hs
  have htree := buildFan_meets (w := w) ht hb hc
  sep_enter input with htable htreeLength hrequests hvalid hbase hsource hstarts htableRoom hroom hcap
  sep_step from (input.requests, input.oldTable)
  sep_step from (input.source, input.slots, input.oldTree)
  simp only [sharedSpec, Spec.withCost, sharedCost, SharedInput.slots,
    maximalSlots_starts, maximalSlots_lengths, maximalSlots_length, htable]
  sep_run
  all_goals simp_all only [SharedInput.slots, maximalSlots_starts,
    maximalSlots_lengths, maximalSlots_length]

def sharedProgram : Program := ⟨[
  buildShared 1 4, buildMaximums 2 3, WordRAM.Std.fill, scanRequests,
  buildFan 4 5, buildSlice 6, buildChain 6]⟩

theorem sharedProgram_correct (w : Nat) :
    Meets w sharedProgram 0 ((sharedSpec w).withCost fun input _ => sharedCost input) :=
  buildShared_meets (maximumBuilder := 1) (initializer := 2) (scanner := 3)
    (treeBuilder := 4) (sliceBuilder := 5) (chainBuilder := 6)
    (by simp [sharedProgram]) (by simp [sharedProgram]) (by simp [sharedProgram])
    (by simp [sharedProgram]) (by simp [sharedProgram]) (by simp [sharedProgram])
    (by simp [sharedProgram])

theorem sharedProgram_deterministic : sharedProgram.IsDeterministic := by
  simp [sharedProgram, Program.IsDeterministic, buildShared, buildMaximums,
    WordRAM.Std.fill, forRange, forUp, scanRequests, buildFan, buildSlice, buildChain, Stmt.NoRand]

end BuyAtBulkTight.Execution.PrefixBranch
