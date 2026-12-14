import BuyAtBulkTight.Execution.OrderedMassMachine

/-!
# Executed path costs from literal input vertex lists

The inner procedure reads each encoded resource occurrence and adds its stored
integer price. The outer procedure advances through the actual concatenation of
the supplied path lists and writes one cost per path. Repeated vertices across
different paths are charged as distinct input occurrences.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open WordRAM WordRAM.Sep

def pathIntegerValues (prices path : List Nat) : List Nat := path.map fun i => prices.getD i 0

def pathIntegerCost (prices path : List Nat) : Nat := (pathIntegerValues prices path).sum

wram_def sumResourcePath (prices, source, count) {
  total := 0
  for i in 0 .. count {
    total := total + mem[prices + mem[source + i]]
  }
  return total
}

def resourcePathCostSpec (w : Nat) : Spec (List Nat × List Nat) where
  pre := fun (prices, path) args => ⨆ (p : Nat) (source : Nat),
    ⌜args = [p, source, path.length] ∧ (∀ i ∈ path, i < prices.length) ∧
      pathIntegerCost prices path < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list p prices * Assn.list source path
  post := fun (prices, path) args result => ⨆ (p : Nat) (source : Nat),
    ⌜args = [p, source, path.length] ∧ result = pathIntegerCost prices path⌝ *
      Assn.list p prices * Assn.list source path

theorem sumResourcePath_meets {w : Nat} {program : Program} {proc : Nat}
    (hp : program.procs[proc]? = some sumResourcePath) :
    Meets w program proc ((resourcePathCostSpec w).withCost fun input _ => 40 * input.2.length + 30) := by
  sep_enter ⟨prices, path⟩ with hvalid htotal hcap
  have hvalLength : (pathIntegerValues prices path).length = path.length := by simp [pathIntegerValues]
  sep_step
  sep_for fun i => ⟨[p, source, path.length, ((pathIntegerValues prices path).take i).sum, i],
    i ≤ path.length, 30 * (path.length - i) + 5,
    [Assn.list p prices, Assn.list source path]⟩
  · have hi : path[i] < prices.length := hvalid _ (List.getElem_mem hhi)
    have hv : (pathIntegerValues prices path)[i]'(by omega) = prices[path[i]] := by
      simp only [pathIntegerValues, List.getElem_map, List.getD_eq_getElem prices 0 hi]
    have hs := List.sum_take_succ (pathIntegerValues prices path) i (by omega)
    rw [hv] at hs
    have hroom : ((pathIntegerValues prices path).take i).sum + prices[path[i]] < 2 ^ w := by
      rw [← hs]
      exact (WordRAM.Std.sum_take_le _ _).trans_lt htotal
    sep_run
  · sep_run
    change ((pathIntegerValues prices path).take path.length).sum = (pathIntegerValues prices path).sum
    rw [List.take_of_length_le hvalLength.le]

structure PathCostsInput where
  prices : List Nat
  paths : List (List Nat)
  oldCosts : List Nat

def pathCostArray (prices : List Nat) (paths : List (List Nat)) : List Nat :=
  paths.map (pathIntegerCost prices)

wram_def writePathCosts (self summer : Nat) (prices, sizes, source, count, out) {
  if count == 0 { return 0 }
  length := mem[sizes]
  total := summer(prices, source, length)
  mem[out] := total
  ignored := self(prices, sizes + 1, source + length, count - 1, out + 1)
  return 0
}

def pathCostsSpec (w : Nat) : Spec PathCostsInput where
  pre := fun input args => ⨆ (p : Nat) (sizes : Nat) (source : Nat) (out : Nat),
    ⌜args = [p, sizes, source, input.paths.length, out] ∧ input.oldCosts.length = input.paths.length ∧
      (∀ path ∈ input.paths, ∀ i ∈ path, i < input.prices.length) ∧
      (∀ path ∈ input.paths, pathIntegerCost input.prices path < 2 ^ w) ∧
      sizes + input.paths.length < 2 ^ w ∧ source + input.paths.flatten.length < 2 ^ w ∧
      out + input.paths.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list p input.prices * Assn.list sizes (input.paths.map List.length) *
      Assn.list source input.paths.flatten * Assn.list out input.oldCosts
  post := fun input args value => ⨆ (p : Nat) (sizes : Nat) (source : Nat) (out : Nat),
    ⌜args = [p, sizes, source, input.paths.length, out] ∧ value = 0⌝ *
      Assn.list p input.prices * Assn.list sizes (input.paths.map List.length) *
      Assn.list source input.paths.flatten * Assn.list out (pathCostArray input.prices input.paths)

def pathCostsCost (input : PathCostsInput) : Nat :=
  40 * input.paths.flatten.length + 130 * input.paths.length + 30

theorem writePathCosts_meets {w : Nat} {program : Program} {self summer : Nat}
    (hp : program.procs[self]? = some (writePathCosts self summer))
    (hs : program.procs[summer]? = some sumResourcePath) :
    Meets w program self ((pathCostsSpec w).withCost fun input _ => pathCostsCost input) := by
  have hsum := sumResourcePath_meets (w := w) hs
  refine meets_of_below (fun input _ => input.paths.length) hp fun N hN => ?_
  sep_enter ⟨prices, paths, old⟩ with hsmall hlen hvalid hbounded hsizes hsource hout hcap
  cases paths with
  | nil =>
    have ho : old = [] := by simpa using hlen
    subst old
    simp only [pathCostsSpec, Spec.withCost, Spec.below, pathCostsCost, pathCostArray,
      List.map_nil, List.flatten_nil, List.length_nil, Assn.list_nil]
    sep_run
  | cons path paths =>
    cases old with
    | nil => simp at hlen
    | cons first rest =>
      have hr : rest.length = paths.length := by simpa using hlen
      have hv : ∀ i ∈ path, i < prices.length := hvalid path (by simp)
      have hvs : ∀ path ∈ paths, ∀ i ∈ path, i < prices.length :=
        fun path hpath => hvalid path (by simp [hpath])
      have hb := hbounded path (by simp)
      have hbs : ∀ path ∈ paths, pathIntegerCost prices path < 2 ^ w :=
        fun path hpath => hbounded path (by simp [hpath])
      simp only [pathCostsSpec, Spec.withCost, Spec.below, pathCostsCost, pathCostArray,
        List.map_cons, List.flatten_cons, List.length_cons, List.length_append,
        Assn.list_cons, Assn.list_append, Nat.add_assoc]
      sep_step
      sep_step
      sep_step
      sep_step from (prices, path)
      sep_step
      sep_step from (⟨prices, paths, rest⟩ : PathCostsInput)
      sep_run
      all_goals try simp only [pathCostsCost, List.flatten_cons, List.length_append, List.length_cons,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
      all_goals omega

def pathCostsProgram : Program := ⟨[writePathCosts 0 1, sumResourcePath]⟩

theorem pathCostsProgram_correct (w : Nat) :
    Meets w pathCostsProgram 0 ((pathCostsSpec w).withCost fun input _ => pathCostsCost input) :=
  writePathCosts_meets (summer := 1) (by simp [pathCostsProgram]) (by simp [pathCostsProgram])

theorem pathCostsProgram_deterministic : pathCostsProgram.IsDeterministic := by
  simp [pathCostsProgram, Program.IsDeterministic, writePathCosts, sumResourcePath, forRange, forUp, Stmt.NoRand]

end BuyAtBulkTight.Execution.ExactRational
