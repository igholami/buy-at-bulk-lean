import BuyAtBulkTight.Execution.RationalPathCosts
import BuyAtBulkTight.Execution.RationalNormalizationMachine

/-!
# Closed resource-price to rational path-record producer

The program normalizes the supplied resource prices once, scans every literal
path occurrence, and writes numerator and denominator arrays for the exact path
costs. Normalization, every occurrence lookup, all path outputs, and denominator
initialization are charged. Array-address room is explicit in the specification.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open WordRAM WordRAM.Sep

def resourcePathWordSize (prices : List Fraction) (paths : List (List Nat)) : Nat :=
  inputBits prices + prices.length + paths.flatten.length + paths.length + 16

theorem normalizationWidth_le_resource (prices : List Fraction) (paths : List (List Nat)) :
    rationalSortWordSize prices ≤ resourcePathWordSize prices paths := by
  unfold rationalSortWordSize resourcePathWordSize
  omega

theorem resourcePathCosts_fit (prices : List Fraction) (paths : List (List Nat))
    (hvalid : ∀ path ∈ paths, ∀ i ∈ path, i < prices.length) {path : List Nat} (hp : path ∈ paths) :
    pathIntegerCost (scaledList prices) path < 2 ^ resourcePathWordSize prices paths := by
  have hl := path_mem_length_le_flatten hp
  exact (normalizedPathCost_lt prices path (hvalid path hp)).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold resourcePathWordSize; omega))

structure ResourceCostsInput where
  prices : List Fraction
  paths : List (List Nat)
  oldPrices : List Nat
  oldNumerators : List Nat
  oldDenominators : List Nat

wram_def produceRationalPathCosts (product scaler pathCosts filler : Nat)
    (nums, denoms, resources, priceValues, sizes, source, count, outputNums, outputDenoms) {
  common := product(denoms, resources)
  ignored := scaler(nums, denoms, resources, common, priceValues)
  ignored := pathCosts(priceValues, sizes, source, count, outputNums)
  ignored := filler(outputDenoms, count, common)
  return common
}

def resourceCostsSpec (w : Nat) : Spec ResourceCostsInput where
  pre := fun input args =>
    ⨆ (nums : Nat) (denoms : Nat) (priceValues : Nat) (sizes : Nat) (source : Nat)
      (outputNums : Nat) (outputDenoms : Nat),
    ⌜args = [nums, denoms, input.prices.length, priceValues, sizes, source, input.paths.length,
        outputNums, outputDenoms] ∧
      input.oldPrices.length = input.prices.length ∧ input.oldNumerators.length = input.paths.length ∧
      input.oldDenominators.length = input.paths.length ∧
      (∀ path ∈ input.paths, ∀ i ∈ path, i < input.prices.length) ∧
      sizes + input.paths.length < 2 ^ w ∧ source + input.paths.flatten.length < 2 ^ w ∧
      outputNums + input.paths.length < 2 ^ w ∧ resourcePathWordSize input.prices input.paths ≤ w⌝ *
      Assn.list nums (numerators input.prices) * Assn.list denoms (denominators input.prices) *
      Assn.list priceValues input.oldPrices * Assn.list sizes (input.paths.map List.length) *
      Assn.list source input.paths.flatten * Assn.list outputNums input.oldNumerators *
      Assn.list outputDenoms input.oldDenominators
  post := fun input args value =>
    ⨆ (nums : Nat) (denoms : Nat) (priceValues : Nat) (sizes : Nat) (source : Nat)
      (outputNums : Nat) (outputDenoms : Nat),
    ⌜args = [nums, denoms, input.prices.length, priceValues, sizes, source, input.paths.length,
        outputNums, outputDenoms] ∧ value = commonDenominator input.prices⌝ *
      Assn.list nums (numerators input.prices) * Assn.list denoms (denominators input.prices) *
      Assn.list priceValues (scaledList input.prices) * Assn.list sizes (input.paths.map List.length) *
      Assn.list source input.paths.flatten *
      Assn.list outputNums (numerators (resourcePathFractions input.prices input.paths)) *
      Assn.list outputDenoms (denominators (resourcePathFractions input.prices input.paths))

def resourceCostsCost (input : ResourceCostsInput) : Nat :=
  70 * input.prices.length + 40 * input.paths.flatten.length + 144 * input.paths.length + 200

set_option maxHeartbeats 1200000 in
theorem produceRationalPathCosts_meets {w : Nat} {program : Program}
    {proc product scaler pathCosts summer filler : Nat}
    (hp : program.procs[proc]? = some (produceRationalPathCosts product scaler pathCosts filler))
    (hd : program.procs[product]? = some multiplyDenominators)
    (hs : program.procs[scaler]? = some scaleRationals)
    (hc : program.procs[pathCosts]? = some (writePathCosts pathCosts summer))
    (hm : program.procs[summer]? = some sumResourcePath)
    (hf : program.procs[filler]? = some WordRAM.Std.fill) :
    Meets w program proc ((resourceCostsSpec w).withCost fun input _ => resourceCostsCost input) := by
  have hprod := multiplyDenominators_meets (w := w) hd
  have hscale := scaleRationals_meets (w := w) hs
  have hcost := writePathCosts_meets (w := w) hc hm
  have hfill := WordRAM.Std.fill_meets (w := w) hf
  sep_enter input with hpriceLen hnumLen hdenLen hvalid hsizes hsource houtput hwidth
  have hnormalWidth := (normalizationWidth_le_resource input.prices input.paths).trans hwidth
  have hnormalCap : 2 ^ rationalSortWordSize input.prices ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide) hnormalWidth
  have hcap := (rational_address_capacity input.prices).trans_le hnormalCap
  have hcap2 : 2 < 2 ^ w := by omega
  have hfit := rational_records_fit input.prices
  have hD := hfit.1.trans_le hnormalCap
  have hscaled : ∀ q ∈ input.prices, scaled input.prices q < 2 ^ w :=
    fun q hq => (hfit.2.1 q hq).trans_le hnormalCap
  have hdenLength : (denominators input.prices).length = input.prices.length := by simp [denominators]
  have hdenPositive : ∀ d ∈ denominators input.prices, 0 < d := by
    intro d hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
    exact q.positive
  have hvalidScaled : ∀ path ∈ input.paths, ∀ i ∈ path, i < (scaledList input.prices).length := by
    simpa only [scaledList_length] using hvalid
  have hbounded : ∀ path ∈ input.paths, pathIntegerCost (scaledList input.prices) path < 2 ^ w :=
    fun path hpath => (resourcePathCosts_fit input.prices input.paths hvalid hpath).trans_le
      (Nat.pow_le_pow_right (by decide) hwidth)
  sep_step from (denominators input.prices)
  have he : common = commonDenominator input.prices := by assumption
  subst common
  sep_step from (input.prices, input.oldPrices)
  sep_step from (⟨scaledList input.prices, input.paths, input.oldNumerators⟩ : PathCostsInput)
  sep_step from (input.oldDenominators, commonDenominator input.prices)
  try simp only [resourcePathFractions_numerators, resourcePathFractions_denominators]
  sep_run
  all_goals try simp only [resourceCostsCost, pathCostsCost, commonDenominator, hdenLength,
    hnumLen, hdenLen, resourcePathFractions_numerators, resourcePathFractions_denominators,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
  all_goals omega

def resourceCostsProgram : Program :=
  ⟨[produceRationalPathCosts 1 2 3 5, multiplyDenominators, scaleRationals,
    writePathCosts 3 4, sumResourcePath, WordRAM.Std.fill]⟩

theorem resourceCostsProgram_correct (w : Nat) :
    Meets w resourceCostsProgram 0 ((resourceCostsSpec w).withCost fun input _ => resourceCostsCost input) :=
  produceRationalPathCosts_meets (product := 1) (scaler := 2) (pathCosts := 3) (summer := 4) (filler := 5)
    (by simp [resourceCostsProgram]) (by simp [resourceCostsProgram]) (by simp [resourceCostsProgram])
    (by simp [resourceCostsProgram]) (by simp [resourceCostsProgram]) (by simp [resourceCostsProgram])

theorem resourceCostsProgram_deterministic : resourceCostsProgram.IsDeterministic := by
  simp [resourceCostsProgram, Program.IsDeterministic, produceRationalPathCosts, multiplyDenominators,
    scaleRationals, writePathCosts, sumResourcePath, WordRAM.Std.fill, forRange, forUp, Stmt.NoRand]

end BuyAtBulkTight.Execution.ExactRational
