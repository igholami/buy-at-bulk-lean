import BuyAtBulkTight.Execution.PathCostsMachine
import BuyAtBulkTight.Execution.RationalMassQuantile

/-!
# Literal rational path prices and bounds in the original resource input

The common denominator is taken once over resource prices. Each path numerator
is the sum written by the occurrence-scanning program. This proves both exact
rational cost and a polynomial encoded-input bound for the generated fractions,
so sorting those fractions does not hide an input-magnitude assumption.
-/

namespace BuyAtBulkTight.Execution.ExactRational

def resourcePathFraction (prices : List Fraction) (path : List Nat) : Fraction :=
  ⟨pathIntegerCost (scaledList prices) path, commonDenominator prices, commonDenominator_pos prices⟩

def resourcePathFractions (prices : List Fraction) (paths : List (List Nat)) : List Fraction :=
  paths.map (resourcePathFraction prices)

theorem resourcePathFraction_value (prices : List Fraction) (path : List Nat)
    (hvalid : ∀ i ∈ path, i < prices.length) :
    (resourcePathFraction prices path).value = (path.map fun i => (prices.getD i default).value).sum := by
  have hh := gatheredMass_sum_cast prices path 1 hvalid
  simp only [gatheredValues, Nat.cast_one, mul_one] at hh
  have hD : (0 : ℚ) < commonDenominator prices := by exact_mod_cast commonDenominator_pos prices
  apply (div_eq_iff hD.ne').mpr
  change ((path.map fun i => (scaledList prices).getD i 0).sum : ℚ) = _
  simpa only [mul_comm] using hh

theorem resourcePathFractions_numerators (prices : List Fraction) (paths : List (List Nat)) :
    numerators (resourcePathFractions prices paths) = pathCostArray (scaledList prices) paths := by
  simp only [numerators, resourcePathFractions, pathCostArray, List.map_map]
  rfl

theorem resourcePathFractions_denominators (prices : List Fraction) (paths : List (List Nat)) :
    denominators (resourcePathFractions prices paths) = List.replicate paths.length (commonDenominator prices) := by
  simp only [denominators, resourcePathFractions, List.map_map, Function.comp_def,
    resourcePathFraction, List.map_const']

theorem pathIntegerCost_le (prices : List Nat) (path : List Nat) (maximum : Nat)
    (hbounded : ∀ i ∈ path, prices.getD i 0 ≤ maximum) :
    pathIntegerCost prices path ≤ path.length * maximum := by
  have hh := List.sum_le_length_nsmul (pathIntegerValues prices path) maximum (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hbounded i hi)
  simpa only [pathIntegerCost, pathIntegerValues, List.length_map, Nat.nsmul_eq_mul] using hh

theorem normalizedPathCost_lt (prices : List Fraction) (path : List Nat)
    (hvalid : ∀ i ∈ path, i < prices.length) :
    pathIntegerCost (scaledList prices) path < 2 ^ (inputBits prices + path.length + 1) := by
  have hb : pathIntegerCost (scaledList prices) path ≤ path.length * 2 ^ inputBits prices :=
    pathIntegerCost_le _ _ _ (fun i hi => by
      have hp := hvalid i hi
      rw [List.getD_eq_getElem (scaledList prices) 0 (by simpa using hp)]
      exact (scaled_mem_lt_bits (List.getElem_mem (by simpa using hp))).le)
  have hl : path.length < 2 ^ (path.length + 1) :=
    (Nat.lt_succ_self _).trans Nat.lt_two_pow_self
  calc
    pathIntegerCost (scaledList prices) path ≤ path.length * 2 ^ inputBits prices := hb
    _ < 2 ^ (path.length + 1) * 2 ^ inputBits prices :=
      Nat.mul_lt_mul_of_pos_right hl (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem path_mem_length_le_flatten {paths : List (List Nat)} {path : List Nat} (hp : path ∈ paths) :
    path.length ≤ paths.flatten.length := by
  induction paths with
  | nil => simp at hp
  | cons first rest ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · have hh := ih hp
      simp only [List.flatten_cons, List.length_append]
      omega

def pathCostBitBound (prices : List Fraction) (paths : List (List Nat)) : Nat :=
  inputBits prices + paths.flatten.length + 1

theorem resourcePathFraction_numerator_bits (prices : List Fraction) (paths : List (List Nat))
    (hvalid : ∀ path ∈ paths, ∀ i ∈ path, i < prices.length) {path : List Nat} (hp : path ∈ paths) :
    binaryWidth (resourcePathFraction prices path).numerator ≤ pathCostBitBound prices paths := by
  have hl := path_mem_length_le_flatten hp
  have hh := (normalizedPathCost_lt prices path (hvalid path hp)).trans_le
    (Nat.pow_le_pow_right (by decide) (show inputBits prices + path.length + 1 ≤ pathCostBitBound prices paths by
      unfold pathCostBitBound
      omega))
  have hw := Nat.log_lt_of_lt_pow' (by unfold pathCostBitBound; omega) hh
  change Nat.log 2 (pathIntegerCost (scaledList prices) path) + 1 ≤ _
  omega

theorem resourcePathFraction_denominator_bits (prices : List Fraction) (paths : List (List Nat)) (path : List Nat) :
    binaryWidth (resourcePathFraction prices path).denominator ≤ pathCostBitBound prices paths := by
  have hD := commonDenominator_le_bits prices
  have hDI : commonDenominator prices ≤ 2 ^ inputBits prices :=
    hD.trans (Nat.pow_le_pow_right (by decide) (by unfold inputBits; omega))
  have hp : 2 ^ inputBits prices < 2 ^ (inputBits prices + 1) := by
    rw [pow_succ]
    have hpos : 0 < 2 ^ inputBits prices := by positivity
    omega
  have hw := Nat.log_lt_of_lt_pow' (by omega : inputBits prices + 1 ≠ 0) (hDI.trans_lt hp)
  change Nat.log 2 (commonDenominator prices) + 1 ≤ _
  unfold pathCostBitBound
  omega

theorem resourcePathFractions_bits (prices : List Fraction) (paths : List (List Nat))
    (hvalid : ∀ path ∈ paths, ∀ i ∈ path, i < prices.length) :
    inputBits (resourcePathFractions prices paths) ≤ 2 * paths.length * pathCostBitBound prices paths := by
  have hn : listBits (numerators (resourcePathFractions prices paths)) ≤
      paths.length * pathCostBitBound prices paths := by
    have hh := List.sum_le_length_nsmul
      ((numerators (resourcePathFractions prices paths)).map binaryWidth) (pathCostBitBound prices paths) (by
        intro x hx
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
        obtain ⟨path, hp, rfl⟩ := List.mem_map.mp hq
        exact resourcePathFraction_numerator_bits prices paths hvalid hp)
    simpa [listBits, numerators, resourcePathFractions] using hh
  have hd : listBits (denominators (resourcePathFractions prices paths)) ≤
      paths.length * pathCostBitBound prices paths := by
    have hh := List.sum_le_length_nsmul
      ((denominators (resourcePathFractions prices paths)).map binaryWidth) (pathCostBitBound prices paths) (by
        intro x hx
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
        obtain ⟨path, hp, rfl⟩ := List.mem_map.mp hq
        exact resourcePathFraction_denominator_bits prices paths path)
    simpa [listBits, denominators, resourcePathFractions] using hh
  unfold inputBits
  nlinarith

end BuyAtBulkTight.Execution.ExactRational
