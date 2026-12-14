import BuyAtBulkTight.Solver.ExecutableOpeningArray
import BuyAtBulkTight.Solver.ExecutableOrderedPrices

set_option autoImplicit false

/-!
# The actual returned prices drive the next grid opening

The update records use the retained original triples and the masked prices
from the same ordered two-call execution. Their arithmetic agrees with the
existing sequential transition. Price bounds and saturation come from
that execution's proved excess response, rather than an extra update
promise.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableOrderedResponse

open WordRAM MinCostFlow.Scaling.Machine Sequential Sequential.IntegerUpdates
open ExecutableOrderedSplitLayout ExecutableOpeningArray

variable {n d : ℕ} {G : SimpleGraph (Fin n)} (dartOrder : G.Dart ≃ Fin d) (input : Request G)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance openingDecidableEq : DecidableEq (Fin n) := Classical.decEq _
local instance openingDecidableRel : DecidableRel G.Adj := Classical.decRel _
local instance openingPaths : Nonempty (G.Path input.source input.target) := ⟨input.path⟩

def updateEntries : List Entry := List.ofFn (fun v =>
  ⟨vertexRecord input.M input.opening input.buying input.rental v,
    (price dartOrder input solver coins v).toNat⟩)

def nextNumerator (K : ℕ) (v : Fin n) : ℕ :=
  updateNumerator K (openingUnits input.M input.opening v) (input.buying v).toNat
    (price dartOrder input solver coins v).toNat

def nextRecords (K : ℕ) : List ExecutableOrderedResourceArcs.VertexRecord :=
  List.ofFn (fun v => ⟨nextNumerator dartOrder input solver coins K v,
    (input.buying v).toNat, (input.rental v).toNat⟩)

theorem update_input_words : ExecutableOpeningArray.inputWords (updateEntries dartOrder input solver coins) =
    ExecutableOrderedResourceArcs.inputWords (vertexRecords input.M input.opening input.buying input.rental) := by
  simp only [ExecutableOpeningArray.inputWords, updateEntries, ExecutableOrderedResourceArcs.inputWords,
    vertexRecords, List.ofFn_eq_map, List.flatMap_map]

theorem update_price_words : priceWords (updateEntries dartOrder input solver coins) =
    List.ofFn (fun v => (price dartOrder input solver coins v).toNat) := by
  simp only [priceWords, updateEntries, List.map_ofFn, Function.comp_def]

theorem update_output_words (K : ℕ) : outputWords K (updateEntries dartOrder input solver coins) =
    ExecutableOrderedResourceArcs.inputWords (nextRecords dartOrder input solver coins K) := by
  simp only [outputWords, updateEntries, ExecutableOrderedResourceArcs.inputWords, nextRecords,
    List.ofFn_eq_map, List.flatMap_map, Entry.next, vertexRecord, nextNumerator]

theorem price_nonnegative (v : Fin n) : 0 ≤ price dartOrder input solver coins v := by
  have bound := (response dartOrder input solver coins).price_nonneg v
  rw [response_price] at bound
  exact_mod_cast bound

theorem price_le_buying (v : Fin n) : price dartOrder input solver coins v ≤ input.buying v := by
  have bound := (response dartOrder input solver coins).price_le v
  rw [response_price] at bound
  change (price dartOrder input solver coins v : ℝ) ≤ (input.buying v : ℝ) at bound
  exact_mod_cast bound

theorem price_units_le (v : Fin n) :
    (price dartOrder input solver coins v).toNat ≤ (input.buying v).toNat := by
  have bound := price_le_buying dartOrder input solver coins v
  omega

theorem Request.opening_value (input : Request G) (v : Fin n) :
    input.opening v = (openingUnits input.M input.opening v : ℝ) / input.M := by
  apply (eq_div_iff (by exact_mod_cast input.positive.ne' : (input.M : ℝ) ≠ 0)).mpr
  simpa only [mul_comm] using (openingUnits_cast input.positive input.opening input.grid v).symm

/-- The next stored numerator is exactly the update using this execution's
response. In particular, the existing saturation mask is retained. -/
theorem next_numerator_exact {K : ℕ} (positive : 0 < K) (v : Fin n) :
    update input.M (1 / (K : ℝ)) (input.opening v)
      ((response dartOrder input solver coins).price v / input.system.buying v) =
      (nextNumerator dartOrder input solver coins K v : ℝ) / input.M := by
  have buyingCast : ((input.buying v).toNat : ℝ) = (input.buying v : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (input.buying_nonnegative v)
  have priceCast : ((price dartOrder input solver coins v).toNat : ℝ) =
      (price dartOrder input solver coins v : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (price_nonnegative dartOrder input solver coins v)
  rw [response_price]
  change update input.M (1 / (K : ℝ)) (input.opening v)
    ((price dartOrder input solver coins v : ℝ) / (input.buying v : ℝ)) = _
  rw [input.opening_value v]
  simpa only [nextNumerator, buyingCast, priceCast] using
    update_exact input.positive positive (openingUnits input.M input.opening v)
      (input.buying v).toNat (price dartOrder input solver coins v).toNat

/-- One scalar envelope for the multiplication and upward division. -/
def updateScalar (M K B : ℕ) : ℕ :=
  10 + K + 2 * M + B + (K * B + B) + (2 * M * (K * B + B) + K * B)

theorem update_entries_fit (B K w : ℕ) (hb : ∀ v, (input.buying v).natAbs ≤ B)
    (ha : ∀ v, (input.rental v).natAbs ≤ B) (space : updateScalar input.M K B < 2 ^ w) :
    ∀ entry ∈ updateEntries dartOrder input solver coins, entry.Fits w K := by
  intro entry member
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp member
  have opening : openingUnits input.M input.opening v ≤ 2 * input.M := by
    have bound := (splitCapacity_bounds_for_perturbation G input.positive input.opening input.grid input.cap
      (.inl (v, false))).2
    change (openingUnits input.M input.opening v : ℤ) ≤ 2 * input.M at bound
    exact_mod_cast bound
  have buying : (input.buying v).toNat ≤ B := by have bound := hb v; omega
  have rental : (input.rental v).toNat ≤ B := by have bound := ha v; omega
  have priceBound := (price_units_le dartOrder input solver coins v).trans buying
  have sumBound := Nat.add_le_add (Nat.mul_le_mul_left K buying) priceBound
  have productBound := Nat.add_le_add (Nat.mul_le_mul opening sumBound) (Nat.mul_le_mul_left K buying)
  change openingUnits input.M input.opening v < 2 ^ w ∧ (input.buying v).toNat < 2 ^ w ∧
    (input.rental v).toNat < 2 ^ w ∧ (price dartOrder input solver coins v).toNat < 2 ^ w ∧
    ExecutableOpeningUpdate.Fits w K (openingUnits input.M input.opening v)
      (input.buying v).toNat (price dartOrder input solver coins v).toNat
  dsimp only [ExecutableOpeningUpdate.Fits, updateScalar] at *
  omega

/-- The exact integer update preserves the sharp bounded representation;
its saturation premise is supplied by the actual returned masked price. -/
theorem next_numerator_le {K : ℕ} (positive : 0 < K) (v : Fin n) :
    nextNumerator dartOrder input solver coins K v ≤ 2 * input.M := by
  have opening : openingUnits input.M input.opening v ≤ 2 * input.M := by
    have bound := (splitCapacity_bounds_for_perturbation G input.positive input.opening input.grid input.cap
      (.inl (v, false))).2
    change (openingUnits input.M input.opening v : ℤ) ≤ 2 * input.M at bound
    exact_mod_cast bound
  by_cases saturated : input.M ≤ openingUnits input.M input.opening v
  · have zero : price dartOrder input solver coins v = 0 := by simp only [price, saturated, ↓reduceIte]
    simpa only [nextNumerator, zero, Int.toNat_zero, updateNumerator_zero_price positive] using opening
  · exact (updateNumerator_le_twice positive (price_units_le dartOrder input solver coins v)).trans (by omega)

end BuyAtBulkTight.Solver.ExecutableOrderedResponse

#print axioms BuyAtBulkTight.Solver.ExecutableOrderedResponse.next_numerator_exact
#print axioms BuyAtBulkTight.Solver.ExecutableOrderedResponse.update_entries_fit
#print axioms BuyAtBulkTight.Solver.ExecutableOrderedResponse.next_numerator_le
