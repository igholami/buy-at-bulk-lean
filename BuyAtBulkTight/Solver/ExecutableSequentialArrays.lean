import BuyAtBulkTight.Solver.ExecutableSequentialRefinement
import BuyAtBulkTight.Solver.ExecutableRentalRefresh
import BuyAtBulkTight.Solver.ExecutableDiscountArray

set_option autoImplicit false

/-! Exact coefficient-array representations for the outer sequential
state, request-row refresh, and between-sweep discount. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequential

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableOrderedResponse
open ExecutableOrderedSplitLayout ExecutableOrderedResourceArcs

local instance arraysDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance arraysDecidableRel {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

variable {n h : ℕ} (family : Family n h) (c : Parameters)

local instance arraysPaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

theorem grid_value (x : GridOpening (Fin n) c) (v : Fin n) :
    x.value v = (openingUnits c.denominator x.value v : ℝ) / c.denominator := by
  apply (eq_div_iff (by exact_mod_cast c.positive.ne' : (c.denominator : ℝ) ≠ 0)).mpr
  simpa only [mul_comm] using (openingUnits_cast c.positive x.value x.grid v).symm

theorem grid_units_eq (x : GridOpening (Fin n) c) (v : Fin n) (a : ℕ)
    (value : x.value v = (a : ℝ) / c.denominator) :
    openingUnits c.denominator x.value v = a := by
  have same : (openingUnits c.denominator x.value v : ℝ) = (a : ℝ) := by
    rw [openingUnits_cast c.positive x.value x.grid, value]
    have positive : (c.denominator : ℝ) ≠ 0 := by exact_mod_cast c.positive.ne'
    field_simp
  exact_mod_cast same

def Family.records (x : GridOpening (Fin n) c) (row : Fin n → ℤ) : List VertexRecord :=
  vertexRecords c.denominator x.value family.buying row

theorem records_length (x : GridOpening (Fin n) c) (row : Fin n → ℤ) :
    (family.records c x row).length = n := List.length_ofFn

def Family.refreshEntries (x : GridOpening (Fin n) c) (row : Fin n → ℤ) (i : Fin h) :
    List ExecutableRentalRefresh.Entry := List.ofFn (fun v =>
  ⟨vertexRecord c.denominator x.value family.buying row v, (family.rental i v).toNat⟩)

theorem refresh_input (x : GridOpening (Fin n) c) (row : Fin n → ℤ) (i : Fin h) :
    ExecutableRentalRefresh.inputWords (family.refreshEntries c x row i) =
      inputWords (family.records c x row) := by
  simp only [ExecutableRentalRefresh.inputWords, Family.refreshEntries, inputWords, Family.records,
    vertexRecords, List.ofFn_eq_map, List.flatMap_map]

theorem refresh_row (x : GridOpening (Fin n) c) (row : Fin n → ℤ) (i : Fin h) :
    ExecutableRentalRefresh.rentalWords (family.refreshEntries c x row i) =
      List.ofFn (fun v => (family.rental i v).toNat) := by
  simp only [ExecutableRentalRefresh.rentalWords, Family.refreshEntries, List.map_ofFn, Function.comp_def]

theorem refresh_output (x : GridOpening (Fin n) c) (row : Fin n → ℤ) (i : Fin h) :
    ExecutableRentalRefresh.outputWords (family.refreshEntries c x row i) =
      inputWords (family.records c x (family.rental i)) := by
  simp only [ExecutableRentalRefresh.outputWords, Family.refreshEntries, inputWords, Family.records,
    vertexRecords, List.ofFn_eq_map, List.flatMap_map, ExecutableRentalRefresh.Entry.next, vertexRecord]

theorem refresh_fits (x : GridOpening (Fin n) c) (row : Fin n → ℤ) (i : Fin h)
    (B w : ℕ) (buying : ∀ v, (family.buying v).natAbs ≤ B)
    (rental : ∀ v, (family.rental i v).natAbs ≤ B)
    (space : 2 * c.denominator + B < 2 ^ w) :
    ∀ entry ∈ family.refreshEntries c x row i, entry.Fits w := by
  intro entry member
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp member
  have bounded := (x.numerator_bounds c v _ (grid_value c x v)).2
  have buyingBound := buying v
  have rentalBound := rental v
  change openingUnits c.denominator x.value v < 2 ^ w ∧
    (family.buying v).toNat < 2 ^ w ∧ (family.rental i v).toNat < 2 ^ w
  omega

/-- The exact triples written by the stored-price step represent the
next opening of the same designated ordered oracle. -/
theorem next_records (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
    {K : ℕ} (positive : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (i : Fin h) (x : GridOpening (Fin n) c) :
    nextRecords (family.dartOrder i) (family.gridRequest c i x) solver coins K =
      family.records c
        (family.system.nextOpening c (family.oracle c.denominator c.positive solver coins) i x)
        (family.rental i) := by
  apply congrArg List.ofFn
  funext v
  have units := grid_units_eq c
    (family.system.nextOpening c (family.oracle c.denominator c.positive solver coins) i x) v _
    (nextOpening_value family c solver coins positive eta i x v)
  change VertexRecord.mk (nextNumerator (family.dartOrder i) (family.gridRequest c i x) solver coins K v)
    (family.buying v).toNat (family.rental i v).toNat =
    VertexRecord.mk _ (family.buying v).toNat (family.rental i v).toNat
  rw [units]

/-- The fixed discount pass writes the canonical numerators of the
discounted semantic state, without a new opening choice. -/
theorem discount_output {K : ℕ} (positive : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (x : GridOpening (Fin n) c) (row : Fin n → ℤ) :
    ExecutableDiscountArray.outputWords K (family.records c x row) =
      inputWords (family.records c (x.discounted c) row) := by
  have same : (family.records c x row).map (ExecutableDiscountArray.next K) =
      family.records c (x.discounted c) row := by
    simp only [Family.records, vertexRecords, List.map_ofFn, Function.comp_def]
    apply congrArg List.ofFn
    funext v
    have units := grid_units_eq c (x.discounted c) v _
      (x.discounted_integer_value c positive eta v _ (grid_value c x v))
    change VertexRecord.mk _ (family.buying v).toNat (row v).toNat =
      VertexRecord.mk _ (family.buying v).toNat (row v).toNat
    rw [units]
    rfl
  simpa only [inputWords, List.flatMap_map, ExecutableDiscountArray.outputWords] using
    congrArg inputWords same

def discountScalar (M K B : ℕ) : ℕ := 10 + K + 2 * M + B + 2 * M * (K - 1) + K

theorem discount_fits (x : GridOpening (Fin n) c) (row : Fin n → ℤ)
    (B K w : ℕ) (buying : ∀ v, (family.buying v).natAbs ≤ B)
    (rental : ∀ v, (row v).natAbs ≤ B) (space : discountScalar c.denominator K B < 2 ^ w) :
    ∀ entry ∈ family.records c x row, ExecutableDiscountArray.Fits w K entry := by
  intro entry member
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp member
  have bounded := (x.numerator_bounds c v _ (grid_value c x v)).2
  have buyingBound := buying v
  have rentalBound := rental v
  have product := Nat.mul_le_mul_right (K - 1) bounded
  change openingUnits c.denominator x.value v < 2 ^ w ∧
    (family.buying v).toNat < 2 ^ w ∧ (row v).toNat < 2 ^ w ∧
    1 < 2 ^ w ∧ openingUnits c.denominator x.value v * (K - 1) + K < 2 ^ w
  dsimp only [discountScalar] at space
  omega

end BuyAtBulkTight.Solver.ExecutableSequential

#print axioms BuyAtBulkTight.Solver.ExecutableSequential.next_records
#print axioms BuyAtBulkTight.Solver.ExecutableSequential.discount_output
