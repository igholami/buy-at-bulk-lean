import BuyAtBulkTight.Solver.ExecutableCandidateCost
import BuyAtBulkTight.Solver.ExecutableCostColumns

set_option autoImplicit false

/-! Direct memory interpretation of the cost scan's columns. These are
proof descriptions of the existing saved pointer/arc/rental cells; no
column array is built or traversed by a separate conversion algorithm. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableCandidateCost

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableSequential ExecutableSequentialLoop

local instance costLayoutDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance costLayoutDecidableRel {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance costLayoutPaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

def item (rentals : Fin h → ℕ) (table : ℕ) (mem : ℕ → ℕ) (v : Fin n) (i : Fin h) : ExecutableCostColumn.Item where
  flow := mem (table + i.val)
  rental := rentals i
  first := mem (mem (table + i.val) + 2 * v.val)
  second := mem (mem (table + i.val) + (2 * v.val + 1))
  rate := (family.rental i v).toNat

def items (rentals : Fin h → ℕ) (table : ℕ) (mem : ℕ → ℕ) (v : Fin n) : List ExecutableCostColumn.Item :=
  List.ofFn (item family rentals table mem v)

def columns (rentals : Fin h → ℕ) (table : ℕ) (mem : ℕ → ℕ) : List ExecutableCostColumns.Column :=
  List.ofFn (fun v => ⟨(family.buying v).toNat, items family rentals table mem v⟩)

theorem largestAmount_le (xs : List ExecutableCostColumn.Item) (bound : ℕ)
    (all : ∀ x ∈ xs, x.amount ≤ bound) : ExecutableCostColumn.largestAmount xs ≤ bound := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs induction =>
      exact max_le (all x List.mem_cons_self) (induction (fun y member => all y (List.mem_cons_of_mem x member)))

theorem amount_le_largest {xs : List ExecutableCostColumn.Item} {x : ExecutableCostColumn.Item}
    (member : x ∈ xs) : x.amount ≤ ExecutableCostColumn.largestAmount xs := by
  induction xs with
  | nil => simp at member
  | cons y ys induction =>
      rcases List.mem_cons.mp member with same | tail
      · subst x
        exact le_max_left _ _
      · exact (induction tail).trans (le_max_right _ _)

theorem largest_items (rentals : Fin h → ℕ) (table : ℕ) (mem : ℕ → ℕ) (v : Fin n) :
    ExecutableCostColumn.largestAmount (items family rentals table mem v) = maximumUnits (h := h) table mem v := by
  apply le_antisymm
  · apply largestAmount_le
    intro x member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact Finset.le_sup (f := fun i : Fin h => units table mem i v) (Finset.mem_univ i)
  · apply Finset.sup_le
    intro i _
    exact amount_le_largest (xs := items family rentals table mem v)
      (x := item family rentals table mem v i) (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem columns_value (rentals : Fin h → ℕ) (table : ℕ) (mem : ℕ → ℕ) :
    ExecutableCostColumns.value (columns family rentals table mem) = objective family table mem := by
  have each : ∀ v : Fin n,
      ExecutableCostColumns.Column.value ⟨(family.buying v).toNat, items family rentals table mem v⟩ =
        (family.buying v).toNat * maximumUnits (h := h) table mem v +
          ∑ i : Fin h, (family.rental i v).toNat * units table mem i v := by
    intro v
    simp only [ExecutableCostColumns.Column.value, ExecutableCostColumn.value, zero_le,
      max_eq_right, Nat.add_zero, largest_items]
    simp only [ExecutableCostColumn.rentalTotal, items, List.map_ofFn, List.sum_ofFn,
      Function.comp_def, item, ExecutableCostColumn.Item.amount, units]
  simp only [ExecutableCostColumns.value, columns, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  simp_rw [each]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun v i => (family.rental i v).toNat * units table mem i v)]
  rfl

theorem rentalTable_of_get {xs : List ExecutableCostColumn.Item} {mem : ℕ → ℕ} {base : ℕ}
    (read : ∀ k (within : k < xs.length), mem (base + 6 * k + 4) = xs[k].rental) :
    ExecutableCostColumn.rentalTable mem base xs := by
  induction xs generalizing base with
  | nil => trivial
  | cons x xs induction =>
      have head := read 0 (by simp)
      change mem (base + 4) = x.rental at head
      refine ⟨head, ?_⟩
      apply induction
      intro k within
      have next := read (k + 1) (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using within)
      simpa only [List.getElem_cons_succ, Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using next

theorem columnsStored_of_get {xs : List ExecutableCostColumns.Column} {w requests flows records vertex coefficient : ℕ}
    {mem : ℕ → ℕ}
    (each : ∀ k (within : k < xs.length), xs[k].items.length = requests ∧
      ListAt mem flows (xs[k].items.map ExecutableCostColumn.Item.flow) ∧
      ExecutableCostColumn.rentalTable mem records xs[k].items ∧
      (∀ item ∈ xs[k].items, item.Stored w (vertex + k) mem) ∧
      mem (coefficient + 3 * k + 1) = xs[k].buying ∧ xs[k].buying < 2 ^ w) :
    ExecutableCostColumns.Stored w requests flows records mem vertex coefficient xs := by
  induction xs generalizing vertex coefficient with
  | nil => trivial
  | cons x xs induction =>
      have head := each 0 (by simp)
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at head
      refine ⟨head.1, head.2.1, head.2.2.1, head.2.2.2.1, head.2.2.2.2.1, head.2.2.2.2.2, ?_⟩
      apply induction
      intro k within
      have tail := each (k + 1) (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using within)
      simpa only [List.getElem_cons_succ, Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using tail

theorem columns_stored (B w : ℕ) (rentals : Fin h → ℕ) {x : GridOpening (Fin n) c}
    {lower upper table records coefficient : ℕ} {mem : ℕ → ℕ}
    (stored : Snapshot family c solver coins x lower upper table mem)
    (initial : ∀ i, UnitFlow ((family.graphs i).Path (family.source i) (family.target i)))
    (buyingBound : ∀ v, (family.buying v).natAbs ≤ B)
    (rentalBound : ∀ i v, (family.rental i v).natAbs ≤ B)
    (rentalPointers : ∀ i : Fin h, mem (records + 6 * i.val + 4) = rentals i)
    (rentalAt : ∀ i, ListAt mem (rentals i) (List.ofFn (fun v => (family.rental i v).toNat)))
    (rentalBefore : ∀ i, rentals i + n ≤ upper)
    (buyingAt : ∀ v : Fin n, mem (coefficient + 3 * v.val + 1) = (family.buying v).toNat)
    (upperWord : upper < 2 ^ w) (MWord : c.denominator < 2 ^ w) (BWord : B < 2 ^ w) :
    ExecutableCostColumns.Stored w h table records mem 0 coefficient (columns family rentals table mem) := by
  apply columnsStored_of_get
  intro k within
  have within' : k < n := by simpa only [columns, List.length_ofFn] using within
  let v : Fin n := ⟨k, within'⟩
  simp only [columns, List.getElem_ofFn]
  change (items family rentals table mem v).length = h ∧
    ListAt mem table ((items family rentals table mem v).map ExecutableCostColumn.Item.flow) ∧
    ExecutableCostColumn.rentalTable mem records (items family rentals table mem v) ∧
    (∀ entry ∈ items family rentals table mem v, entry.Stored w (0 + k) mem) ∧
    mem (coefficient + 3 * k + 1) = (family.buying v).toNat ∧ (family.buying v).toNat < 2 ^ w
  refine ⟨List.length_ofFn, ?_, ?_, ?_, buyingAt v, ?_⟩
  · simp only [items, List.map_ofFn, Function.comp_def]
    intro j inside
    have inside' : j < h := by simpa only [List.length_ofFn] using inside
    simp only [List.getElem_ofFn, item]
  · apply rentalTable_of_get
    intro j inside
    have inside' : j < h := by simpa only [items, List.length_ofFn] using inside
    simpa only [items, List.getElem_ofFn, item] using rentalPointers ⟨j, inside'⟩
  · intro entry member
    simp only [Nat.zero_add]
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    have arcEnd := (stored i).2.1
    have rentEnd := rentalBefore i
    have useBound := (units_le family c solver coins stored initial i v).trans_lt MWord
    have rateBound : (family.rental i v).toNat < 2 ^ w := by have bound := rentalBound i v; omega
    have read := rentalAt i v.val (by simpa only [List.length_ofFn] using v.isLt)
    simp only [List.getElem_ofFn] at read
    refine ⟨rfl, rfl, read, ?_, ?_, useBound, rateBound⟩
    · change mem (table + i.val) + (2 * k + 1) < 2 ^ w
      omega
    · change rentals i + k < 2 ^ w
      omega
  · have bound := buyingBound v
    omega

end BuyAtBulkTight.Solver.ExecutableCandidateCost

#print axioms BuyAtBulkTight.Solver.ExecutableCandidateCost.columns_value
#print axioms BuyAtBulkTight.Solver.ExecutableCandidateCost.columns_stored
