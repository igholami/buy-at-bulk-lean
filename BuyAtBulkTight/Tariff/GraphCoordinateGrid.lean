import BuyAtBulkTight.Tariff.GraphOpeningCoordinate
import BuyAtBulkTight.Tariff.RectCounter
import BuyAtBulkTight.Tariff.IndexCellFrame

/-! A common rectangular traversal for materializing every node coordinate
and every opening coordinate. Both modes use the proved physical kernels. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates
open OAI.Optimization.LinearProgramming RAM RAM.Block

def rows : Mode → ℕ → ℕ
  | .product, h => h
  | .difference, _ => 1

def base : Mode → ℕ → ℕ → ℕ
  | .product => nodeBase
  | .difference => openingBase

def entries (mode : Mode) (V h : ℕ) : ℕ := V*rows mode h*(h+1)
def address (mode : Mode) (V h v i j : ℕ) : ℕ := base mode V h+RectCounter.rank (rows mode h) (h+1) v i j

noncomputable def value {V h : ℕ} (mode : Mode) (z : Fin V → Fin h → ℚ) (v : Fin V) :
    Fin (rows mode h) → Fin (h+1) → ℚ :=
  match mode with
  | .product => fun i j => RationalCopies.proportion (z v) i (copyAt j)*z v i
  | .difference => fun _ j => RationalCopies.width (z v) (copyAt j)

def coordinateBlock : Mode → Block
  | .product => nodeBlock
  | .difference => openingBlock

theorem base_lower (mode : Mode) (V h : ℕ) : nodeBase V h ≤ base mode V h := by
  cases mode <;> dsimp [base, openingBase] <;> omega

theorem base_low (mode : Mode) (V h : ℕ) : 3 ≤ base mode V h := by
  have nodeLow : 3 ≤ nodeBase V h := by unfold nodeBase GraphLayers.sortedBase; omega
  exact nodeLow.trans (base_lower mode V h)

theorem address_range (mode : Mode) {V h : ℕ} (v : Fin V) (i : Fin (rows mode h)) (j : Fin (h+1)) :
    base mode V h ≤ address mode V h v i j ∧ address mode V h v i j < base mode V h+entries mode V h := by
  have less := RectCounter.rank_lt v.isLt i.isLt j.isLt
  unfold address entries
  omega

theorem coordinateBlock_correct {V h : ℕ} {z : Fin V → Fin h → ℚ} {B : ℕ}
    {initial m : Memory ℚ} (sources : Sources z B initial) (stable : Stable V h B initial m)
    (mode : Mode) (v : Fin V) (i : Fin (rows mode h)) (j : Fin (h+1))
    (current : m.index 0 = v.val) (vertices : m.index 1 = V) (commodities : m.index 2 = h)
    (commodity : m.index 3 = i.val) (copy : m.index 4 = j.val) :
    ∃ cost final, Eval (Bounded (workBits B)) (coordinateBlock mode) m cost final ∧ cost ≤ coordinateBound V h ∧
      final.data (address mode V h v i j) = value mode z v i j ∧
      (∀ k, 3 ≤ k → k ≠ address mode V h v i j → final.data k = m.data k) ∧
      (∀ k, k < 5 → final.index k = m.index k) ∧ final.index 9 = m.index 9 ∧ final.index 11 = m.index 11 := by
  cases mode with
  | product =>
    obtain ⟨cost, final, run, count, output, frame, low, nine⟩ :=
      nodeBlock_correct sources stable v i j current vertices commodities commodity copy
    refine ⟨cost, final, run, count, ?_, ?_, low, nine, run.cell_index_frame (by decide)⟩
    · simpa only [address, base, rows, RectCounter.rank, nodeAddress, value, Nat.add_assoc] using output
    · simpa only [address, base, rows, RectCounter.rank, nodeAddress, Nat.add_assoc] using frame
  | difference =>
    have i0 : i.val = 0 := by have := i.isLt; change i.val < 1 at this; omega
    have location : address .difference V h v i j = openingAddress V h v j := by
      simp only [address, base, rows, RectCounter.rank, i0, Nat.mul_one, Nat.add_zero, openingAddress, Nat.add_assoc]
    obtain ⟨cost, final, run, count, output, frame, low, nine⟩ :=
      openingBlock_correct sources stable v j current vertices commodities (commodity.trans i0) copy
    refine ⟨cost, final, run, count, ?_, ?_, low, nine, run.cell_index_frame (by decide)⟩
    · simpa only [location, value] using output
    · simpa only [location] using frame

structure GridInvariant {V h : ℕ} (mode : Mode) (z : Fin V → Fin h → ℚ) (B : ℕ)
    (initial : Memory ℚ) (remaining : ℕ) (s : Memory ℚ) : Prop where
  safe : Bounded (workBits B) s
  remaining_le : remaining ≤ entries mode V h
  vertex_le : s.index 0 ≤ V
  row_lt : s.index 3 < rows mode h
  copy_lt : s.index 4 < h+1
  vertices : s.index 1 = V
  commodities : s.index 2 = h
  copy_count : s.index 9 = h+1
  row_count : s.index 11 = rows mode h
  cursor : RectCounter.rank (rows mode h) (h+1) (s.index 0) (s.index 3) (s.index 4) = entries mode V h-remaining
  data_frame : ∀ k, 3 ≤ k → (k < base mode V h ∨ base mode V h+entries mode V h ≤ k) →
    s.data k = initial.data k
  output : ∀ (v : Fin V) (i : Fin (rows mode h)) (j : Fin (h+1)),
    RectCounter.rank (rows mode h) (h+1) v i j < entries mode V h-remaining →
    s.data (address mode V h v i j) = value mode z v i j

theorem GridInvariant.stable {V h : ℕ} {z : Fin V → Fin h → ℚ} {mode : Mode} {B remaining : ℕ}
    {source initial s : Memory ℚ} (old : Stable V h B source initial)
    (inv : GridInvariant mode z B initial remaining s) : Stable V h B source s := by
  refine ⟨inv.safe, ?_⟩
  intro k low before
  rw [inv.data_frame k low (Or.inl (before.trans_le (base_lower mode V h)))]
  exact old.source_frame k low before

end BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates

#print axioms BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates.coordinateBlock_correct
