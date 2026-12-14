import BuyAtBulkTight.Tariff.GraphLayerProgram
import BuyAtBulkTight.Tariff.BinaryCoordinate

/-! Address generation for materialized clone-node and clone-opening
coordinates. The source arrays are the actual graph-layer program output. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates
open OAI.Optimization.LinearProgramming RAM RAM.Block RAM.Call RAM.Tape
open GraphLayers

abbrev Mode := BinaryCoordinate.Mode

def nodeBase (V h : ℕ) : ℕ := sortedBase V h V
def nodeAddress (V h v i j : ℕ) : ℕ := nodeBase V h+(v*h+i)*(h+1)+j
def openingBase (V h : ℕ) : ℕ := nodeBase V h+V*h*(h+1)
def openingAddress (V h v j : ℕ) : ℕ := openingBase V h+v*(h+1)+j

def leftAddress : Mode → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | .product, _, h, v, i, _ => sourceBase h v+i
  | .difference, V, h, v, _, j => sortedBase V h v+(j-1)

def rightAddress : Mode → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | .product, V, h, v, i, j => copyBase V h v+i*(h+1)+j
  | .difference, V, h, v, _, j => sortedBase V h v+j

def destination : Mode → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | .product, V, h, v, i, j => nodeAddress V h v i j
  | .difference, V, h, v, _, j => openingAddress V h v j

def headers : Mode → HeaderPlan 20
  | .product =>
    [(6, 6+.reg 0*.reg 2+.reg 3),
     (7, 6+.reg 1*.reg 2+.reg 0*(.reg 2+1)*(.reg 2+1)+.reg 2+1+.reg 3*(.reg 2+1)+.reg 4),
     (8, 6+.reg 1*.reg 2+.reg 1*(.reg 2+1)*(.reg 2+1)+(.reg 0*.reg 2+.reg 3)*(.reg 2+1)+.reg 4),
     (5, 0)]
  | .difference =>
    [(6, 6+.reg 1*.reg 2+.reg 0*(.reg 2+1)*(.reg 2+1)+(.binary .minus (.reg 4) 1)),
     (7, 6+.reg 1*.reg 2+.reg 0*(.reg 2+1)*(.reg 2+1)+.reg 4),
     (8, 6+.reg 1*.reg 2+.reg 1*(.reg 2+1)*(.reg 2+1)+.reg 1*.reg 2*(.reg 2+1)+.reg 0*(.reg 2+1)+.reg 4),
     (5, 0)]

def headerBlock (mode : Mode) : Block := HeaderPlan.code 20 (headers mode)
def headerBound (A : ℕ) : ℕ := 100000*(A+1)^5

theorem header_cost_le (mode : Mode) (env : Fin 20 → ℕ) (A : ℕ)
    (bounds : ∀ j : Fin 20, j.val < 5 → env j ≤ A) :
    (headers mode).cost env ≤ headerBound A := by
  have h0 := bounds 0 (by decide)
  have h1 := bounds 1 (by decide)
  have h2 := bounds 2 (by decide)
  have h3 := bounds 3 (by decide)
  have h4 := bounds 4 (by decide)
  have bound : (headers mode).cost env ≤ (headers mode).cost (fun _ => A) := by
    cases mode <;> simp [headers, HeaderPlan.cost, AddressTerm.cost, AddressTerm.value,
      AddressOp.cost, AddressOp.value] <;> gcongr
  refine bound.trans ?_
  cases mode <;> simp [headers, HeaderPlan.cost, AddressTerm.cost, AddressTerm.value,
    AddressOp.cost, AddressOp.value, headerBound] <;>
    nlinarith [Nat.zero_le (A^2), Nat.zero_le (A^3), Nat.zero_le (A^4), Nat.zero_le (A^5), Nat.sub_le A 1]

theorem header_correct (mode : Mode) (m : Memory ℚ) (B V h v i j A : ℕ)
    (safe : Bounded B m) (current : m.index 0 = v) (vertices : m.index 1 = V)
    (commodities : m.index 2 = h) (commodity : m.index 3 = i) (copy : m.index 4 = j)
    (bounds : v ≤ A ∧ V ≤ A ∧ h ≤ A ∧ i ≤ A ∧ j ≤ A) :
    ∃ cost t, Eval (Bounded B) (headerBlock mode) m cost t ∧ cost ≤ headerBound A ∧
      t.data = m.data ∧ t.index 6 = leftAddress mode V h v i j ∧
      t.index 7 = rightAddress mode V h v i j ∧ t.index 8 = destination mode V h v i j ∧
      t.index 5 = 0 ∧ t.index 9 = m.index 9 ∧ (∀ k, k < 5 → t.index k = m.index k) ∧
      ∀ k, 128 ≤ k → t.index k = m.index k := by
  let env : Fin 20 → ℕ := fun k => m.index k
  obtain ⟨t, cost, run, count, data, words⟩ := HeaderPlan.correct
    (P := fun q : ℚ => ratBits q ≤ B) (headers mode) 20 (by decide) m env (fun _ => rfl) safe
  change Eval (Bounded B) (headerBlock mode) m cost t at run
  have small (k : Fin 20) (hk : k.val < 5) : env k ≤ A := by
    have cases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 := by omega
    rcases cases with eq | eq | eq | eq | eq <;>
      simp only [env, eq, current, vertices, commodities, commodity, copy] <;> omega
  refine ⟨cost, t, run, count.trans (header_cost_le mode env A small), data, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases mode <;> simpa [headers, HeaderPlan.output, AddressTerm.value, AddressOp.value,
      env, current, vertices, commodities, commodity, copy, leftAddress, sourceBase,
      sortedBase, pow_two, Nat.mul_assoc] using words 6
  · cases mode <;> simpa [headers, HeaderPlan.output, AddressTerm.value, AddressOp.value,
      env, current, vertices, commodities, commodity, copy, rightAddress, copyBase,
      LayerSegment.proportionBase, sortedBase, pow_two, Nat.mul_assoc] using words 7
  · cases mode <;> simpa [headers, HeaderPlan.output, AddressTerm.value, AddressOp.value,
      env, current, vertices, commodities, commodity, copy, destination, nodeAddress,
      openingAddress, nodeBase, openingBase, sortedBase, pow_two, Nat.mul_assoc] using words 8
  · cases mode <;> simpa [headers, HeaderPlan.output, AddressTerm.value] using words 5
  · cases mode <;> simpa [headers, HeaderPlan.output, env] using words 9
  · intro k low
    exact run.low_index_frame (by cases mode <;> decide) low
  · intro k high
    exact run.index_frame (by cases mode <;> decide) high

end BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates

#print axioms BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates.header_correct
