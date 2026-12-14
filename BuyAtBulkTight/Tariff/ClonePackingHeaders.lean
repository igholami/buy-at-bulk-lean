import BuyAtBulkTight.Tariff.CloneAssemblyLayout
import BuyAtBulkTight.Tariff.CopyPairKernel

/-! Address generation for copying the already computed ordinary-node and
proportion coordinates into the compact-flow array layout. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.ClonePacking
open OAI.Optimization.LinearProgramming RAM RAM.Block RAM.Call RAM.Tape
open CloneAssembly

def headers : HeaderPlan 20 :=
  [(6, 6+.reg 1*.reg 2+.reg 0*(.reg 2+1)*(.reg 2+1)+.reg 2+1+.reg 3*(.reg 2+1)+.reg 4),
   (7, .reg 17+.reg 3*.reg 18+.reg 0*(.reg 2+1)+.reg 4),
   (8, 6+.reg 1*.reg 2+.reg 1*(.reg 2+1)*(.reg 2+1)+(.reg 0*.reg 2+.reg 3)*(.reg 2+1)+.reg 4),
   (12, .reg 16+.reg 3*.reg 18+.reg 0*(.reg 2+1)+.reg 4)]

def headerBlock : Block := HeaderPlan.code 20 headers
def headerBound (A : ℕ) : ℕ := 1000000*(A+1)^5

theorem header_cost_le (env : Fin 20 → ℕ) (A : ℕ)
    (bounds : ∀ j : Fin 20, j.val < 5 ∨ 16 ≤ j.val ∧ j.val ≤ 18 → env j ≤ A) :
    headers.cost env ≤ headerBound A := by
  have h0 := bounds 0 (by decide)
  have h1 := bounds 1 (by decide)
  have h2 := bounds 2 (by decide)
  have h3 := bounds 3 (by decide)
  have h4 := bounds 4 (by decide)
  have h16 := bounds 16 (by decide)
  have h17 := bounds 17 (by decide)
  have h18 := bounds 18 (by decide)
  have bound : headers.cost env ≤ headers.cost (fun _ => A) := by
    simp [headers, HeaderPlan.cost, AddressTerm.cost, AddressTerm.value, AddressOp.cost, AddressOp.value]
    gcongr
  refine bound.trans ?_
  simp [headers, HeaderPlan.cost, AddressTerm.cost, AddressTerm.value, AddressOp.cost, AddressOp.value, headerBound]
  ring_nf
  omega

theorem header_correct (m : Memory ℚ) (B V h T v i j A : ℕ) (safe : Bounded B m)
    (current : m.index 0 = v) (vertices : m.index 1 = V) (commodities : m.index 2 = h)
    (commodity : m.index 3 = i) (copy : m.index 4 = j)
    (nodeBase : m.index 16 = nodesBase V h T) (proportionBase : m.index 17 = qBase V h T)
    (cloneCount : m.index 18 = clones V h T)
    (bounds : v ≤ A ∧ V ≤ A ∧ h ≤ A ∧ i ≤ A ∧ j ≤ A ∧
      nodesBase V h T ≤ A ∧ qBase V h T ≤ A ∧ clones V h T ≤ A) :
    ∃ cost t, Eval (Bounded B) headerBlock m cost t ∧ cost ≤ headerBound A ∧ t.data = m.data ∧
      t.index 6 = GraphLayers.copyBase V h v+i*(h+1)+j ∧
      t.index 7 = qAddress V h T i (ordinaryIndex h v j) ∧
      t.index 8 = GraphCoordinates.nodeAddress V h v i j ∧
      t.index 12 = CloneAssembly.nodeAddress V h T i (ordinaryIndex h v j) ∧
      (∀ k, k < 6 → t.index k = m.index k) ∧
      (∀ k, 9 ≤ k → k < 20 → k ≠ 12 → t.index k = m.index k) ∧
      (∀ k, 128 ≤ k → t.index k = m.index k) := by
  let env : Fin 20 → ℕ := fun k => m.index k
  obtain ⟨t, cost, run, count, data, words⟩ := HeaderPlan.correct
    (P := fun q : ℚ => ratBits q ≤ B) headers 20 (by decide) m env (fun _ => rfl) safe
  change Eval (Bounded B) headerBlock m cost t at run
  have small (k : Fin 20) (hk : k.val < 5 ∨ 16 ≤ k.val ∧ k.val ≤ 18) : env k ≤ A := by
    have cases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨
        k.val = 16 ∨ k.val = 17 ∨ k.val = 18 := by omega
    rcases cases with eq | eq | eq | eq | eq | eq | eq | eq <;>
      simp only [env, eq, current, vertices, commodities, commodity, copy, nodeBase, proportionBase, cloneCount] <;> omega
  refine ⟨cost, t, run, count.trans (header_cost_le env A small), data, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [headers, HeaderPlan.output, AddressTerm.value, AddressOp.value, env, current,
      vertices, commodities, commodity, copy, GraphLayers.copyBase, LayerSegment.proportionBase,
      GraphLayers.sortedBase, pow_two, Nat.mul_assoc] using words 6
  · simpa [headers, HeaderPlan.output, AddressTerm.value, AddressOp.value, env, current,
      vertices, commodities, commodity, copy, proportionBase, cloneCount,
      qAddress, ordinaryIndex, Nat.add_assoc] using words 7
  · simpa [headers, HeaderPlan.output, AddressTerm.value, AddressOp.value, env, current,
      vertices, commodities, commodity, copy, GraphCoordinates.nodeAddress, GraphCoordinates.nodeBase,
      GraphLayers.sortedBase, pow_two, Nat.mul_assoc] using words 8
  · simpa [headers, HeaderPlan.output, AddressTerm.value, AddressOp.value, env, current,
      vertices, commodities, commodity, copy, nodeBase, cloneCount,
      CloneAssembly.nodeAddress, ordinaryIndex, Nat.add_assoc] using words 12
  · intro k low
    exact run.low_index_frame (by decide) low
  · intro k low high different
    let key : Fin 20 := ⟨k,high⟩
    have ne6 : key ≠ 6 := by intro eq; have := congrArg Fin.val eq; dsimp [key] at this; omega
    have ne7 : key ≠ 7 := by intro eq; have := congrArg Fin.val eq; dsimp [key] at this; omega
    have ne8 : key ≠ 8 := by intro eq; have := congrArg Fin.val eq; dsimp [key] at this; omega
    have ne12 : key ≠ 12 := by intro eq; have := congrArg Fin.val eq; dsimp [key] at this; omega
    simpa [headers, HeaderPlan.output, ne6, ne7, ne8, ne12, env, key] using words key
  · intro k high
    exact run.index_frame (by decide) high

end BuyAtBulkTight.Tariff.RationalMachine.ClonePacking

#print axioms BuyAtBulkTight.Tariff.RationalMachine.ClonePacking.header_correct
