import BuyAtBulkTight.Tariff.LayerPipelineSegment
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.RAM.FrameStatic

/-! Executed segment address generation for the graph-wide cloning loop.
Only registers zero through two carry outer state: current vertex, vertex
count, and commodity count. No scalar computation is hidden in the headers. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.GraphLayers
open OAI.Optimization.LinearProgramming RAM RAM.Block RAM.Call RAM.Tape

def sourceBase (h v : ℕ) : ℕ := 6+v*h
def flagBase (h v : ℕ) : ℕ := 128+v*h
def sortedBase (V h v : ℕ) : ℕ := 6+V*h+v*(h+1)^2
def copyBase (V h v : ℕ) : ℕ := LayerSegment.proportionBase (sortedBase V h v) h

def headers : HeaderPlan 20 :=
  [(10, .reg 2), (11, 6+.reg 0*.reg 2), (12, 128+.reg 0*.reg 2),
    (13, 6+.reg 1*.reg 2+.reg 0*(.reg 2+1)*(.reg 2+1)), (14, 1)]
def headerBlock : Block := HeaderPlan.code 20 headers

def headerBound (A : ℕ) : ℕ := 10000*(A+1)^4

theorem header_cost_le (env : Fin 20 → ℕ) (A : ℕ)
    (h0 : env 0 ≤ A) (h1 : env 1 ≤ A) (h2 : env 2 ≤ A) :
    headers.cost env ≤ headerBound A := by
  have bound : headers.cost env ≤ headers.cost (fun _ => A) := by
    simp [headers, HeaderPlan.cost, AddressTerm.cost, AddressTerm.value,
      AddressOp.cost, AddressOp.value]
    gcongr
  refine bound.trans ?_
  simp [headers, HeaderPlan.cost, AddressTerm.cost, AddressTerm.value,
    AddressOp.cost, AddressOp.value, headerBound]
  nlinarith [Nat.zero_le (A^2), Nat.zero_le (A^3), Nat.zero_le (A^4)]

theorem header_correct (m : Memory ℚ) (B V h v : ℕ) (safe : Bounded B m)
    (current : m.index 0 = v) (vertices : m.index 1 = V) (commodities : m.index 2 = h)
    (within : v ≤ V) :
    ∃ cost t, Eval (Bounded B) headerBlock m cost t ∧ cost ≤ headerBound (V+h) ∧
      t.data = m.data ∧ t.index 10 = h ∧ t.index 11 = sourceBase h v ∧
      t.index 12 = flagBase h v ∧ t.index 13 = sortedBase V h v ∧ t.index 14 = 1 ∧
      (∀ j, j < 3 → t.index j = m.index j) ∧
      ∀ j, 128 ≤ j → t.index j = m.index j := by
  let env : Fin 20 → ℕ := fun i => m.index i
  obtain ⟨t, cost, run, count, data, words⟩ := HeaderPlan.correct
    (P := fun q : ℚ => ratBits q ≤ B) headers 20 (by decide) m env (fun _ => rfl) safe
  change Eval (Bounded B) headerBlock m cost t at run
  refine ⟨cost, t, run, count.trans (header_cost_le env (V+h) ?_ ?_ ?_), data,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [env]; rw [current]; omega
  · dsimp [env]; rw [vertices]; omega
  · dsimp [env]; rw [commodities]; omega
  · simpa [headers, HeaderPlan.output, AddressTerm.value, AddressOp.value, env, commodities] using words 10
  · simpa [headers, HeaderPlan.output, AddressTerm.value, AddressOp.value, env, current,
      commodities, sourceBase] using words 11
  · simpa [headers, HeaderPlan.output, AddressTerm.value, AddressOp.value, env, current,
      commodities, flagBase] using words 12
  · simpa [headers, HeaderPlan.output, AddressTerm.value, AddressOp.value, env, current,
      vertices, commodities, sortedBase, pow_two, Nat.mul_assoc] using words 13
  · simpa [headers, HeaderPlan.output, AddressTerm.value] using words 14
  · intro j low
    exact run.low_index_frame (by decide) low
  · intro j high
    exact run.index_frame (by decide) high

end BuyAtBulkTight.Tariff.RationalMachine.GraphLayers

#print axioms BuyAtBulkTight.Tariff.RationalMachine.GraphLayers.header_correct
