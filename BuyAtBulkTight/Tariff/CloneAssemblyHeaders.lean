import BuyAtBulkTight.Tariff.CloneAssemblyLayout

/-! Counted address setup for complete clone assembly. The terminal count is
read from its actual original index-bank input cell, beyond the sort flags.
The packed-array addresses depend only on the three input dimensions. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.CloneAssembly
open OAI.Optimization.LinearProgramming RAM RAM.Block RAM.Call RAM.Tape

theorem workspaceEnd_formula (V h : ℕ) : GraphClone.workspaceEnd V h =
    6+V*h+2*V*(h+1)*(h+1) := by
  unfold GraphClone.workspaceEnd GraphCoordinates.openingBase GraphCoordinates.nodeBase GraphLayers.sortedBase
  ring

def terminalCountHeaders : HeaderPlan 20 := [(5, 128+.reg 1*.reg 2)]
def readTerminalCount : Block := .seq (HeaderPlan.code 20 terminalCountHeaders) (.op (.addrLoad 5 5))

theorem readTerminalCount_correct (m : Memory ℚ) (B V h T : ℕ) (safe : Bounded B m)
    (vertices : m.index 1 = V) (commodities : m.index 2 = h)
    (stored : m.index (GraphLayers.flagBase h V) = T) :
    ∃ cost t, Eval (Bounded B) readTerminalCount m cost t ∧
      cost ≤ 1000*(V+h+1)^3 ∧ t.data = m.data ∧ t.index 5 = T ∧
      t.index 1 = V ∧ t.index 2 = h := by
  let env : Fin 20 → ℕ := fun k => m.index k
  obtain ⟨u, cost, run, count, data, words⟩ := HeaderPlan.correct
    (P := fun q : ℚ => ratBits q ≤ B) terminalCountHeaders 20 (by decide) m env (fun _ => rfl) safe
  change Eval (Bounded B) (HeaderPlan.code 20 terminalCountHeaders) m cost u at run
  have fifth : u.index 5 = GraphLayers.flagBase h V := by
    simpa [terminalCountHeaders, HeaderPlan.output, AddressTerm.value, AddressOp.value,
      env, vertices, commodities, GraphLayers.flagBase] using words 5
  have frame (k : ℕ) (high : 128 ≤ k) : u.index k = m.index k :=
    run.index_frame (by decide : (HeaderPlan.code 20 terminalCountHeaders).indexWritesBelow 128 = true) high
  have read : u.index (u.index 5) = T := by
    rw [fifth, frame _ (by unfold GraphLayers.flagBase; omega), stored]
  have load := indexLoad u run.safe_end 5 5
  refine ⟨cost+1, u.putIndex 5 T, ?_, ?_, data, ?_, ?_, ?_⟩
  · simpa only [readTerminalCount, read] using run.seq load
  · have bound : terminalCountHeaders.cost env+1 ≤ 1000*(V+h+1)^3 := by
      simp [terminalCountHeaders, HeaderPlan.cost, AddressTerm.cost, AddressTerm.value,
        AddressOp.cost, AddressOp.value, env, vertices, commodities]
      ring_nf
      omega
    omega
  · simp [Memory.putIndex]
  · simpa [Memory.putIndex, terminalCountHeaders, HeaderPlan.output, env, vertices] using words 1
  · simpa [Memory.putIndex, terminalCountHeaders, HeaderPlan.output, env, commodities] using words 2

def setupHeaders : HeaderPlan 20 :=
  [(18, .reg 1*(.reg 2+1)+.reg 5),
   (16, 6+.reg 1*.reg 2+2*.reg 1*(.reg 2+1)*(.reg 2+1)+.reg 5),
   (17, 3+.reg 16+.reg 2*.reg 18),
   (19, .reg 17+.reg 2*.reg 18+.reg 2*(.reg 1+.reg 5)*(.reg 1+.reg 5)+.reg 2*.reg 18*.reg 18)]

def setupBlock : Block := HeaderPlan.code 20 setupHeaders
def setupBound (A : ℕ) : ℕ := 1000000*(A+1)^8

theorem setup_cost_le (env : Fin 20 → ℕ) (A : ℕ)
    (vertices : env 1 ≤ A) (commodities : env 2 ≤ A) (terminals : env 5 ≤ A) :
    setupHeaders.cost env ≤ setupBound A := by
  have bound : setupHeaders.cost env ≤ setupHeaders.cost (fun _ => A) := by
    simp [setupHeaders, HeaderPlan.cost, AddressTerm.cost, AddressTerm.value,
      AddressOp.cost, AddressOp.value]
    gcongr
  refine bound.trans ?_
  simp [setupHeaders, HeaderPlan.cost, AddressTerm.cost, AddressTerm.value,
    AddressOp.cost, AddressOp.value, setupBound]
  ring_nf
  omega

theorem setup_correct (m : Memory ℚ) (B V h T A : ℕ) (safe : Bounded B m)
    (vertices : m.index 1 = V) (commodities : m.index 2 = h) (terminals : m.index 5 = T)
    (bounds : V ≤ A ∧ h ≤ A ∧ T ≤ A) :
    ∃ cost t, Eval (Bounded B) setupBlock m cost t ∧ cost ≤ setupBound A ∧
      t.data = m.data ∧ t.index 16 = nodesBase V h T ∧ t.index 17 = qBase V h T ∧
      t.index 18 = clones V h T ∧ t.index 19 = terminalBase V h T ∧
      (∀ k, k < 16 → t.index k = m.index k) := by
  let env : Fin 20 → ℕ := fun k => m.index k
  obtain ⟨t, cost, run, count, data, words⟩ := HeaderPlan.correct
    (P := fun q : ℚ => ratBits q ≤ B) setupHeaders 20 (by decide) m env (fun _ => rfl) safe
  change Eval (Bounded B) setupBlock m cost t at run
  have vertexBound : env 1 ≤ A := by simpa [env, vertices] using bounds.1
  have commodityBound : env 2 ≤ A := by simpa [env, commodities] using bounds.2.1
  have terminalBound : env 5 ≤ A := by simpa [env, terminals] using bounds.2.2
  refine ⟨cost, t, run, count.trans (setup_cost_le env A vertexBound commodityBound terminalBound), data,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa [setupHeaders, HeaderPlan.output, AddressTerm.value, AddressOp.value, env,
      vertices, commodities, terminals, nodesBase, workspaceEnd_formula, Nat.add_assoc] using words 16
  · simpa [setupHeaders, HeaderPlan.output, AddressTerm.value, AddressOp.value, env,
      vertices, commodities, terminals, qBase, origin, nodesBase, workspaceEnd_formula,
      clones, ordinary, Nat.add_assoc] using words 17
  · simpa [setupHeaders, HeaderPlan.output, AddressTerm.value, AddressOp.value, env,
      vertices, commodities, terminals, clones, ordinary] using words 18
  · simpa [setupHeaders, HeaderPlan.output, AddressTerm.value, AddressOp.value, env,
      vertices, commodities, terminals, terminalBase, outputBase, flowBase, qBase, origin,
      nodesBase, workspaceEnd_formula, clones, ordinary, Nat.add_assoc] using words 19
  · intro k low
    exact run.low_index_frame (by decide) low

end BuyAtBulkTight.Tariff.RationalMachine.CloneAssembly

#print axioms BuyAtBulkTight.Tariff.RationalMachine.CloneAssembly.readTerminalCount_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.CloneAssembly.setup_correct
