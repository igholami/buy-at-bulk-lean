import BuyAtBulkTight.Tariff.GraphCoordinateProgram
import BuyAtBulkTight.Tariff.GraphLayerProgram
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.RAM.EvalWeaken

/-! The finite original throughput tape now drives one complete RAM execution
for all ordinary-vertex layer proportions, node throughputs and openings.
All stages share the same memory and preserve their earlier outputs. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
namespace BuyAtBulkTight.Tariff.RationalMachine.GraphClone
open OAI.Optimization.LinearProgramming RAM RAM.Block GraphCoordinates

abbrev nodeAddress := GraphCoordinates.nodeAddress
abbrev openingAddress := GraphCoordinates.openingAddress

def body : Block := .seq GraphLayers.body (.seq (gridBody .product) (gridBody .difference))
def program : Program := body.compile 0 ++ [.halt 0]
def instructionBound (V h : ℕ) : ℕ := GraphLayers.instructionBound V h+
  gridInstructionBound .product V h+gridInstructionBound .difference V h

def workspaceEnd (V h : ℕ) : ℕ := GraphCoordinates.openingBase V h+V*(h+1)

theorem grid_indices_below (mode : Mode) : (gridBody mode).indexWritesBelow 128 = true := by
  cases mode <;> decide

structure Output {V h : ℕ} (z : Fin V → Fin h → ℚ) (final : Memory ℚ) : Prop where
  nodes : ∀ (v : Fin V) (i : Fin h) (j : Fin (h+1)),
    final.data (nodeAddress V h v i j) = RationalCopies.proportion (z v) i (copyAt j)*z v i
  openings : ∀ (v : Fin V) (j : Fin (h+1)),
    final.data (openingAddress V h v j) = RationalCopies.width (z v) (copyAt j)
  proportions : ∀ (v : Fin V) (i : Fin h) (j : Fin (h+1)),
    final.data (GraphLayers.copyBase V h v+i.val*(h+1)+j.val) = RationalCopies.proportion (z v) i (copyAt j)
  endpoints : ∀ (v : Fin V) k, k ≤ h → final.data (GraphLayers.sortedBase V h v+k) = rationalAt (z v) k
  originals : ∀ (v : Fin V) (i : Fin h), final.data (GraphLayers.sourceBase h v+i.val) = z v i

theorem body_correct_framed {V h : ℕ} {z : Fin V → Fin h → ℚ} {B : ℕ} {initial : Memory ℚ}
    (encoding : GraphLayers.Encoding z B initial) :
    ∃ cost final, Eval (Bounded (workBits B)) body initial cost final ∧
      cost+1 ≤ instructionBound V h ∧ Output z final ∧ final.index 1 = V ∧ final.index 2 = h ∧
      (∀ k, workspaceEnd V h ≤ k → final.data k = initial.data k) ∧
      (∀ k, GraphLayers.flagBase h V ≤ k → final.index k = initial.index k) := by
  obtain ⟨layerCost, layerMem, layerRun, layerCount, layers⟩ := GraphLayers.body_correct encoding
  have sources := Sources.of_layer_invariant encoding layers
  obtain ⟨nodeCost, nodeMem, nodeRun, nodeCount, nodes, nodeFrame, nodeV, nodeH, nodeStable⟩ :=
    gridBody_correct (mode := .product) sources sources.stable layers.vertices layers.commodities
  obtain ⟨openingCost, final, openingRun, openingCount, openings, openingFrame, finalV, finalH, stable⟩ :=
    gridBody_correct (mode := .difference) sources nodeStable nodeV nodeH
  have layerWeak : Eval (Bounded (workBits B)) GraphLayers.body initial layerCost layerMem :=
    layerRun.weaken (fun _ safe => safe.mono (by unfold workBits sourceBits; omega))
  have output : Output z final := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v i j
      have bound := address_range .product v i j
      have low : 3 ≤ nodeAddress V h v i j := by unfold nodeAddress GraphCoordinates.nodeAddress GraphCoordinates.nodeBase GraphLayers.sortedBase; omega
      have before : nodeAddress V h v i j < base .difference V h := by
        simpa only [address, base, rows, RectCounter.rank, entries, GraphCoordinates.openingBase,
          nodeAddress, GraphCoordinates.nodeAddress, Nat.add_assoc] using bound.2
      rw [openingFrame _ low (Or.inl before)]
      simpa only [address, base, rows, RectCounter.rank, value, nodeAddress,
        GraphCoordinates.nodeAddress, Nat.add_assoc] using nodes v i j
    · intro v j
      have computed := openings v (⟨0, by change 0 < 1; decide⟩ : Fin (rows .difference h)) j
      simpa only [address, base, rows, RectCounter.rank, value, openingAddress,
        GraphCoordinates.openingAddress, Nat.mul_one, Nat.add_zero, Nat.add_assoc] using computed
    · intro v i j
      rw [stable.source_frame _ (proportion_range v i j).1 (proportion_range v i j).2]
      exact sources.proportions v i j
    · intro v k hk
      rw [stable.source_frame _ (endpoint_range v k hk).1 (endpoint_range v k hk).2]
      exact sources.endpoints v k hk
    · intro v i
      rw [stable.source_frame _ (original_range v i).1 (original_range v i).2]
      exact sources.originals v i

  refine ⟨layerCost+(nodeCost+openingCost), final, layerWeak.seq (nodeRun.seq openingRun),
    by unfold instructionBound; omega, output, finalV, finalH, ?_, ?_⟩
  · intro k beyond
    have nodeEnd : base .product V h+entries .product V h ≤ workspaceEnd V h := by
      simp only [base, entries, rows, workspaceEnd, GraphCoordinates.openingBase]
      omega
    have layerEnd : GraphLayers.sortedBase V h V ≤ workspaceEnd V h := by
      unfold workspaceEnd GraphCoordinates.openingBase GraphCoordinates.nodeBase
      omega
    have low : 6 ≤ k := by
      have start : 6 ≤ GraphLayers.sortedBase V h V := by unfold GraphLayers.sortedBase; omega
      omega
    rw [openingFrame k (by omega) (Or.inr (by
      simpa only [base, entries, rows, Nat.mul_one, workspaceEnd] using beyond)),
      nodeFrame k (by omega) (Or.inr (nodeEnd.trans beyond)),
      layers.data_frame k low (Or.inr (by simpa only [Nat.sub_zero] using layerEnd.trans beyond))]
  · intro k beyond
    have high : 128 ≤ k := by unfold GraphLayers.flagBase at beyond; omega
    rw [openingRun.index_frame (grid_indices_below .difference) high,
      nodeRun.index_frame (grid_indices_below .product) high]
    exact layers.flag_frame k (by simpa only [Nat.sub_zero] using beyond)

theorem body_correct {V h : ℕ} {z : Fin V → Fin h → ℚ} {B : ℕ} {initial : Memory ℚ}
    (encoding : GraphLayers.Encoding z B initial) :
    ∃ cost final, Eval (Bounded (workBits B)) body initial cost final ∧
      cost+1 ≤ instructionBound V h ∧ Output z final ∧ final.index 1 = V ∧ final.index 2 = h := by
  obtain ⟨cost, final, run, count, output, vertices, commodities, _, _⟩ := body_correct_framed encoding
  exact ⟨cost, final, run, count, output, vertices, commodities⟩

theorem instructionBound_polynomial (V h : ℕ) : instructionBound V h ≤ 500000*(V+h+2)^8 := by
  have layer := GraphLayers.instructionBound_polynomial V h
  have nodes := gridInstructionBound_polynomial .product V h
  have openings := gridInstructionBound_polynomial .difference V h
  have low : (V+h+1)^5 ≤ (V+h+2)^8 := by
    have same : (V+h+1)^5 ≤ (V+h+2)^5 := by gcongr; omega
    have extra : 1 ≤ (V+h+2)^3 := Nat.one_le_pow 3 _ (by omega)
    have product := Nat.mul_le_mul_left ((V+h+2)^5) extra
    simp only [Nat.mul_one, ← pow_add] at product
    exact same.trans product
  unfold instructionBound
  omega

theorem program_correct {V h : ℕ} (z : Fin V → Fin h → ℚ) :
    ∃ steps, ∃ trace : Fin (steps+1) → State ℚ,
      Trace program (start (GraphLayers.addressWords V h) (GraphLayers.scalarWords z)) steps trace ∧
      steps ≤ instructionBound V h ∧ (trace (Fin.last steps)).output = some 0 ∧
      Output z (trace (Fin.last steps)).memory ∧
      (∀ t j, ratBits ((trace t).data j) ≤ 93+120*GraphLayers.inputBits z) ∧
      ∀ t j, (trace t).index j ≤ RationalRAM.programBound program+V+h+instructionBound V h := by
  obtain ⟨cost, final, run, count, output, _, _⟩ := body_correct (GraphLayers.memory_encoding z)
  obtain ⟨trace, execution, halt, mem, safe⟩ := run.halted_trace (tag := 0)
  have initial : RationalRAM.IndexBound (max (RationalRAM.programBound program) (V+h))
      ((GraphLayers.memory z).atPC 0) := by
    intro j
    exact (GraphLayers.memory_indices z j).trans (Nat.le_max_right _ _)
  have indices := RationalRAM.trace_index execution initial (Nat.le_max_left _ _)
  refine ⟨cost+1, trace, execution, count, halt, ?_, ?_, ?_⟩
  · simpa only [mem] using output
  · intro t j
    have bound := safe t j
    change ratBits ((trace t).data j) ≤ workBits (GraphLayers.inputBits z) at bound
    unfold workBits sourceBits at bound
    omega
  · intro t j
    have maximum : max (RationalRAM.programBound program) (V+h) ≤
        RationalRAM.programBound program+V+h := by omega
    exact (indices t j).trans (by have := t.isLt; omega)

def run {V h : ℕ} (z : Fin V → Fin h → ℚ) : Option (State ℚ) :=
  RationalRAM.runFuel program (instructionBound V h)
    (start (GraphLayers.addressWords V h) (GraphLayers.scalarWords z))

theorem run_correct {V h : ℕ} (z : Fin V → Fin h → ℚ) :
    ∃ final, run z = some final ∧ final.output = some 0 ∧ Output z final.memory ∧
      Bounded (93+120*GraphLayers.inputBits z) final.memory := by
  obtain ⟨steps, trace, checked, count, halt, output, safe, _⟩ := program_correct z
  exact ⟨trace (Fin.last steps), RationalRAM.runFuel_of_trace_le checked
    (by simp only [halt, Option.isSome_some]) count, halt, output, safe _⟩

end BuyAtBulkTight.Tariff.RationalMachine.GraphClone

#print axioms BuyAtBulkTight.Tariff.RationalMachine.GraphClone.body_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.GraphClone.program_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.GraphClone.run_correct
