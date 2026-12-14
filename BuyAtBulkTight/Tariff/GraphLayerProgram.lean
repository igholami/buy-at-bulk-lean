import BuyAtBulkTight.Tariff.GraphLayerStep
import BuyAtBulkTight.Tariff.GraphLayerInput

/-! One fixed actual RAM program computes all sorted throughput layers and
all copy proportions for every vertex, directly from the finite input tape. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.GraphLayers
open OAI.Optimization.LinearProgramming RAM RAM.Block

def initBlock : Block := .op (.addrConst 0 0)
def initialized (m : Memory ℚ) : Memory ℚ := m.putIndex 0 0

theorem init_correct (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    Eval (Bounded B) initBlock m 1 (initialized m) :=
  .op safe (safe.putIndex _ _) (fun _ => rfl)

theorem initial_invariant {V h : ℕ} {z : Fin V → Fin h → ℚ} {B : ℕ} {initial : Memory ℚ}
    (encoding : Encoding z B initial) : Invariant z B initial V (initialized initial) := by
  refine ⟨encoding.safe, le_rfl, ?_, ?_, ?_, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · simp [initialized, Memory.putIndex]
  · simpa [initialized, Memory.putIndex] using encoding.vertices
  · simpa [initialized, Memory.putIndex] using encoding.commodities
  · intro j high
    have ne : j ≠ 0 := by unfold flagBase at high; omega
    exact Function.update_of_ne ne _ _
  · intro v within
    have : v.val < 0 := by simpa only [Nat.sub_self] using within
    omega
  · intro v within
    have : v.val < 0 := by simpa only [Nat.sub_self] using within
    omega

def loop : Block := .loop (.addrLT 0 1) step
def body : Block := .seq initBlock loop
def program : Program := body.compile 0 ++ [.halt 0]
def instructionBound (V h : ℕ) : ℕ := V*(stepBound V h+2)+3

theorem loop_correct {V h : ℕ} {z : Fin V → Fin h → ℚ} {B : ℕ} {initial : Memory ℚ}
    (encoding : Encoding z B initial) :
    ∃ cost final, Eval (Bounded (9+12*B)) loop (initialized initial) cost final ∧
      cost ≤ V*(stepBound V h+2)+1 ∧ Invariant z B initial 0 final := by
  let I := Invariant z B initial
  have zero (s : Memory ℚ) (inv : I 0 s) : (Cond.addrLT 0 1).test s = false := by
    simp only [Cond.test, inv.current, inv.vertices, Nat.sub_zero, lt_self_iff_false, decide_false]
  have positive (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) : (Cond.addrLT 0 1).test s = true := by
    have less : s.index 0 < s.index 1 := by
      rw [inv.current, inv.vertices]
      have := inv.remaining_le
      omega
    simpa only [Cond.test, decide_eq_true_eq] using less
  obtain ⟨cost, final, run, count, done⟩ := Tape.loop_down (.addrLT 0 1) step I (stepBound V h)
    (fun _ inv => inv.safe) zero positive (fun _ _ inv => inv.next encoding)
    V (initialized initial) (initial_invariant encoding)
  refine ⟨cost, final, run, ?_, done⟩
  simpa only [Nat.add_comm, Nat.mul_comm] using count

theorem body_correct {V h : ℕ} {z : Fin V → Fin h → ℚ} {B : ℕ} {initial : Memory ℚ}
    (encoding : Encoding z B initial) :
    ∃ cost final, Eval (Bounded (9+12*B)) body initial cost final ∧
      cost+1 ≤ instructionBound V h ∧ Invariant z B initial 0 final := by
  obtain ⟨cost, final, run, count, inv⟩ := loop_correct encoding
  exact ⟨1+cost, final, (init_correct initial _ encoding.safe).seq run,
    by unfold instructionBound; omega, inv⟩

theorem instructionBound_polynomial (V h : ℕ) : instructionBound V h ≤ 20000*(V+h+1)^5 := by
  let S := V+h+1
  have positive : 1 ≤ S := by dsimp [S]; omega
  have sqPositive : 1 ≤ S^2 := Nat.one_le_pow 2 S positive
  have fourthPositive : 1 ≤ S^4 := Nat.one_le_pow 4 S positive
  have fifthPositive : 1 ≤ S^5 := Nat.one_le_pow 5 S positive
  have sqFourth : S^2 ≤ S^4 := by
    have mult := Nat.mul_le_mul_left (S^2) sqPositive
    simpa only [Nat.mul_one, ← pow_add] using mult
  have hSq : (h+1)^2 ≤ S^2 := by gcongr; dsimp [S]; omega
  have segment := LayerSegment.instructionBound_quadratic h
  have step : stepBound V h+2 ≤ 10103*S^4 := by
    unfold stepBound headerBound
    change 10000*S^4+LayerSegment.instructionBound h+1+2 ≤ _
    nlinarith
  have vS : V ≤ S := by dsimp [S]; omega
  have count := Nat.mul_le_mul vS step
  have equal : S*(10103*S^4) = 10103*S^5 := by ring
  rw [equal] at count
  unfold instructionBound
  change V*(stepBound V h+2)+3 ≤ 20000*S^5
  omega

theorem program_correct {V h : ℕ} (z : Fin V → Fin h → ℚ) :
    ∃ steps, ∃ trace : Fin (steps+1) → State ℚ,
      Trace program (start (addressWords V h) (scalarWords z)) steps trace ∧
      steps ≤ instructionBound V h ∧ (trace (Fin.last steps)).output = some 0 ∧
      (∀ (v : Fin V) (i : Fin h) (j : Option (Fin h)),
        (trace (Fin.last steps)).data (copyBase V h v+i.val*(h+1)+LayerArray.copyOffset j) =
          RationalCopies.proportion (z v) i j) ∧
      (∀ (v : Fin V) k, k ≤ h →
        (trace (Fin.last steps)).data (sortedBase V h v+k) = rationalAt (z v) k) ∧
      (∀ (v : Fin V) (i : Fin h), (trace (Fin.last steps)).data (sourceBase h v+i.val) = z v i) ∧
      (∀ t j, ratBits ((trace t).data j) ≤ 9+12*inputBits z) ∧
      ∀ t j, (trace t).index j ≤ RationalRAM.programBound program+V+h+instructionBound V h := by
  obtain ⟨cost, final, run, count, inv⟩ := body_correct (memory_encoding z)
  obtain ⟨trace, execution, halt, mem, safe⟩ := run.halted_trace (tag := 0)
  have initial : RationalRAM.IndexBound (max (RationalRAM.programBound program) (V+h))
      ((memory z).atPC 0) := by
    intro j
    exact (memory_indices z j).trans (Nat.le_max_right _ _)
  have indices := RationalRAM.trace_index execution initial (Nat.le_max_left _ _)
  refine ⟨cost+1, trace, execution, count, halt, ?_, ?_, ?_, safe, ?_⟩
  · intro v i j
    have value := inv.proportions v (by simpa only [Nat.sub_zero] using v.isLt) i j
    simpa only [← mem, State.memory] using value
  · intro v k hk
    have value := inv.endpoints v (by simpa only [Nat.sub_zero] using v.isLt) k hk
    simpa only [← mem, State.memory] using value
  · intro v i
    have value := inv.originals (memory_encoding z) v i
    simpa only [← mem, State.memory] using value
  · intro t j
    have maximum : max (RationalRAM.programBound program) (V+h) ≤
        RationalRAM.programBound program+V+h := by omega
    exact (indices t j).trans (by have := t.isLt; omega)

def run {V h : ℕ} (z : Fin V → Fin h → ℚ) : Option (State ℚ) :=
  RationalRAM.runFuel program (instructionBound V h) (start (addressWords V h) (scalarWords z))

theorem run_correct {V h : ℕ} (z : Fin V → Fin h → ℚ) :
    ∃ final, run z = some final ∧ final.output = some 0 ∧
      (∀ (v : Fin V) (i : Fin h) (j : Option (Fin h)),
        final.data (copyBase V h v+i.val*(h+1)+LayerArray.copyOffset j) =
          RationalCopies.proportion (z v) i j) ∧
      (∀ (v : Fin V) k, k ≤ h → final.data (sortedBase V h v+k) = rationalAt (z v) k) ∧
      (∀ (v : Fin V) (i : Fin h), final.data (sourceBase h v+i.val) = z v i) ∧
      Bounded (9+12*inputBits z) final.memory := by
  obtain ⟨steps, trace, checked, count, halt, proportions, endpoints, originals, safe, _⟩ := program_correct z
  exact ⟨trace (Fin.last steps), RationalRAM.runFuel_of_trace_le checked
    (by simp only [halt, Option.isSome_some]) count, halt, proportions, endpoints, originals, safe _⟩

end BuyAtBulkTight.Tariff.RationalMachine.GraphLayers

#print axioms BuyAtBulkTight.Tariff.RationalMachine.GraphLayers.program_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.GraphLayers.run_correct
