import BuyAtBulkTight.Tariff.RationalSortStep

/-! Complete repeated-maximum loop on the actual input/flag/output arrays. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.MaxScan
open OAI.Optimization.LinearProgramming RAM RAM.Block

def sortLoop : Block := .loop (.addrLT 9 10) sortStep

def SortLoopInvariant {h : ℕ} (z : Fin h → ℚ) (B flags out : ℕ)
    (initial : Memory ℚ) (remaining : ℕ) (s : Memory ℚ) : Prop :=
  ∃ state : SortState z, (available state.used h).length = remaining ∧
    SortMemoryInvariant B flags out initial state s

theorem sortLoop_correct {h : ℕ} {z : Fin h → ℚ} {B source flags out : ℕ}
    {initial start : Memory ℚ} (table : SortTable z B source flags out initial)
    (inv : SortLoopInvariant z B flags out initial h start) :
    ∃ cost final, Eval (Bounded B) sortLoop start cost final ∧
      cost ≤ h*(20*h+17)+1 ∧ SortLoopInvariant z B flags out initial 0 final := by
  let I := SortLoopInvariant z B flags out initial
  have safe (s : Memory ℚ) (inv : I 0 s) : Bounded B s := by
    obtain ⟨state, _, memory⟩ := inv
    exact memory.safe
  have stop (s : Memory ℚ) (inv : I 0 s) : (Cond.addrLT 9 10).test s = false := by
    obtain ⟨state, remaining, memory⟩ := inv
    have size := (memory.parameters 10 (by decide) (by decide)).trans table.size
    have length : state.output.length = h := by have := state.length; omega
    simp only [Cond.test, memory.counter, size, length, lt_self_iff_false, decide_false]
  have active (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) : (Cond.addrLT 9 10).test s = true := by
    obtain ⟨state, remaining, memory⟩ := inv
    have size := (memory.parameters 10 (by decide) (by decide)).trans table.size
    have length : state.output.length < h := by have := state.length; omega
    simp only [Cond.test, memory.counter, size, length, decide_true]
  have body (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) :
      ∃ cost final, Eval (Bounded B) sortStep s cost final ∧ cost ≤ 20*h+15 ∧ I n final := by
    obtain ⟨state, remaining, memory⟩ := inv
    obtain ⟨best, chosen, cost, final, run, bound, next⟩ := sortStep_correct table memory (by omega)
    refine ⟨cost, final, run, bound, state.advance best chosen, ?_, next⟩
    have decrease := state.advance_remaining best chosen
    omega
  obtain ⟨cost, final, run, count, done⟩ := Tape.loop_down (.addrLT 9 10) sortStep I
    (20*h+15) safe stop active body h start inv
  refine ⟨cost, final, run, ?_, done⟩
  have arithmetic : (2+(20*h+15))*h = h*(20*h+17) := by ring
  rw [arithmetic] at count
  omega

theorem SortLoopInvariant.finished {h : ℕ} {z : Fin h → ℚ} {B flags out : ℕ}
    {initial final : Memory ℚ} (inv : SortLoopInvariant z B flags out initial 0 final) :
    (∀ j : Fin h, final.data (out+j.val) = rationalAt z j.val) ∧
      (∀ j, 2 ≤ j → (j < out ∨ out+h ≤ j) → final.data j = initial.data j) ∧
      Bounded B final := by
  obtain ⟨state, done, memory⟩ := inv
  have values := state.finished done
  have length : state.output.length = h := by have := state.length; omega
  refine ⟨?_, memory.data_frame, memory.safe⟩
  intro j
  have output := memory.output j.val (by rw [length]; exact j.isLt)
  simpa only [values, LayerSelection.orderedValues_eq, List.getElem_ofFn,
    RationalCopies.at_layer] using output

end BuyAtBulkTight.Tariff.RationalMachine.MaxScan

#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.sortLoop_correct
