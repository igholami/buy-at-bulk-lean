import BuyAtBulkTight.WordRam.ThresholdContext
import BuyAtBulkTight.WordRam.UnitThresholdBlock
import BuyAtBulkTight.WordRam.TotalThresholdProgram

/-! A closed, total threshold search.  Its first procedure executes the
verified bisection using the concrete initialized Dijkstra predicate in
this same fourteen-procedure program. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def thresholdSearchProgram : Program :=
  ⟨[findThreshold 1 2, contextualThreshold 3, bisectThreshold 1] ++ unitThresholdBlock 3⟩

theorem thresholdSearchProgram_block : thresholdSearchProgram.HasAt 3 (unitThresholdBlock 3) := by
  intro i bound
  change ([findThreshold 1 2, contextualThreshold 3, bisectThreshold 1] ++ unitThresholdBlock 3)[3 + i]? =
    some (unitThresholdBlock 3)[i]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left, Nat.reduceAdd]
  exact List.getElem?_eq_getElem bound

def thresholdSearchCost (context : ThresholdContext) (upper : ℕ) : ℕ :=
  context.cost + (context.cost + 80) * Nat.clog 2 (upper + 1) + 150

theorem thresholdSearchProgram_meets (w : ℕ) (context : ThresholdContext) (upper : ℕ) :
    Meets w thresholdSearchProgram 0
      ((findThresholdSpec w context.address upper context.input.predicate
        (persistentWorkspace (context.Foundation w) context.domain)).withCost
          fun _ _ => thresholdSearchCost context upper) := by
  have testCorrect : ∀ threshold, MeetsContract w thresholdSearchProgram 3
      (unitThresholdC w context.input threshold) :=
    fun threshold => unitThresholdBlock_meets thresholdSearchProgram_block context.input threshold
  have decision := contextualThreshold_separation_meets (w := w) (program := thresholdSearchProgram)
    (entry := 1) (test := 3) (by rfl) context upper testCorrect
  apply findThreshold_meets (by rfl) (by rfl) context.address upper context.cost context.input.predicate
    (persistentWorkspace (context.Foundation w) context.domain) ?_ decision
  intro first second order reachable
  exact thresholdReach_mono (csrGraph context.vertexKeys.length context.dartKeys)
    (fun v => context.vertexKeys.getD v 0) context.vertexKeys.length context.source context.target order reachable

theorem thresholdSearchProgram_deterministic : thresholdSearchProgram.IsDeterministic := by
  simp only [thresholdSearchProgram, Program.IsDeterministic, List.mem_append, forall_or]
  constructor
  · simp [findThreshold, contextualThreshold, bisectThreshold, Stmt.NoRand]
  · exact unitThresholdBlock_noRand 3

theorem ThresholdContext.minimum_is_stored (context : ThresholdContext) (minimum : ℕ)
    (positive : 0 < minimum) (found : context.input.predicate minimum)
    (minimal : ∀ smaller < minimum, ¬ context.input.predicate smaller) :
    minimum ∈ context.vertexKeys := by
  have stored := thresholdReach_minimum_is_key
    (csrGraph context.vertexKeys.length context.dartKeys) (fun v => context.vertexKeys.getD v 0)
    context.vertexKeys.length context.source context.target context.vertexKeys.toFinset ?_ minimum positive found minimal
  · simpa only [List.mem_toFinset] using stored
  · intro v allowed
    change v < context.vertexKeys.length at allowed
    rw [List.getD_eq_getElem _ _ allowed, List.mem_toFinset]
    exact List.getElem_mem allowed

#print axioms thresholdSearchProgram_meets
#print axioms ThresholdContext.minimum_is_stored

end BuyAtBulkTight.WordRam
