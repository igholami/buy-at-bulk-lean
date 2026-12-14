import BuyAtBulkTight.WordRam.UnitThresholdProgram
import BuyAtBulkTight.WordRam.PersistentDecisionBridge

/-! A concrete four-word request header and one-pointer threshold entry.
The header, coefficient keys, and CSR topology persist through every call;
scratch contents are initialized by the executed threshold procedure. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

structure ThresholdContext where
  address : ℕ
  vertexKeys : List ℕ
  dartKeys : List ℕ
  source : ℕ
  target : ℕ

def ThresholdContext.input (context : ThresholdContext) : UnitThresholdInput where
  vertexKeys := context.vertexKeys
  dartKeys := context.dartKeys
  keyBase := context.address + 4
  base := context.address + 4 + context.vertexKeys.length
  source := context.source
  target := context.target

def ThresholdContext.header (context : ThresholdContext) : List ℕ :=
  [context.vertexKeys.length, context.dartKeys.length, context.source, context.target]

def ThresholdContext.Foundation (w : ℕ) (context : ThresholdContext) (memory : ℕ → ℕ) : Prop :=
  context.input.Foundation w memory ∧ ListAt memory context.address context.header

def ThresholdContext.domain (context : ThresholdContext) : Set ℕ :=
  Set.Ico context.address (context.input.scratch + 2)

def ThresholdContext.cost (context : ThresholdContext) : ℕ :=
  10000 * (context.vertexKeys.length + context.dartKeys.length + 1) + 200

theorem ThresholdContext.Foundation.wordLocal {w : ℕ} {context : ThresholdContext}
    (first second : ℕ → ℕ) (agree : ∀ address ∈ context.domain, second address = first address)
    (words : ∀ address, second address < 2 ^ w) (initial : context.Foundation w first) :
    context.Foundation w second := by
  refine ⟨initial.1.congr_interval ?_ words, ?_⟩
  · intro address low high
    apply agree address
    change context.address ≤ address ∧ address < context.input.scratch + 2
    simp only [input, UnitThresholdInput.layout, unitCSRLayout, UnitThresholdInput.scratch, unitCSRScratch] at low high ⊢
    omega
  · apply initial.2.congr
    intro address low high
    apply agree address
    change context.address ≤ address ∧ address < context.input.scratch + 2
    simp only [header, List.length_cons, List.length_nil] at high
    simp only [input, UnitThresholdInput.scratch, unitCSRScratch]
    omega

wram_def contextualThreshold (test : ℕ) (context, threshold) {
  result := test(context + 4, context + 4 + mem[context], mem[context], mem[context + 1],
    mem[context + 2], mem[context + 3], threshold)
  return result
}

theorem contextualThreshold_meets {w : ℕ} {program : Program} {entry test : ℕ}
    (placed : program.procs[entry]? = some (contextualThreshold test))
    (context : ThresholdContext)
    (testCorrect : ∀ threshold, MeetsContract w program test (unitThresholdC w context.input threshold))
    (threshold : ℕ) :
    MeetsContract w program entry
      (persistentDecisionC context.address threshold context.cost context.input.predicate
        (context.Foundation w) context.domain) := by
  apply meetsContract_of_runs placed
  intro args memory position coins words pre
  obtain ⟨rfl, initial, headerAt⟩ := pre
  have valid := initial.1
  have space := valid.space
  have memoryWords := initial.2.2.2
  have vertexValue : memory context.address = context.vertexKeys.length := by
    simpa only [ThresholdContext.header, Nat.add_zero, List.getElem_cons_zero] using headerAt 0 (by decide)
  have arcValue : memory (context.address + 1) = context.dartKeys.length := by
    simpa only [ThresholdContext.header, List.getElem_cons_succ, List.getElem_cons_zero] using headerAt 1 (by decide)
  have sourceValue : memory (context.address + 2) = context.source := by
    simpa only [ThresholdContext.header, List.getElem_cons_succ, List.getElem_cons_zero] using headerAt 2 (by decide)
  have targetValue : memory (context.address + 3) = context.target := by
    simpa only [ThresholdContext.header, List.getElem_cons_succ, List.getElem_cons_zero] using headerAt 3 (by decide)
  have contextWord : context.address < 2 ^ w := words _ (by simp)
  have thresholdWord : threshold < 2 ^ w := words _ (by simp)
  have sourceBound := valid.sourceBound
  have targetBound := valid.targetBound
  simp only [ThresholdContext.input] at sourceBound targetBound
  simp only [ThresholdContext.input] at space
  apply runs_start_le
  unfold contextualThreshold
  refine runs_seq_call_le (testCorrect threshold) (vs := context.input.args threshold)
    (by simp only [ThresholdContext.input, UnitThresholdInput.args]; eval_expr)
    (by simp only [ThresholdContext.input, UnitThresholdInput.args]; wram_words)
    ⟨rfl, initial⟩ ?_
  intro returned after afterPosition post
  obtain ⟨boolean, answer, final, frame⟩ := post
  have returnedWord : returned < 2 ^ w := by omega
  have finalHeader : ListAt after context.address context.header := by
    apply headerAt.of_agree_below (h₀ := context.input.layout.CS) ?_
      (fun address bound => frame address (Or.inl bound))
    simp only [ThresholdContext.input, UnitThresholdInput.layout, unitCSRLayout,
      ThresholdContext.header, List.length_cons, List.length_nil]
    omega
  refine runs_ret_le (v := returned) (by eval_expr) ?_ ?_
  · refine ⟨boolean, answer, ⟨final, finalHeader⟩, ?_⟩
    intro address outside
    apply frame address
    change ¬ (context.address ≤ address ∧ address < context.input.scratch + 2) at outside
    simp only [ThresholdContext.input, UnitThresholdInput.layout, unitCSRLayout,
      UnitThresholdInput.scratch, unitCSRScratch] at outside ⊢
    omega
  · simp only [persistentDecisionC, unitThresholdC, ThresholdContext.cost, ThresholdContext.input,
      Expr.size, argsSize_cons, argsSize_nil]
    omega

theorem contextualThreshold_separation_meets {w : ℕ} {program : Program} {entry test : ℕ}
    (placed : program.procs[entry]? = some (contextualThreshold test))
    (context : ThresholdContext) (upper : ℕ)
    (testCorrect : ∀ threshold, MeetsContract w program test (unitThresholdC w context.input threshold)) :
    Meets w program entry
      ((thresholdDecisionSpec context.address upper context.input.predicate
        (persistentWorkspace (context.Foundation w) context.domain)).withCost fun _ _ => context.cost) :=
  persistentDecision_meets placed context.address upper context.cost context.input.predicate
    (context.Foundation w) context.domain ThresholdContext.Foundation.wordLocal
    (fun threshold _ => contextualThreshold_meets placed context testCorrect threshold)

#print axioms contextualThreshold_separation_meets

end BuyAtBulkTight.WordRam
