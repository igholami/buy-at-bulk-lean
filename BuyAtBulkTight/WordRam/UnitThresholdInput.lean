import BuyAtBulkTight.WordRam.UnitInitMemory
import BuyAtBulkTight.WordRam.CSRThresholdSemantics
import BuyAtBulkTight.WordRam.UnitFiniteProgram

/-! Actual data and memory boundary of a unit-cost threshold search.  The
two free terminal leaves are encoded by zero keys, so every nonnegative
threshold admits the source and target, including the zero-optimum case. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM MinCostFlow.LowStretch

structure UnitThresholdInput where
  vertexKeys : List ℕ
  dartKeys : List ℕ
  keyBase : ℕ
  base : ℕ
  source : ℕ
  target : ℕ

def UnitThresholdInput.layout (input : UnitThresholdInput) : DL :=
  unitCSRLayout input.base input.vertexKeys.length input.dartKeys.length

def UnitThresholdInput.scratch (input : UnitThresholdInput) : ℕ :=
  unitCSRScratch input.base input.vertexKeys.length input.dartKeys.length

def UnitThresholdInput.args (input : UnitThresholdInput) (threshold : ℕ) : List ℕ :=
  [input.keyBase, input.base, input.vertexKeys.length, input.dartKeys.length,
    input.source, input.target, threshold]

def UnitThresholdInput.run (input : UnitThresholdInput) (threshold : ℕ) : RunG :=
  ⟨input.layout, unitCSRNodes input.vertexKeys threshold, input.source, input.scratch⟩

def UnitThresholdInput.predicate (input : UnitThresholdInput) (threshold : ℕ) : Prop :=
  thresholdReach (csrGraph input.vertexKeys.length input.dartKeys)
    (fun v => input.vertexKeys.getD v 0) input.vertexKeys.length input.source input.target threshold

structure UnitThresholdInput.Valid (w : ℕ) (input : UnitThresholdInput) : Prop where
  keyBefore : input.keyBase + input.vertexKeys.length ≤ input.base
  sourceBound : input.source < input.vertexKeys.length
  targetBound : input.target < input.vertexKeys.length
  sourceFree : input.vertexKeys.getD input.source 0 = 0
  targetFree : input.vertexKeys.getD input.target 0 = 0
  dartBounds : ∀ key ∈ input.dartKeys, key < input.vertexKeys.length * input.vertexKeys.length
  space : input.base + 8 * input.vertexKeys.length + 5 * input.dartKeys.length + 12 < 2 ^ w

def UnitThresholdInput.Foundation (w : ℕ) (input : UnitThresholdInput) (memory : ℕ → ℕ) : Prop :=
  input.Valid w ∧ CSRTopologyAt memory input.base input.vertexKeys.length input.dartKeys ∧
    ListAt memory input.keyBase input.vertexKeys ∧ ∀ a, memory a < 2 ^ w

theorem UnitThresholdInput.Valid.allowed {w : ℕ} {input : UnitThresholdInput}
    (valid : input.Valid w) (threshold : ℕ) :
    input.source ∈ (input.run threshold).Nodes ∧ input.target ∈ (input.run threshold).Nodes := by
  simp only [UnitThresholdInput.run, unitCSRNodes, Finset.mem_filter, Finset.mem_range,
    valid.sourceBound, valid.targetBound, valid.sourceFree, valid.targetFree, Nat.zero_le, and_self]

theorem UnitThresholdInput.Valid.initSpace {w : ℕ} {input : UnitThresholdInput}
    (valid : input.Valid w) :
    input.layout.CS + unitInitLength input.vertexKeys.length input.dartKeys.length < 2 ^ w := by
  have space := valid.space
  simp only [UnitThresholdInput.layout, unitCSRLayout, unitInitLength]
  omega

theorem UnitThresholdInput.Valid.scratchSpace {w : ℕ} {input : UnitThresholdInput}
    (valid : input.Valid w) : input.scratch + 2 < 2 ^ w := by
  have space := valid.space
  unfold UnitThresholdInput.scratch unitCSRScratch
  omega

theorem UnitThresholdInput.queueEnd (input : UnitThresholdInput) :
    input.layout.D + pqSize input.layout.J input.layout.A = input.scratch :=
  unitCSR_scratch input.base input.vertexKeys.length input.dartKeys.length

theorem UnitThresholdInput.Valid.clearPre {w : ℕ} {input : UnitThresholdInput}
    (valid : input.Valid w) {memory : ℕ → ℕ} {threshold : ℕ}
    (initialized : ListAt memory input.layout.CS (unitInitialWords input.vertexKeys input.dartKeys.length threshold)) :
    (pqClearC w).pre [input.layout.D, 1, input.vertexKeys.length + 1] memory := by
  have header := unitInitialWords_header (base := input.base) (dartKeys := input.dartKeys) initialized
  refine ⟨input.layout.D, 1, input.dartKeys.length + 1, input.vertexKeys.length + 1,
    rfl, header.1, header.2.1, header.2.2, by omega, ?_, ?_⟩
  · have space := valid.scratchSpace
    rw [show input.layout.D + pqSize 1 (input.dartKeys.length + 1) = input.scratch from input.queueEnd]
    omega
  · have space := valid.space
    omega

theorem UnitThresholdInput.Valid.runPre {w : ℕ} {input : UnitThresholdInput}
    (valid : input.Valid w) {before after : ℕ → ℕ} {threshold : ℕ}
    (topology : CSRTopologyAt before input.base input.vertexKeys.length input.dartKeys)
    (initialized : ListAt before input.layout.CS (unitInitialWords input.vertexKeys input.dartKeys.length threshold))
    (cleared : PQRep after input.layout.D 1 (input.dartKeys.length + 1)
        (input.vertexKeys.length + 1) (fun _ => []) ∧
      (∀ c < 1, after (pqT input.layout.D 1 c) = 0) ∧
      ∀ address, ¬ pqOut input.layout.D 1 address → after address = before address) :
    runPre w (input.run threshold) (input.layout.argsS input.scratch input.source) after := by
  have arrays := unitInitialWords_arrays topology initialized
  have shape := arrays.shape (by have := valid.sourceBound; omega) valid.dartBounds valid.space
  have stamps := unitInitialWords_stamps (base := input.base) (dartKeys := input.dartKeys) initialized
  have keepBelow : ∀ address < input.layout.D, after address = before address := by
    intro address bound
    exact cleared.2.2 address (by unfold pqOut; omega)
  have shapeAfter : input.layout.Shape w after (input.run threshold).Nodes :=
    DL.Shape.congr input.layout shape (fun address bound => keepBelow address (by
      simp only [UnitThresholdInput.layout, unitCSRLayout] at bound ⊢
      omega))
  refine ⟨rfl, input.queueEnd.le, valid.scratchSpace, shapeAfter,
    (valid.allowed threshold).1, cleared.1, ?_, ?_⟩
  · intro c bound _
    exact cleared.2.1 c bound
  · intro v bound
    change v < input.vertexKeys.length at bound
    have first := (stamps v bound).1
    have second := (stamps v bound).2
    change before (input.layout.TS + v) = 0 at first
    change before (input.layout.TS + 2 * input.vertexKeys.length + v) = 0 at second
    change after (input.layout.TS + v) < 1 ∧
      after (input.layout.TS + 2 * input.vertexKeys.length + v) < 1
    rw [keepBelow _ (by simp only [UnitThresholdInput.layout, unitCSRLayout]; omega),
      keepBelow _ (by simp only [UnitThresholdInput.layout, unitCSRLayout]; omega), first, second]
    exact ⟨by decide, by decide⟩

theorem UnitThresholdInput.Foundation.congr {w : ℕ} {input : UnitThresholdInput}
    {before after : ℕ → ℕ} (initial : input.Foundation w before)
    (kept : ∀ address < input.layout.CS, after address = before address)
    (words : ∀ address, after address < 2 ^ w) : input.Foundation w after := by
  refine ⟨initial.1, initial.2.1.congr kept, ?_, words⟩
  apply initial.2.2.1.of_agree_below (h₀ := input.layout.CS) ?_ kept
  have before := initial.1.keyBefore
  simp only [UnitThresholdInput.layout, unitCSRLayout]
  omega

theorem UnitThresholdInput.Foundation.congr_interval {w : ℕ} {input : UnitThresholdInput}
    {before after : ℕ → ℕ} (initial : input.Foundation w before)
    (kept : ∀ address, input.keyBase ≤ address → address < input.layout.CS → after address = before address)
    (words : ∀ address, after address < 2 ^ w) : input.Foundation w after := by
  have keyBefore := initial.1.keyBefore
  refine ⟨initial.1, ⟨?_, ?_, ?_⟩, ?_, words⟩
  · apply initial.2.1.lows.congr
    intro address low high
    have length : (adjacencyLows input.vertexKeys.length input.dartKeys).length = input.vertexKeys.length :=
      List.length_ofFn
    rw [length] at high
    exact kept address (by omega) (by simp only [UnitThresholdInput.layout, unitCSRLayout]; omega)
  · apply initial.2.1.highs.congr
    intro address low high
    have length : (adjacencyHighs input.vertexKeys.length input.dartKeys).length = input.vertexKeys.length :=
      List.length_ofFn
    rw [length] at high
    exact kept address (by omega) (by simp only [UnitThresholdInput.layout, unitCSRLayout]; omega)
  · apply initial.2.1.heads.congr
    intro address low high
    simp only [List.length_map] at high
    exact kept address (by omega) (by simp only [UnitThresholdInput.layout, unitCSRLayout]; omega)
  · apply initial.2.2.1.congr
    intro address low high
    exact kept address low (by simp only [UnitThresholdInput.layout, unitCSRLayout]; omega)

#print axioms UnitThresholdInput.Valid.runPre

end BuyAtBulkTight.WordRam
