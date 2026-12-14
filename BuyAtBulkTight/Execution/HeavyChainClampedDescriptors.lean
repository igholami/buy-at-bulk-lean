import BuyAtBulkTight.Execution.HeavyTreeClipping
import BuyAtBulkTight.Execution.HeavyTreeGraphReporting

/-!
# Fixed-size descriptor output with empty clipped intervals

The machine can keep one output slot per input interval: intervals above the common
ancestor are clamped to length zero. Empty intervals are already supported by the compact
reporter. This avoids a compaction counter while preserving the literal represented path
and the same logarithmic descriptor bound.
-/

namespace BuyAtBulkTight.Execution.HeavyTree

open BuyAtBulkTight.Execution.CompactIntervals
open BuyAtBulkTight.Execution.LastOccurrence
open WordRAM

def clamp (cut : Nat) (d : Interval) : Interval :=
  ⟨min d.high (max cut d.low), d.high, d.backward⟩

def clampDescriptors (cut : Nat) (ds : List Interval) : List Interval := ds.map (clamp cut)

def ordered (backward : Bool) (ds : List Interval) : List Interval :=
  if backward then ds.reverse else ds

def preparedDescriptors (backward : Bool) (cut : Nat) (ds : List Interval) : List Interval :=
  (ordered backward ds).map fun d => ⟨(clamp cut d).low, d.high, backward⟩

@[simp] theorem preparedDescriptors_length (backward : Bool) (cut : Nat) (ds : List Interval) :
    (preparedDescriptors backward cut ds).length = ds.length := by
  cases backward <;> simp [preparedDescriptors, ordered]

theorem clamp_valid {base : List Nat} {d : Interval} (hd : d.Valid base) (cut : Nat) :
    (clamp cut d).Valid base := ⟨Nat.min_le_left _ _, hd.2⟩

theorem clamp_length_le {d : Interval} (hd : d.low ≤ d.high) (cut : Nat) :
    (clamp cut d).length ≤ d.length := by
  simp only [clamp, Interval.length]
  omega

theorem clampDescriptors_valid {base : List Nat} {ds : List Interval}
    (hd : ∀ d ∈ ds, d.Valid base) (cut : Nat) :
    ∀ d ∈ clampDescriptors cut ds, d.Valid base := by
  intro d hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact clamp_valid (hd e he) cut

theorem preparedDescriptors_valid {base : List Nat} {ds : List Interval}
    (hd : ∀ d ∈ ds, d.Valid base) (backward : Bool) (cut : Nat) :
    ∀ d ∈ preparedDescriptors backward cut ds, d.Valid base := by
  intro d hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ ds := by cases backward <;> simpa [ordered] using he
  exact ⟨Nat.min_le_left _ _, (hd e he').2⟩

theorem preparedDescriptors_false {ds : List Interval}
    (hf : ∀ d ∈ ds, d.backward = false) (cut : Nat) :
    preparedDescriptors false cut ds = clampDescriptors cut ds := by
  simp only [preparedDescriptors, ordered, Bool.false_eq_true, ite_false, clampDescriptors]
  apply List.map_congr_left
  intro d hd
  simp [clamp, hf d hd]

theorem preparedDescriptors_true {ds : List Interval}
    (hf : ∀ d ∈ ds, d.backward = false) (cut : Nat) :
    preparedDescriptors true cut ds = reverseDescriptors (clampDescriptors cut ds) := by
  simp only [preparedDescriptors, ordered, ite_true, clampDescriptors, reverseDescriptors,
    ← List.map_reverse, List.map_map]
  apply List.map_congr_left
  intro d hd
  simp [clamp, Interval.reverse, hf d (List.mem_reverse.mp hd)]

theorem expand_clampDescriptors {base : List Nat} {ds : List Interval}
    (hd : ∀ d ∈ ds, d.Valid base) (cut : Nat) :
    expand base (clampDescriptors cut ds) = expand base (clipDescriptors cut ds) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hv := hd d (by simp)
    have ht := ih (fun e he => hd e (by simp [he]))
    simp only [clampDescriptors, List.map_cons, expand_cons, clipDescriptors,
      List.filterMap_cons]
    by_cases hc : cut < d.high
    · have hl : max cut d.low ≤ d.high := by unfold Interval.Valid at hv; omega
      simp only [clipInterval, hc, ite_true, expand_cons, clamp, Nat.min_eq_right hl]
      exact congrArg (List.append (view base ⟨max cut d.low, d.high, d.backward⟩)) ht
    · have hl : d.high ≤ max cut d.low := by omega
      simp only [clipInterval, hc, ite_false, clamp, Nat.min_eq_left hl]
      have he : view base ⟨d.high, d.high, d.backward⟩ = [] := by
        simp [view, Interval.length]
      rw [he, List.nil_append]
      exact ht

theorem total_clampDescriptors_le {ds : List Interval}
    (hd : ∀ d ∈ ds, d.low ≤ d.high) (cut : Nat) :
    total (clampDescriptors cut ds) ≤ total ds := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    exact Nat.add_le_add (clamp_length_le (hd d (by simp)) cut)
      (ih (fun e he => hd e (by simp [he])))

theorem total_preparedDescriptors (backward : Bool) (cut : Nat) (ds : List Interval) :
    total (preparedDescriptors backward cut ds) = total (clampDescriptors cut ds) := by
  cases backward <;>
    simp [preparedDescriptors, ordered, clampDescriptors, total, List.map_map,
      Function.comp_def, clamp, Interval.length, List.map_reverse]

theorem total_preparedDescriptors_le {ds : List Interval}
    (hd : ∀ d ∈ ds, d.low ≤ d.high) (backward : Bool) (cut : Nat) :
    total (preparedDescriptors backward cut ds) ≤ total ds := by
  rw [total_preparedDescriptors]
  exact total_clampDescriptors_le hd cut

theorem total_take_le (ds : List Interval) (i : Nat) : total (ds.take i) ≤ total ds := by
  have he := congrArg List.length (expand_split [] ds i)
  simp only [List.length_append, expand_length] at he
  omega

def clampedPair (cut : Nat) (fromDescriptors toDescriptors : List Interval) : List Interval :=
  preparedDescriptors true cut fromDescriptors ++ preparedDescriptors false cut toDescriptors

/-- Empty retained descriptors have no effect on the represented physical path. -/
theorem expand_clampedPair {base : List Nat} {fromDescriptors toDescriptors : List Interval}
    (hf : ∀ d ∈ fromDescriptors, d.Valid base) (ht : ∀ d ∈ toDescriptors, d.Valid base)
    (hff : ∀ d ∈ fromDescriptors, d.backward = false)
    (htf : ∀ d ∈ toDescriptors, d.backward = false) (cut : Nat) :
    expand base (clampedPair cut fromDescriptors toDescriptors) =
      expand base (clippedPair cut fromDescriptors toDescriptors) := by
  rw [clampedPair, clippedPair, expand_append, expand_append,
    preparedDescriptors_true hff, preparedDescriptors_false htf,
    expand_reverseDescriptors (clampDescriptors_valid hf cut), expand_clampDescriptors hf,
    expand_clampDescriptors ht]
  congr 1
  symm
  apply expand_reverseDescriptors
  intro d hd
  obtain ⟨e, he, hed⟩ := List.mem_filterMap.mp hd
  unfold clipInterval at hed
  split_ifs at hed with hc
  · cases hed
    have hv := hf e he
    exact ⟨by dsimp only; unfold Interval.Valid at hv; omega, hv.2⟩

def treeQueryDescriptors (tree : Tree) (fromSteps toSteps : List Bool) : List Interval :=
  let fromDs := descriptors tree fromSteps
  let toDs := descriptors tree toSteps
  clampedPair (intersectionMaximum fromDs toDs - 1) fromDs toDs

theorem treeQueryDescriptors_spec {tree : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat} (fromRoute : Route tree fromSteps fromLabels)
    (toRoute : Route tree toSteps toLabels) (heavy : Heavy tree) :
    (∀ d ∈ treeQueryDescriptors tree fromSteps toSteps, d.Valid (layout tree)) ∧
      expand (layout tree) (treeQueryDescriptors tree fromSteps toSteps) =
        betweenLabels tree fromSteps toSteps ∧
      (treeQueryDescriptors tree fromSteps toSteps).length ≤ 2 * (Nat.log 2 tree.numNodes + 1) := by
  have hf := descriptors_valid fromRoute
  have ht := descriptors_valid toRoute
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact preparedDescriptors_valid hf true _ d hd
    · exact preparedDescriptors_valid ht false _ d hd
  · unfold treeQueryDescriptors
    rw [expand_clampedPair hf ht (descriptors_forward fromRoute) (descriptors_forward toRoute)]
    change expand (layout tree)
      (queryDescriptors (descriptors tree fromSteps) (descriptors tree toSteps)) = _
    rw [queryDescriptors_correct fromRoute toRoute, (betweenDescriptors_spec fromRoute toRoute heavy).2.1]
  · simp only [treeQueryDescriptors, clampedPair, List.length_append, preparedDescriptors_length]
    have hf' := descriptors_count_log fromRoute heavy
    have ht' := descriptors_count_log toRoute heavy
    omega

/-- The fixed-size output arrays still satisfy the graph reporter with the derived
quadratic logarithmic per-label bound. -/
theorem report_clamped_tree_path {G : SimpleGraph Nat} {tree : Tree}
    {fromSteps toSteps : List Bool} {fromLabels toLabels : List Nat}
    (fromRoute : Route tree fromSteps fromLabels) (toRoute : Route tree toSteps toLabels)
    (heavy : Heavy tree) (hc : Compatible (fun a b => a = b ∨ G.Adj a b) tree)
    (w : Nat) (old : List Nat) (maximum : Nat) :
    let base := layout tree
    let ds := treeQueryDescriptors tree fromSteps toSteps
    ∃ hne : expand base ds ≠ [],
      ∃ hwalk : (expand base ds).IsChain (fun a b => a = b ∨ G.Adj a b),
        Meets w compactProgram 0 ((graphReportSpec w base ds old maximum hne hwalk).withCost
          fun _ _ => 1212 * (compactPath base ds hne hwalk).support.length *
            (Nat.log 2 tree.numNodes + 1) ^ 2 + 30) := by
  intro base ds
  have hs := treeQueryDescriptors_spec fromRoute toRoute heavy
  have he := betweenLabels_endpoints fromRoute toRoute
  have hn : expand base ds ≠ [] := by simpa only [base, ds, hs.2.1] using he.1
  have hw : (expand base ds).IsChain (fun a b => a = b ∨ G.Adj a b) := by
    rw [show expand base ds = betweenLabels tree fromSteps toSteps from hs.2.1]
    apply betweenLabels_chain fromRoute toRoute hc
    · intro a b h
      exact h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
    · intro a
      exact Or.inl rfl
  refine ⟨hn, hw, (compactProgram_meets_path w base ds old maximum hn hw).withCost_mono ?_⟩
  intro _ _
  have hr := reportStepCost_le base ds
  have hm := hs.2.2
  simp only [base, layout_length] at hr
  have hp := Nat.mul_le_mul_right (Nat.log 2 tree.numNodes + 1) hm
  have hb : reportStepCost base ds ≤ 1212 * (Nat.log 2 tree.numNodes + 1) ^ 2 := by
    dsimp only [ds] at hr ⊢
    nlinarith [Nat.zero_le (Nat.log 2 tree.numNodes)]
  have hh := Nat.mul_le_mul_left (compactPath base ds hn hw).support.length hb
  nlinarith

end BuyAtBulkTight.Execution.HeavyTree
