import BuyAtBulkTight.Execution.HeavyTreeCommonAncestor

/-!
# Exact endpoint descriptors by clipping at the common ancestor

The two short root-route lists are clipped at the largest common physical position.
Their reversed/forward concatenation is literally `betweenDescriptors`, the list already
connected to the genuine graph-path reporter. This proves that the query introduces no
detour above the branch point, even when different physical nodes have equal graph labels.
-/

namespace BuyAtBulkTight.Execution.HeavyTree

open BuyAtBulkTight.Execution.CompactIntervals

def clipInterval (cut : Nat) (d : Interval) : Option Interval :=
  if cut < d.high then some ⟨max cut d.low, d.high, d.backward⟩ else none

def clipDescriptors (cut : Nat) (ds : List Interval) : List Interval :=
  ds.filterMap (clipInterval cut)

@[simp] theorem clipDescriptors_append (cut : Nat) (xs ys : List Interval) :
    clipDescriptors cut (xs ++ ys) = clipDescriptors cut xs ++ clipDescriptors cut ys := by
  simp [clipDescriptors]

theorem clipDescriptors_length (cut : Nat) (ds : List Interval) :
    (clipDescriptors cut ds).length ≤ ds.length := List.length_filterMap_le _ _

private theorem clipInterval_shift (offset cut : Nat) (d : Interval) :
    clipInterval (offset + cut) (Interval.shift offset d) =
      (clipInterval cut d).map (Interval.shift offset) := by
  cases d with
  | mk low high backward =>
    unfold clipInterval Interval.shift
    dsimp only
    by_cases hc : cut < high
    · rw [if_pos hc, if_pos (by omega)]
      simp only [Option.map_some]
      congr 2
      omega
    · rw [if_neg hc, if_neg (by omega)]
      rfl

theorem clipDescriptors_shift (offset cut : Nat) (ds : List Interval) :
    clipDescriptors (offset + cut) (ds.map (Interval.shift offset)) =
      (clipDescriptors cut ds).map (Interval.shift offset) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [clipDescriptors, List.map_cons, List.filterMap_cons, clipInterval_shift]
    cases h : clipInterval cut d <;> simp_all [clipDescriptors]

theorem descriptors_positive {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) : ∀ d ∈ descriptors tree steps, d.low < d.high := by
  induction route with
  | here =>
    intro d hd
    have he : d = ⟨0, 1, false⟩ := List.mem_singleton.mp hd
    rw [he]
    decide
  | @left a left right steps labels route ih =>
    obtain ⟨high, rest, heq, hpos, -, -⟩ := descriptors_spec route
    intro d hd
    simp only [descriptors, heq, prependHeavy, List.mem_cons] at hd
    rcases hd with rfl | hd
    · dsimp only; omega
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      have hh := ih e (by simp [heq, he])
      simpa only [Interval.shift, Nat.add_lt_add_iff_left] using hh
  | right route ih =>
    intro d hd
    simp only [descriptors, List.mem_cons] at hd
    rcases hd with rfl | hd
    · decide
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      have hh := ih e he
      simpa only [Interval.shift, Nat.add_lt_add_iff_left] using hh

theorem clipDescriptors_zero {ds : List Interval} (hp : ∀ d ∈ ds, d.low < d.high) :
    clipDescriptors 0 ds = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hh : 0 < d.high := (Nat.zero_le d.low).trans_lt (hp d (by simp))
    simp only [clipDescriptors, List.filterMap_cons, clipInterval, hh, ite_true,
      Nat.zero_max, List.filterMap_cons]
    have he : ({low := d.low, high := d.high, backward := d.backward} : Interval) = d := rfl
    rw [he]
    exact congrArg (List.cons d) (ih (fun e he => hp e (by simp [he])))

theorem clipDescriptors_prependHeavy {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) (cut : Nat) :
    clipDescriptors (1 + cut) (prependHeavy (descriptors tree steps)) =
      (clipDescriptors cut (descriptors tree steps)).map (Interval.shift 1) := by
  obtain ⟨high, rest, heq, hpos, -, -⟩ := descriptors_spec route
  rw [heq]
  simp only [prependHeavy, clipDescriptors, List.filterMap_cons]
  have ht := clipDescriptors_shift 1 cut rest
  unfold clipDescriptors at ht
  rw [ht]
  by_cases hc : cut < high
  · simp only [clipInterval, hc, ite_true, show 1 + cut < high + 1 by omega,
      Nat.max_zero, List.map_cons, Interval.shift]
    congr 2 <;> omega
  · simp only [clipInterval, hc, ite_false, show ¬ 1 + cut < high + 1 by omega]

theorem clipDescriptors_light (offset cut : Nat) (hoffset : 1 ≤ offset)
    (ds : List Interval) :
    clipDescriptors (offset + cut) (⟨0, 1, false⟩ :: ds.map (Interval.shift offset)) =
      (clipDescriptors cut ds).map (Interval.shift offset) := by
  have hc : ¬ offset + cut < 1 := by omega
  simp only [clipDescriptors, List.filterMap_cons, clipInterval, hc, ite_false]
  exact clipDescriptors_shift offset cut ds

theorem reverseDescriptors_shift (offset : Nat) (ds : List Interval) :
    reverseDescriptors (ds.map (Interval.shift offset)) =
      (reverseDescriptors ds).map (Interval.shift offset) := by
  simp only [reverseDescriptors, ← List.map_reverse, List.map_map]
  rfl

theorem commonAncestor_offset {tree : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat} (fromRoute : Route tree fromSteps fromLabels)
    (toRoute : Route tree toSteps toLabels) (offset : Nat) :
    commonAncestor tree fromSteps toSteps offset =
      offset + commonAncestor tree fromSteps toSteps 0 := by
  induction fromRoute generalizing toSteps toLabels offset with
  | here => simp [commonAncestor]
  | left fromRoute ih =>
    cases toRoute with
    | here => simp [commonAncestor]
    | left toRoute =>
      simp only [commonAncestor]
      rw [ih toRoute (offset + 1), ih toRoute (0 + 1)]
      omega
    | right => simp [commonAncestor]
  | right fromRoute ih =>
    cases toRoute with
    | here => simp [commonAncestor]
    | left => simp [commonAncestor]
    | right toRoute =>
      simp only [commonAncestor]
      rw [ih toRoute _, ih toRoute (0 + 1 + _)]
      omega

def clippedPair (cut : Nat) (fromDescriptors toDescriptors : List Interval) : List Interval :=
  reverseDescriptors (clipDescriptors cut fromDescriptors) ++ clipDescriptors cut toDescriptors

/-- Exact list equality with the already verified physical branch-point construction. -/
theorem clippedPair_eq_betweenDescriptors {tree : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat} (fromRoute : Route tree fromSteps fromLabels)
    (toRoute : Route tree toSteps toLabels) :
    clippedPair (commonAncestor tree fromSteps toSteps 0)
      (descriptors tree fromSteps) (descriptors tree toSteps) =
      betweenDescriptors tree fromSteps toSteps := by
  induction fromRoute generalizing toSteps toLabels with
  | here a left right =>
    simp only [commonAncestor, clippedPair, betweenDescriptors, rootPair,
      clipDescriptors_zero (descriptors_positive (.here a left right)),
      clipDescriptors_zero (descriptors_positive toRoute)]
  | @left a left right fromSteps fromLabels fromRoute ih =>
    cases toRoute with
    | here =>
      simp only [commonAncestor, clippedPair, betweenDescriptors, rootPair,
        clipDescriptors_zero (descriptors_positive (.left fromRoute)),
        clipDescriptors_zero (descriptors_positive (.here a left right))]
    | left toRoute =>
      simp only [commonAncestor, descriptors, betweenDescriptors, clippedPair]
      rw [commonAncestor_offset fromRoute toRoute, show 0 + 1 = 1 by omega,
        clipDescriptors_prependHeavy fromRoute, clipDescriptors_prependHeavy toRoute,
        reverseDescriptors_shift, ← List.map_append]
      exact congrArg _ (ih toRoute)
    | right toRoute =>
      simp only [commonAncestor, clippedPair, betweenDescriptors, rootPair,
        clipDescriptors_zero (descriptors_positive (.left fromRoute)),
        clipDescriptors_zero (descriptors_positive (.right toRoute))]
  | @right a left right fromSteps fromLabels fromRoute ih =>
    cases toRoute with
    | here =>
      simp only [commonAncestor, clippedPair, betweenDescriptors, rootPair,
        clipDescriptors_zero (descriptors_positive (.right fromRoute)),
        clipDescriptors_zero (descriptors_positive (.here a left right))]
    | left toRoute =>
      simp only [commonAncestor, clippedPair, betweenDescriptors, rootPair,
        clipDescriptors_zero (descriptors_positive (.right fromRoute)),
        clipDescriptors_zero (descriptors_positive (.left toRoute))]
    | right toRoute =>
      simp only [commonAncestor, descriptors, betweenDescriptors, clippedPair]
      rw [commonAncestor_offset fromRoute toRoute]
      have ho : 0 + 1 + left.numNodes = left.numNodes + 1 := by omega
      rw [ho, clipDescriptors_light _ _ (by omega), clipDescriptors_light _ _ (by omega),
        reverseDescriptors_shift, ← List.map_append]
      exact congrArg _ (ih toRoute)

/-- A query uses only the two collected interval lists. Its result is the precise
descriptor list already connected to the original graph-path reporter. -/
def queryDescriptors (fromDescriptors toDescriptors : List Interval) : List Interval :=
  clippedPair (intersectionMaximum fromDescriptors toDescriptors - 1)
    fromDescriptors toDescriptors

theorem queryDescriptors_correct {tree : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat} (fromRoute : Route tree fromSteps fromLabels)
    (toRoute : Route tree toSteps toLabels) :
    queryDescriptors (descriptors tree fromSteps) (descriptors tree toSteps) =
      betweenDescriptors tree fromSteps toSteps := by
  rw [queryDescriptors, intersectionMaximum_commonAncestor fromRoute toRoute,
    Nat.add_sub_cancel, clippedPair_eq_betweenDescriptors fromRoute toRoute]

end BuyAtBulkTight.Execution.HeavyTree
