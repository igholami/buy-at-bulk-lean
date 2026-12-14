import BuyAtBulkTight.Execution.HeavyTreeDescriptors

/-!
# Exact descriptors for arbitrary paths in a physical heavy-first tree

Common initial child steps are removed before the two arms are joined. Consequently
the represented walk turns at the actual lowest common ancestor, rather than taking
an extra excursion to the component root. Its join repeats only that ancestor's label,
which is an allowed equal-label attachment in the reporting specification.
-/

namespace BuyAtBulkTight.Execution.HeavyTree

open BuyAtBulkTight.Execution.CompactIntervals

def routeLabels : Tree → List Bool → List Nat
  | .nil, _ => []
  | .node a _ _, [] => [a]
  | .node a left _, false :: steps => a :: routeLabels left steps
  | .node a _ right, true :: steps => a :: routeLabels right steps

theorem Route.labels {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) : routeLabels tree steps = labels := by
  induction route <;> simp_all [routeLabels]

def rootPair (tree : Tree) (fromSteps toSteps : List Bool) : List Interval :=
  reverseDescriptors (descriptors tree fromSteps) ++ descriptors tree toSteps

theorem rootPair_spec {tree : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat} (fromRoute : Route tree fromSteps fromLabels)
    (toRoute : Route tree toSteps toLabels) (heavy : Heavy tree) :
    (∀ d ∈ rootPair tree fromSteps toSteps, d.Valid (layout tree)) ∧
      expand (layout tree) (rootPair tree fromSteps toSteps) =
        (routeLabels tree fromSteps).reverse ++ routeLabels tree toSteps ∧
      (rootPair tree fromSteps toSteps).length ≤ 2 * (Nat.log 2 tree.numNodes + 1) := by
  have hf := descriptors_valid fromRoute
  have ht := descriptors_valid toRoute
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact reverseDescriptors_valid hf d hd
    · exact ht d hd
  · rw [rootPair, expand_append, expand_reverseDescriptors hf,
      descriptors_expand fromRoute, descriptors_expand toRoute,
      fromRoute.labels, toRoute.labels]
  · have hfb := descriptors_count_log fromRoute heavy
    have htb := descriptors_count_log toRoute heavy
    simp only [rootPair, List.length_append, reverseDescriptors_length]
    omega

/-- Remove common physical ancestor steps; split only at the actual branch point. -/
def betweenDescriptors : Tree → List Bool → List Bool → List Interval
  | .node _ left _, false :: fromSteps, false :: toSteps =>
    (betweenDescriptors left fromSteps toSteps).map (Interval.shift 1)
  | .node _ left right, true :: fromSteps, true :: toSteps =>
    (betweenDescriptors right fromSteps toSteps).map (Interval.shift (left.numNodes + 1))
  | tree, fromSteps, toSteps => rootPair tree fromSteps toSteps

/-- The corresponding literal physical path, retaining its equal-label join. -/
def betweenLabels : Tree → List Bool → List Bool → List Nat
  | .node _ left _, false :: fromSteps, false :: toSteps =>
    betweenLabels left fromSteps toSteps
  | .node _ _ right, true :: fromSteps, true :: toSteps =>
    betweenLabels right fromSteps toSteps
  | tree, fromSteps, toSteps =>
    (routeLabels tree fromSteps).reverse ++ routeLabels tree toSteps

private theorem shift_spec {base : List Nat} {ds : List Interval} {labels : List Nat}
    {bound : Nat} (hs : (∀ d ∈ ds, d.Valid base) ∧ expand base ds = labels ∧ ds.length ≤ bound)
    (before after : List Nat) :
    (∀ d ∈ ds.map (Interval.shift before.length), d.Valid (before ++ base ++ after)) ∧
      expand (before ++ base ++ after) (ds.map (Interval.shift before.length)) = labels ∧
      (ds.map (Interval.shift before.length)).length ≤ bound := by
  refine ⟨?_, (expand_shift hs.1 before after).trans hs.2.1, by simpa using hs.2.2⟩
  intro d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  exact Interval.shift_valid (hs.1 e he) before after

theorem betweenDescriptors_spec {tree : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat} (fromRoute : Route tree fromSteps fromLabels)
    (toRoute : Route tree toSteps toLabels) (heavy : Heavy tree) :
    (∀ d ∈ betweenDescriptors tree fromSteps toSteps, d.Valid (layout tree)) ∧
      expand (layout tree) (betweenDescriptors tree fromSteps toSteps) =
        betweenLabels tree fromSteps toSteps ∧
      (betweenDescriptors tree fromSteps toSteps).length ≤ 2 * (Nat.log 2 tree.numNodes + 1) := by
  induction fromRoute generalizing toSteps toLabels with
  | here a left right =>
    simpa only [betweenDescriptors, betweenLabels] using rootPair_spec (.here a left right) toRoute heavy
  | @left a left right fromSteps fromLabels fromRoute ih =>
    cases heavy with
    | node hsize hleft hright =>
      cases toRoute with
      | here =>
        simpa only [betweenDescriptors, betweenLabels] using
          rootPair_spec (.left fromRoute) (.here a left right) (.node hsize hleft hright)
      | left toRoute =>
        have hs := shift_spec (ih toRoute hleft) [a] (layout right)
        simp only [List.length_singleton, List.cons_append, List.nil_append] at hs
        refine ⟨hs.1, hs.2.1, hs.2.2.trans ?_⟩
        have hl := Nat.log_mono_right (b := 2)
          (show left.numNodes ≤ (.node a left right : Tree).numNodes by
            simp only [BinaryTree.numNodes]; omega)
        omega
      | right toRoute =>
        simpa only [betweenDescriptors, betweenLabels] using
          rootPair_spec (.left fromRoute) (.right toRoute) (.node hsize hleft hright)
  | @right a left right fromSteps fromLabels fromRoute ih =>
    cases heavy with
    | node hsize hleft hright =>
      cases toRoute with
      | here =>
        simpa only [betweenDescriptors, betweenLabels] using
          rootPair_spec (.right fromRoute) (.here a left right) (.node hsize hleft hright)
      | left toRoute =>
        simpa only [betweenDescriptors, betweenLabels] using
          rootPair_spec (.right fromRoute) (.left toRoute) (.node hsize hleft hright)
      | right toRoute =>
        have hs := shift_spec (ih toRoute hright) (a :: layout left) []
        simp only [List.length_cons, layout_length, List.cons_append, List.append_nil] at hs
        refine ⟨hs.1, hs.2.1, hs.2.2.trans ?_⟩
        have hr := Nat.log_mono_right (b := 2)
          (show right.numNodes ≤ (.node a left right : Tree).numNodes by
            simp only [BinaryTree.numNodes]; omega)
        omega

end BuyAtBulkTight.Execution.HeavyTree
