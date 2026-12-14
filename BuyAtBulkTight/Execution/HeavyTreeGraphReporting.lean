import BuyAtBulkTight.Execution.HeavyTreePaths
import BuyAtBulkTight.Execution.CompactReporterProgram

/-!
# Graph-correct reporting with a proved logarithmic descriptor bound

Compatibility checks every physical parent-child edge against the original graph;
equal-label attachment edges are permitted. The descriptor bound is derived from the
constructed heavy tree and is substituted into the actual compact machine cost.
-/

namespace BuyAtBulkTight.Execution.HeavyTree

open BuyAtBulkTight.Execution.CompactIntervals
open BuyAtBulkTight.Execution.LastOccurrence
open WordRAM

def rootRelated (R : Nat → Nat → Prop) (a : Nat) : Tree → Prop
  | .nil => True
  | .node b _ _ => R a b

def Compatible (R : Nat → Nat → Prop) : Tree → Prop
  | .nil => True
  | .node a left right => Compatible R left ∧ Compatible R right ∧
    rootRelated R a left ∧ rootRelated R a right

@[simp] theorem rootRelated_heavyFirst (R : Nat → Nat → Prop) (a : Nat) (tree : Tree) :
    rootRelated R a (heavyFirst tree) = rootRelated R a tree := by
  cases tree with
  | nil => rfl
  | node b left right => simp only [heavyFirst]; split <;> rfl

theorem Compatible.heavyFirst {R : Nat → Nat → Prop} {tree : Tree}
    (hc : Compatible R tree) : Compatible R (heavyFirst tree) := by
  induction tree with
  | nil => trivial
  | node a left right ihl ihr =>
    have hl := ihl hc.1
    have hr := ihr hc.2.1
    simp only [BuyAtBulkTight.Execution.HeavyTree.heavyFirst]
    split <;> simp only [Compatible, rootRelated_heavyFirst]
    · exact ⟨hr, hl, hc.2.2.2, hc.2.2.1⟩
    · exact ⟨hl, hr, hc.2.2.1, hc.2.2.2⟩

/-- Track the same physical occurrence when the computed heavy ordering swaps children. -/
def reorderedSteps : Tree → List Bool → List Bool
  | .nil, _ => []
  | .node _ _ _, [] => []
  | .node _ left right, false :: steps =>
    (decide (left.numNodes < right.numNodes)) :: reorderedSteps left steps
  | .node _ left right, true :: steps =>
    (!(decide (left.numNodes < right.numNodes))) :: reorderedSteps right steps

theorem Route.reordered {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) :
    Route (heavyFirst tree) (reorderedSteps tree steps) labels := by
  induction route with
  | here a left right =>
    simp only [heavyFirst, reorderedSteps]
    split <;> exact .here _ _ _
  | left route ih =>
    simp only [heavyFirst, heavyFirst_size, reorderedSteps]
    split_ifs with hc
    · simpa only [hc, decide_true] using Route.right ih
    · simpa only [hc, decide_false] using Route.left ih
  | right route ih =>
    simp only [heavyFirst, heavyFirst_size, reorderedSteps]
    split_ifs with hc
    · simpa only [hc, decide_true, Bool.not_true] using Route.left ih
    · simpa only [hc, decide_false, Bool.not_false] using Route.right ih

theorem Route.head_node {a : Nat} {left right : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route (.node a left right) steps labels) : labels.head? = some a := by
  cases route <;> rfl

theorem Route.head_related {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) {R : Nat → Nat → Prop} {a : Nat}
    (hr : rootRelated R a tree) : ∀ b ∈ labels.head?, R a b := by
  cases route <;> simpa [rootRelated] using hr

theorem Route.chain {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) {R : Nat → Nat → Prop} (hc : Compatible R tree) :
    labels.IsChain R := by
  induction route with
  | here => simp
  | left route ih => exact (ih hc.1).cons (route.head_related hc.2.2.1)
  | right route ih => exact (ih hc.2.1).cons (route.head_related hc.2.2.2)

theorem rootPair_chain {a : Nat} {left right : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat}
    (fromRoute : Route (.node a left right) fromSteps fromLabels)
    (toRoute : Route (.node a left right) toSteps toLabels)
    {R : Nat → Nat → Prop} (hc : Compatible R (.node a left right))
    (hsym : Symmetric R) (hrefl : Reflexive R) :
    (fromLabels.reverse ++ toLabels).IsChain R := by
  apply (List.isChain_reverse.mpr ((fromRoute.chain hc).imp (by
    intro a b h
    exact hsym h))).append
    (toRoute.chain hc)
  intro x hx y hy
  rw [List.getLast?_reverse, fromRoute.head_node] at hx
  rw [toRoute.head_node] at hy
  simp only [Option.mem_some_iff] at hx hy
  subst x
  subst y
  exact hrefl a

private theorem pair_endpoints {xs ys : List Nat} (hx : xs ≠ []) (hy : ys ≠ []) :
    xs.reverse ++ ys ≠ [] ∧ (xs.reverse ++ ys).head? = xs.getLast? ∧
      (xs.reverse ++ ys).getLast? = ys.getLast? := by
  refine ⟨by simp [hy], ?_, List.getLast?_append_of_ne_nil _ hy⟩
  rw [List.head?_append_of_ne_nil _ (by simpa using hx), List.head?_reverse]

theorem betweenLabels_endpoints {tree : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat} (fromRoute : Route tree fromSteps fromLabels)
    (toRoute : Route tree toSteps toLabels) :
    betweenLabels tree fromSteps toSteps ≠ [] ∧
      (betweenLabels tree fromSteps toSteps).head? = fromLabels.getLast? ∧
      (betweenLabels tree fromSteps toSteps).getLast? = toLabels.getLast? := by
  induction fromRoute generalizing toSteps toLabels with
  | here a left right =>
    simpa only [betweenLabels, Route.labels (.here a left right), toRoute.labels] using
      pair_endpoints (Route.nonempty (.here a left right)) toRoute.nonempty
  | @left a left right fromSteps fromLabels fromRoute ih =>
    cases toRoute with
    | here =>
      simpa only [betweenLabels, Route.labels (.left fromRoute), Route.labels (.here a left right)] using
        pair_endpoints (by simp : a :: fromLabels ≠ []) (by simp : [a] ≠ [])
    | left toRoute =>
      simpa only [betweenLabels, List.getLast?_cons_of_ne_nil fromRoute.nonempty,
        List.getLast?_cons_of_ne_nil toRoute.nonempty] using ih toRoute
    | right toRoute =>
      simpa only [betweenLabels, Route.labels (.left fromRoute), Route.labels (.right toRoute)] using
        pair_endpoints (by simp : a :: fromLabels ≠ [])
          (Route.nonempty (.right (a := a) (left := left) toRoute))
  | @right a left right fromSteps fromLabels fromRoute ih =>
    cases toRoute with
    | here =>
      simpa only [betweenLabels, Route.labels (.right fromRoute), Route.labels (.here a left right)] using
        pair_endpoints (by simp : a :: fromLabels ≠ []) (by simp : [a] ≠ [])
    | left toRoute =>
      simpa only [betweenLabels, Route.labels (.right fromRoute), Route.labels (.left toRoute)] using
        pair_endpoints (by simp : a :: fromLabels ≠ [])
          (Route.nonempty (.left (a := a) (right := right) toRoute))
    | right toRoute =>
      simpa only [betweenLabels, List.getLast?_cons_of_ne_nil fromRoute.nonempty,
        List.getLast?_cons_of_ne_nil toRoute.nonempty] using ih toRoute

theorem betweenLabels_chain {tree : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat} (fromRoute : Route tree fromSteps fromLabels)
    (toRoute : Route tree toSteps toLabels) {R : Nat → Nat → Prop}
    (hc : Compatible R tree) (hsym : Symmetric R) (hrefl : Reflexive R) :
    (betweenLabels tree fromSteps toSteps).IsChain R := by
  induction fromRoute generalizing toSteps toLabels with
  | here a left right =>
    simpa only [betweenLabels, Route.labels (.here a left right), toRoute.labels] using
      rootPair_chain (.here a left right) toRoute hc hsym hrefl
  | @left a left right fromSteps fromLabels fromRoute ih =>
    cases toRoute with
    | here =>
      simpa only [betweenLabels, Route.labels (.left fromRoute), Route.labels (.here a left right)] using
        rootPair_chain (.left fromRoute) (.here a left right) hc hsym hrefl
    | left toRoute => exact ih toRoute hc.1
    | right toRoute =>
      simpa only [betweenLabels, Route.labels (.left fromRoute), Route.labels (.right toRoute)] using
        rootPair_chain (.left fromRoute) (.right toRoute) hc hsym hrefl
  | @right a left right fromSteps fromLabels fromRoute ih =>
    cases toRoute with
    | here =>
      simpa only [betweenLabels, Route.labels (.right fromRoute), Route.labels (.here a left right)] using
        rootPair_chain (.right fromRoute) (.here a left right) hc hsym hrefl
    | left toRoute =>
      simpa only [betweenLabels, Route.labels (.right fromRoute), Route.labels (.left toRoute)] using
        rootPair_chain (.right fromRoute) (.left toRoute) hc hsym hrefl
    | right toRoute => exact ih toRoute hc.2.1

theorem between_reportStepCost {tree : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat} (fromRoute : Route tree fromSteps fromLabels)
    (toRoute : Route tree toSteps toLabels) (heavy : Heavy tree) :
    reportStepCost (layout tree) (betweenDescriptors tree fromSteps toSteps) ≤
      1212 * (Nat.log 2 tree.numNodes + 1) ^ 2 := by
  have hd := (betweenDescriptors_spec fromRoute toRoute heavy).2.2
  have hs := reportStepCost_le (layout tree) (betweenDescriptors tree fromSteps toSteps)
  simp only [layout_length] at hs
  have hm := Nat.mul_le_mul_right (Nat.log 2 tree.numNodes + 1) hd
  nlinarith [sq_nonneg (Nat.log 2 tree.numNodes : Int)]

/-- The real compact program reports an actual path in the original graph, with its
cost bound using the descriptor theorem rather than an assumed descriptor count. -/
theorem report_tree_path {G : SimpleGraph Nat} {tree : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat} (fromRoute : Route tree fromSteps fromLabels)
    (toRoute : Route tree toSteps toLabels) (heavy : Heavy tree)
    (hc : Compatible (fun a b => a = b ∨ G.Adj a b) tree)
    (w : Nat) (old : List Nat) (maximum : Nat) :
    let base := layout tree
    let ds := betweenDescriptors tree fromSteps toSteps
    ∃ hne : expand base ds ≠ [],
      ∃ hwalk : (expand base ds).IsChain (fun a b => a = b ∨ G.Adj a b),
        Meets w compactProgram 0 ((graphReportSpec w base ds old maximum hne hwalk).withCost
          fun _ _ => 1212 * (compactPath base ds hne hwalk).support.length *
            (Nat.log 2 tree.numNodes + 1) ^ 2 + 30) := by
  intro base ds
  have hspec := betweenDescriptors_spec fromRoute toRoute heavy
  have hends := betweenLabels_endpoints fromRoute toRoute
  have hne : expand base ds ≠ [] := by simpa only [base, ds, hspec.2.1] using hends.1
  have hwalk : (expand base ds).IsChain (fun a b => a = b ∨ G.Adj a b) := by
    rw [show expand base ds = betweenLabels tree fromSteps toSteps from hspec.2.1]
    apply betweenLabels_chain fromRoute toRoute hc
    · intro a b h
      exact h.elim (fun he => Or.inl he.symm) (fun he => Or.inr he.symm)
    · intro a
      exact Or.inl rfl
  refine ⟨hne, hwalk, (compactProgram_meets_path w base ds old maximum hne hwalk).withCost_mono ?_⟩
  intro _ _
  have hb := Nat.mul_le_mul_left (compactPath base ds hne hwalk).support.length
    (between_reportStepCost fromRoute toRoute heavy)
  dsimp only [base, ds] at *
  nlinarith

/-- Endpoints are the original occurrence labels, before heavy-child reordering.
The array is exactly the one produced by `layoutProgram_correct`. -/
theorem report_original_tree_path {G : SimpleGraph Nat} {tree : Tree}
    {fromSteps toSteps : List Bool} {fromLabels toLabels : List Nat}
    (fromRoute : Route tree fromSteps fromLabels) (toRoute : Route tree toSteps toLabels)
    (hc : Compatible (fun a b => a = b ∨ G.Adj a b) tree)
    (w : Nat) (old : List Nat) (maximum : Nat) :
    let base := layout (heavyFirst tree)
    let ds := betweenDescriptors (heavyFirst tree) (reorderedSteps tree fromSteps)
      (reorderedSteps tree toSteps)
    ∃ hne : expand base ds ≠ [],
      ∃ hwalk : (expand base ds).IsChain (fun a b => a = b ∨ G.Adj a b),
        (compactPath base ds hne hwalk).IsPath ∧
        (compactPath base ds hne hwalk).support.head? = fromLabels.getLast? ∧
        (compactPath base ds hne hwalk).support.getLast? = toLabels.getLast? ∧
        Meets w compactProgram 0 ((graphReportSpec w base ds old maximum hne hwalk).withCost
          fun _ _ => 1212 * (compactPath base ds hne hwalk).support.length *
            (Nat.log 2 tree.numNodes + 1) ^ 2 + 30) := by
  intro base ds
  obtain ⟨hne, hwalk, hrun⟩ := report_tree_path fromRoute.reordered toRoute.reordered
    (heavyFirst_heavy tree) hc.heavyFirst w old maximum
  have hspec := betweenDescriptors_spec fromRoute.reordered toRoute.reordered (heavyFirst_heavy tree)
  have hends := betweenLabels_endpoints fromRoute.reordered toRoute.reordered
  refine ⟨hne, hwalk, compactPath_isPath base ds hne hwalk, ?_, ?_, ?_⟩
  · rw [compactPath_support]
    exact (indexedErase_correct (expand base ds)).2.2.2.1.trans
      ((congrArg List.head? hspec.2.1).trans hends.2.1)
  · rw [compactPath_support]
    exact (indexedErase_correct (expand base ds)).2.2.2.2.trans
      ((congrArg List.getLast? hspec.2.1).trans hends.2.2)
  · simpa only [heavyFirst_size] using hrun

end BuyAtBulkTight.Execution.HeavyTree
