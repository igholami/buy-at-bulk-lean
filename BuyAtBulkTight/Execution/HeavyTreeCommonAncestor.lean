import BuyAtBulkTight.Execution.HeavyChainRecords
import BuyAtBulkTight.Execution.HeavyTreePaths

/-!
# Common ancestors from the actual interval lists

Physical preorder positions distinguish different occurrences even when their original
graph labels agree. The largest common position in two root routes is their actual
lowest common ancestor. Pairwise interval intersection computes this position using
only the two logarithmic descriptor lists, without traversing the physical paths.
-/

namespace BuyAtBulkTight.Execution.HeavyTree

open BuyAtBulkTight.Execution.CompactIntervals

def positions : Tree → List Bool → Nat → List Nat
  | .nil, _, _ => []
  | .node _ _ _, [], offset => [offset]
  | .node _ left _, false :: steps, offset => offset :: positions left steps (offset + 1)
  | .node _ left right, true :: steps, offset =>
      offset :: positions right steps (offset + 1 + left.numNodes)

theorem positions_mem_bounds {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) (offset : Nat) {x : Nat}
    (hx : x ∈ positions tree steps offset) : offset ≤ x ∧ x < offset + tree.numNodes := by
  induction route generalizing offset with
  | here a left right => simp only [positions, List.mem_singleton] at hx; subst x; simp
  | left route ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [BinaryTree.numNodes]; omega
    · have hh := ih (offset + 1) hx
      simp only [BinaryTree.numNodes]; omega
  | @right a left right steps labels route ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [BinaryTree.numNodes]; omega
    · have hh := ih (offset + 1 + left.numNodes) hx
      simp only [BinaryTree.numNodes]; omega

theorem positions_root_mem {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) (offset : Nat) : offset ∈ positions tree steps offset := by
  cases route <;> exact List.mem_cons_self

/-- The reference branch-point position, computed directly from the physical routes. -/
def commonAncestor : Tree → List Bool → List Bool → Nat → Nat
  | .node _ left _, false :: fromSteps, false :: toSteps, offset =>
      commonAncestor left fromSteps toSteps (offset + 1)
  | .node _ left right, true :: fromSteps, true :: toSteps, offset =>
      commonAncestor right fromSteps toSteps (offset + 1 + left.numNodes)
  | _, _, _, offset => offset

/-- The common ancestor is the largest physical preorder position common to both routes. -/
theorem commonAncestor_spec {tree : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat} (fromRoute : Route tree fromSteps fromLabels)
    (toRoute : Route tree toSteps toLabels) (offset : Nat) :
    commonAncestor tree fromSteps toSteps offset ∈ positions tree fromSteps offset ∧
      commonAncestor tree fromSteps toSteps offset ∈ positions tree toSteps offset ∧
      ∀ x ∈ positions tree fromSteps offset, x ∈ positions tree toSteps offset →
        x ≤ commonAncestor tree fromSteps toSteps offset := by
  induction fromRoute generalizing toSteps toLabels offset with
  | here a left right =>
    refine ⟨by simp [commonAncestor, positions], ?_, ?_⟩
    · exact positions_root_mem toRoute offset
    · intro x hx _
      have he : x = offset := List.mem_singleton.mp hx
      exact he.le
  | @left a left right fromSteps fromLabels fromRoute ih =>
    cases toRoute with
    | here =>
      refine ⟨positions_root_mem (.left fromRoute) offset, by simp [commonAncestor, positions], ?_⟩
      intro x _ hx
      have he : x = offset := List.mem_singleton.mp hx
      exact he.le
    | left toRoute =>
      obtain ⟨hf, ht, hm⟩ := ih toRoute (offset + 1)
      have hb := positions_mem_bounds fromRoute (offset + 1) hf
      refine ⟨List.mem_cons_of_mem _ hf, List.mem_cons_of_mem _ ht, ?_⟩
      intro x hx hy
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_trans (by omega) hb.1
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_trans (by omega) hb.1
        · exact hm x hx hy
    | right toRoute =>
      refine ⟨positions_root_mem (.left fromRoute) offset,
        positions_root_mem (.right toRoute) offset, ?_⟩
      intro x hx hy
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_refl _
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · have hf := positions_mem_bounds fromRoute (offset + 1) hx
          have ht := positions_mem_bounds toRoute (offset + 1 + left.numNodes) hy
          omega
  | @right a left right fromSteps fromLabels fromRoute ih =>
    cases toRoute with
    | here =>
      refine ⟨positions_root_mem (.right fromRoute) offset, by simp [commonAncestor, positions], ?_⟩
      intro x _ hx
      have he : x = offset := List.mem_singleton.mp hx
      exact he.le
    | left toRoute =>
      refine ⟨positions_root_mem (.right fromRoute) offset,
        positions_root_mem (.left toRoute) offset, ?_⟩
      intro x hx hy
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_refl _
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · have hf := positions_mem_bounds fromRoute (offset + 1 + left.numNodes) hx
          have ht := positions_mem_bounds toRoute (offset + 1) hy
          omega
    | right toRoute =>
      obtain ⟨hf, ht, hm⟩ := ih toRoute (offset + 1 + left.numNodes)
      have hb := positions_mem_bounds fromRoute (offset + 1 + left.numNodes) hf
      refine ⟨List.mem_cons_of_mem _ hf, List.mem_cons_of_mem _ ht, ?_⟩
      intro x hx hy
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_trans (by omega) hb.1
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_trans (by omega) hb.1
        · exact hm x hx hy

/-- Relabel physical nodes by their preorder positions, preserving the tree shape. -/
def numbered : Tree → Nat → Tree
  | .nil, _ => .nil
  | .node _ left right, offset => .node offset (numbered left (offset + 1))
      (numbered right (offset + 1 + left.numNodes))

@[simp] theorem numbered_size (tree : Tree) (offset : Nat) :
    (numbered tree offset).numNodes = tree.numNodes := by
  induction tree generalizing offset <;> simp_all [numbered]

theorem numbered_layout (tree : Tree) (offset : Nat) :
    layout (numbered tree offset) = List.range' offset tree.numNodes := by
  induction tree generalizing offset with
  | nil => rfl
  | node a left right ihl ihr =>
    simp only [numbered, layout, ihl, ihr, List.range'_append_1, BinaryTree.numNodes,
      List.range'_succ]

theorem Route.numbered {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) (offset : Nat) :
    Route (numbered tree offset) steps (positions tree steps offset) := by
  induction route generalizing offset with
  | here => exact .here _ _ _
  | left route ih => exact .left (ih _)
  | right route ih => exact .right (ih _)

theorem numbered_descriptors {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) (offset : Nat) :
    descriptors (numbered tree offset) steps = descriptors tree steps := by
  induction route generalizing offset with
  | here => rfl
  | left route ih => simp [numbered, descriptors, ih]
  | right route ih => simp [numbered, descriptors, numbered_size, ih]

theorem positions_expand {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) :
    expand (List.range tree.numNodes) (descriptors tree steps) = positions tree steps 0 := by
  have hs := descriptors_expand (route.numbered 0)
  simpa only [numbered_layout, numbered_descriptors route, List.range_eq_range'] using hs

def Covers (ds : List Interval) (x : Nat) : Prop :=
  ∃ d ∈ ds, d.low ≤ x ∧ x < d.high

theorem descriptors_forward {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) : ∀ d ∈ descriptors tree steps, d.backward = false := by
  induction route with
  | here =>
    intro d hd
    have he : d = ⟨0, 1, false⟩ := List.mem_singleton.mp hd
    rw [he]
  | @left a left right steps labels route ih =>
    obtain ⟨high, rest, heq, -, -, -⟩ := descriptors_spec route
    intro d hd
    simp only [descriptors, heq, prependHeavy, List.mem_cons] at hd
    rcases hd with rfl | hd
    · rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      exact ih e (by simp [heq, he])
  | right route ih =>
    intro d hd
    simp only [descriptors, List.mem_cons] at hd
    rcases hd with rfl | hd
    · rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      exact ih e he

theorem mem_view_range {N x : Nat} {d : Interval}
    (hd : d.Valid (List.range N)) (hf : d.backward = false) :
    x ∈ view (List.range N) d ↔ d.low ≤ x ∧ x < d.high := by
  simp only [view, List.mem_map]
  constructor
  · rintro ⟨i, hi, he⟩
    have hip := d.position_bounds hd (List.mem_range.mp hi)
    rw [List.getD_eq_getElem _ _ hip.2.2, List.getElem_range] at he
    subst x
    exact ⟨hip.1, hip.2.1⟩
  · intro hx
    have hlen : x - d.low < d.length := by unfold Interval.length; omega
    refine ⟨x - d.low, List.mem_range.mpr hlen, ?_⟩
    have hp : d.position (x - d.low) = x := by
      simp only [Interval.position, hf, Bool.false_eq_true, ite_false]
      omega
    have hN : x < (List.range N).length := by
      have hv := hd.2
      omega
    rw [hp, List.getD_eq_getElem _ _ hN, List.getElem_range]

theorem covers_descriptors {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) (x : Nat) :
    Covers (descriptors tree steps) x ↔ x ∈ positions tree steps 0 := by
  rw [← positions_expand route]
  simp only [Covers, expand, List.mem_flatMap]
  apply exists_congr
  intro d
  apply and_congr_right
  intro hd
  exact (mem_view_range (by
    have hv := descriptors_valid route d hd
    simpa only [Interval.Valid, List.length_range, layout_length] using hv)
    (descriptors_forward route d hd)).symm

/-- The one-based largest point of overlap, or zero when the two intervals are disjoint. -/
def overlap (d e : Interval) : Nat :=
  if max d.low e.low < min d.high e.high then min d.high e.high else 0

def rowMaximum (d : Interval) : List Interval → Nat
  | [] => 0
  | e :: es => max (overlap d e) (rowMaximum d es)

def intersectionMaximum : List Interval → List Interval → Nat
  | [], _ => 0
  | d :: ds, es => max (rowMaximum d es) (intersectionMaximum ds es)

theorem rowMaximum_le {d : Interval} {es : List Interval} {B : Nat}
    (hh : ∀ e ∈ es, overlap d e ≤ B) : rowMaximum d es ≤ B := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih => exact max_le (hh e (by simp)) (ih (fun e he => hh e (by simp [he])))

theorem overlap_le_rowMaximum {d e : Interval} {es : List Interval} (he : e ∈ es) :
    overlap d e ≤ rowMaximum d es := by
  induction es with
  | nil => simp at he
  | cons f es ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact Nat.le_max_left _ _
    · exact (ih he).trans (Nat.le_max_right _ _)

theorem intersectionMaximum_le {ds es : List Interval} {B : Nat}
    (hh : ∀ d ∈ ds, ∀ e ∈ es, overlap d e ≤ B) : intersectionMaximum ds es ≤ B := by
  induction ds with
  | nil => exact Nat.zero_le _
  | cons d ds ih =>
    exact max_le (rowMaximum_le (hh d (by simp)))
      (ih (fun d hd => hh d (by simp [hd])))

theorem overlap_le_intersectionMaximum {d e : Interval} {ds es : List Interval}
    (hd : d ∈ ds) (he : e ∈ es) : overlap d e ≤ intersectionMaximum ds es := by
  induction ds with
  | nil => simp at hd
  | cons f ds ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · exact (overlap_le_rowMaximum he).trans (Nat.le_max_left _ _)
    · exact (ih hd).trans (Nat.le_max_right _ _)

/-- The array scan's mathematical result is the true physical common ancestor plus one. -/
theorem intersectionMaximum_commonAncestor {tree : Tree} {fromSteps toSteps : List Bool}
    {fromLabels toLabels : List Nat} (fromRoute : Route tree fromSteps fromLabels)
    (toRoute : Route tree toSteps toLabels) :
    intersectionMaximum (descriptors tree fromSteps) (descriptors tree toSteps) =
      commonAncestor tree fromSteps toSteps 0 + 1 := by
  obtain ⟨hf, ht, hm⟩ := commonAncestor_spec fromRoute toRoute 0
  apply Nat.le_antisymm
  · apply intersectionMaximum_le
    intro d hd e he
    unfold overlap
    split_ifs with ho
    · have hdf : Covers (descriptors tree fromSteps) (min d.high e.high - 1) :=
        ⟨d, hd, by omega, by omega⟩
      have het : Covers (descriptors tree toSteps) (min d.high e.high - 1) :=
        ⟨e, he, by omega, by omega⟩
      have hh := hm _ ((covers_descriptors fromRoute _).mp hdf)
        ((covers_descriptors toRoute _).mp het)
      omega
    · exact Nat.zero_le _
  · obtain ⟨d, hd, hdf⟩ := (covers_descriptors fromRoute _).mpr hf
    obtain ⟨e, he, het⟩ := (covers_descriptors toRoute _).mpr ht
    have hov : commonAncestor tree fromSteps toSteps 0 + 1 ≤ overlap d e := by
      unfold overlap
      rw [if_pos (by omega)]
      omega
    exact hov.trans (overlap_le_intersectionMaximum hd he)

end BuyAtBulkTight.Execution.HeavyTree
