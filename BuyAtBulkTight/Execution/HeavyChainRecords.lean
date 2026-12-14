import BuyAtBulkTight.Execution.HeavyTreeDescriptors
import BuyAtBulkTight.Execution.PersistentAppendMachine

/-!
# Persistent records for the actual heavy-chain descriptors

Each physical tree vertex receives three words: the beginning and end of its current
heavy interval, and a pointer to the preceding interval. A heavy-child step extends the
current interval and reuses the preceding pointer; a light-child step starts an interval
and points to the parent's record. Thus one record per physical vertex suffices for all
root-to-vertex queries. The represented lists are the descriptors already proved to
expand to the original route, rather than an assumed short list.
-/

namespace BuyAtBulkTight.Execution.HeavyTree.Chain

open BuyAtBulkTight.Execution.CompactIntervals
open BuyAtBulkTight.Execution.PersistentSequence
open WordRAM

/-- A null pointer represents the empty prior. Every other record points backwards. -/
inductive Spells (mem : Nat → Nat) (limit : Nat) : Nat → List Interval → Prop
  | nil : Spells mem limit 0 []
  | snoc {p previous low high : Nat} {prior : List Interval}
      (positive : 0 < p) (room : p + 2 < limit) (earlier : previous < p)
      (storedLow : mem p = low) (storedHigh : mem (p + 1) = high)
      (storedPrevious : mem (p + 2) = previous)
      (spells : Spells mem limit previous prior) :
      Spells mem limit p (prior ++ [⟨low, high, false⟩])

theorem Spells.root_lt {mem : Nat → Nat} {limit root : Nat} {ds : List Interval}
    (h : Spells mem limit root ds) (hl : 0 < limit) : root < limit := by
  cases h <;> omega

theorem Spells.congr {mem mem' : Nat → Nat} {limit root : Nat} {ds : List Interval}
    (h : Spells mem limit root ds) (heq : ∀ k < limit, mem' k = mem k) :
    Spells mem' limit root ds := by
  induction h with
  | nil => exact .nil
  | snoc positive room earlier low high previous hs ih =>
    exact .snoc positive room earlier (by rw [heq _ (by omega)]; exact low)
      (by rw [heq _ (by omega)]; exact high)
      (by rw [heq _ (by omega)]; exact previous) ih

theorem Spells.mono {mem : Nat → Nat} {limit limit' root : Nat} {ds : List Interval}
    (h : Spells mem limit root ds) (hle : limit ≤ limit') :
    Spells mem limit' root ds := by
  induction h with
  | nil => exact .nil
  | snoc positive room earlier low high previous hs ih =>
    exact .snoc positive (by omega) earlier low high previous ih

theorem Spells.append_record {mem : Nat → Nat} {limit root low high previous : Nat}
    {ds : List Interval} (h : Spells mem limit root ds) :
    Spells (putNode mem limit low high previous) (limit + 3) root ds :=
  (h.congr fun k hk => putNode_frame _ _ _ _ _ _ (Or.inl hk)).mono (by omega)

theorem spells_new_record {mem : Nat → Nat} {limit previous low high : Nat}
    {prior : List Interval} (h : Spells mem limit previous prior) (hl : 0 < limit) :
    Spells (putNode mem limit low high previous) (limit + 3) limit
      (prior ++ [⟨low, high, false⟩]) :=
  .snoc hl (by omega) (h.root_lt hl) (by simp) (by simp) (by simp) h.append_record

/-- This is the already verified three-store instruction body, used with record fields.
All earlier chain roots remain valid after the executed allocation. -/
theorem allocate_record_runs {w : Nat} (program : Program) (ω : Nat → Bool)
    (mem : Nat → Nat) (pos limit previous low high : Nat) {prior : List Interval}
    (h : Spells mem limit previous prior) (hl : 0 < limit)
    (hroom : limit + 3 < 2 ^ w) (hlow : low < 2 ^ w) (hhigh : high < 2 ^ w) :
    ∃ result, Runs w program ω allocate
      (startState [limit, low, high, previous] mem pos) (.returned (limit + 3)) result 20 ∧
      Spells result.mem (limit + 3) limit (prior ++ [⟨low, high, false⟩]) ∧
      (∀ saved ds, Spells mem limit saved ds → Spells result.mem (limit + 3) saved ds) ∧
      (∀ k, k < limit ∨ limit + 3 ≤ k → result.mem k = mem k) ∧ result.pos = pos := by
  refine ⟨_, allocate_runs program ω mem pos limit low high previous hroom hlow hhigh
    (by have := h.root_lt hl; omega), spells_new_record h hl, ?_, ?_, rfl⟩
  · intro saved ds hs
    exact hs.append_record
  · intro k hk
    exact putNode_frame _ _ _ _ _ _ hk

/-- The preorder position of the physical occurrence addressed by a valid route. -/
def position : Tree → List Bool → Nat → Nat
  | .nil, _, offset => offset
  | .node _ _ _, [], offset => offset
  | .node _ left _, false :: steps, offset => position left steps (offset + 1)
  | .node _ left right, true :: steps, offset =>
      position right steps (offset + 1 + left.numNodes)

theorem position_bounds {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) (offset : Nat) :
    offset ≤ position tree steps offset ∧ position tree steps offset < offset + tree.numNodes := by
  induction route generalizing offset with
  | here a left right => simp only [position, BinaryTree.numNodes]; omega
  | left route ih =>
    have hh := ih (offset + 1)
    simp only [position, BinaryTree.numNodes]
    omega
  | @right a left right steps labels route ih =>
    have hh := ih (offset + 1 + left.numNodes)
    simp only [position, BinaryTree.numNodes]
    omega

/-- Top-down description of the same intervals: the previous chain prior is shared. -/
def routeDescriptors : Tree → List Bool → Nat → Nat → List Interval → List Interval
  | .nil, _, _, _, prior => prior
  | .node _ _ _, [], offset, head, prior => prior ++ [⟨head, offset + 1, false⟩]
  | .node _ left _, false :: steps, offset, head, prior =>
      routeDescriptors left steps (offset + 1) head prior
  | .node _ left right, true :: steps, offset, head, prior =>
      routeDescriptors right steps (offset + 1 + left.numNodes)
        (offset + 1 + left.numNodes) (prior ++ [⟨head, offset + 1, false⟩])

/-- Translate a subtree's descriptor list, extending its first interval to its chain top. -/
def retarget (offset head : Nat) : List Interval → List Interval
  | [] => []
  | d :: ds => ⟨head, offset + d.high, false⟩ :: ds.map (Interval.shift offset)

private theorem shift_shift (a b : Nat) (d : Interval) :
    Interval.shift a (Interval.shift b d) = Interval.shift (a + b) d := by
  cases d
  simp [Interval.shift, Nat.add_assoc]

theorem routeDescriptors_eq {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) (offset head : Nat) (prior : List Interval) :
    routeDescriptors tree steps offset head prior =
      prior ++ retarget offset head (descriptors tree steps) := by
  induction route generalizing offset head prior with
  | here a left right => simp [routeDescriptors, descriptors, retarget]
  | @left a left right steps labels route ih =>
    obtain ⟨d, ds, heq⟩ := List.exists_cons_of_ne_nil (descriptors_nonempty route)
    simp only [routeDescriptors, ih, descriptors, heq, prependHeavy, retarget,
      List.map_map, Function.comp_def, shift_shift]
    congr 3
    omega
  | @right a left right steps labels route ih =>
    obtain ⟨high, rest, heq, -, -, -⟩ := descriptors_spec route
    simp [routeDescriptors, ih, descriptors, heq, retarget, List.map_map,
      Function.comp_def, Interval.shift, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem routeDescriptors_root {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) :
    routeDescriptors tree steps 0 0 [] = descriptors tree steps := by
  rw [routeDescriptors_eq route]
  obtain ⟨high, rest, heq, -, -, -⟩ := descriptors_spec route
  have hz : Interval.shift 0 = id := by
    funext d
    cases d
    simp [Interval.shift]
  simp [heq, retarget, hz]

/-- Actual record writes, in preorder. Its machine refinement is a separate procedure;
this function fixes every pointer and record field used by the representation proof. -/
def build (tree : Tree) (mem : Nat → Nat) (base offset head previous : Nat) : Nat → Nat :=
  match tree with
  | .nil => mem
  | .node _ left right =>
    let here := base + 3 * offset
    let first := putNode mem here head (offset + 1) previous
    let afterLeft := build left first base (offset + 1) head previous
    build right afterLeft base (offset + 1 + left.numNodes)
      (offset + 1 + left.numNodes) here

theorem build_frame (tree : Tree) (mem : Nat → Nat) (base offset head previous k : Nat)
    (hk : k < base + 3 * offset ∨ base + 3 * (offset + tree.numNodes) ≤ k) :
    build tree mem base offset head previous k = mem k := by
  induction tree generalizing mem offset head previous with
  | nil => rfl
  | node a left right ihl ihr =>
    simp only [build]
    rw [ihr _ _ _ _ (by simp only [BinaryTree.numNodes] at hk; omega),
      ihl _ _ _ _ (by simp only [BinaryTree.numNodes] at hk; omega)]
    exact putNode_frame _ _ _ _ _ _ (by simp only [BinaryTree.numNodes] at hk; omega)

/-- Every saved physical occurrence points to its exact route descriptors after the
single shared record construction. No list is stored separately for each query. -/
theorem build_spells {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) (mem : Nat → Nat) (base offset head previous : Nat)
    (hbase : 0 < base) {prior : List Interval}
    (hprefix : Spells mem (base + 3 * offset) previous prior) :
    Spells (build tree mem base offset head previous)
      (base + 3 * (offset + tree.numNodes)) (base + 3 * position tree steps offset)
      (routeDescriptors tree steps offset head prior) := by
  induction route generalizing mem offset head previous prior with
  | here a left right =>
    let here := base + 3 * offset
    let first := putNode mem here head (offset + 1) previous
    have hs : Spells first (here + 3) here (prior ++ [⟨head, offset + 1, false⟩]) :=
      spells_new_record hprefix (by omega)
    have hs' := hs.congr (mem' := build left first base (offset + 1) head previous)
      (fun k hk => build_frame _ _ _ _ _ _ _ (Or.inl (by dsimp [here] at hk; omega)))
    have hs'' := hs'.congr (mem' := build right
      (build left first base (offset + 1) head previous) base
      (offset + 1 + left.numNodes) (offset + 1 + left.numNodes) here)
      (fun k hk => build_frame _ _ _ _ _ _ _ (Or.inl (by dsimp [here] at hk; omega)))
    exact hs''.mono (by simp only [BinaryTree.numNodes]; dsimp [here]; omega)
  | @left a left right steps labels route ih =>
    let here := base + 3 * offset
    let first := putNode mem here head (offset + 1) previous
    have hp : Spells first (base + 3 * (offset + 1)) previous prior := by
      have hh := hprefix.append_record (low := head) (high := offset + 1) (previous := previous)
      convert hh using 1 <;> dsimp [first, here] <;> omega
    have hs := ih first (offset + 1) head previous hp
    have hs' := hs.congr (mem' := build right
      (build left first base (offset + 1) head previous) base
      (offset + 1 + left.numNodes) (offset + 1 + left.numNodes) here)
      (fun k hk => build_frame _ _ _ _ _ _ _ (Or.inl hk))
    exact hs'.mono (by simp only [BinaryTree.numNodes]; omega)
  | @right a left right steps labels route ih =>
    let here := base + 3 * offset
    let first := putNode mem here head (offset + 1) previous
    have hs : Spells first (here + 3) here (prior ++ [⟨head, offset + 1, false⟩]) :=
      spells_new_record hprefix (by omega)
    have hs' := hs.congr (mem' := build left first base (offset + 1) head previous)
      (fun k hk => build_frame _ _ _ _ _ _ _ (Or.inl (by dsimp [here] at hk; omega)))
    have hp := hs'.mono (show here + 3 ≤ base + 3 * (offset + 1 + left.numNodes) by
      dsimp [here]; omega)
    have hout := ih (build left first base (offset + 1) head previous)
      (offset + 1 + left.numNodes) (offset + 1 + left.numNodes) here hp
    convert hout using 1 <;> simp only [build, position, routeDescriptors, BinaryTree.numNodes]
    all_goals try dsimp [here, first]
    all_goals first | rfl | omega

/-- The logarithmic query list is derived from the actual heavy tree and record writes. -/
theorem build_root_spells {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) (heavy : Heavy tree)
    (mem : Nat → Nat) (base : Nat) (hbase : 0 < base) :
    Spells (build tree mem base 0 0 0) (base + 3 * tree.numNodes)
      (base + 3 * position tree steps 0) (descriptors tree steps) ∧
      (descriptors tree steps).length ≤ Nat.log 2 tree.numNodes + 1 := by
  refine ⟨?_, descriptors_count_log route heavy⟩
  have hs := build_spells route mem base 0 0 0 hbase Spells.nil
  simpa only [Nat.zero_add, routeDescriptors_root route] using hs

end BuyAtBulkTight.Execution.HeavyTree.Chain
