import BuyAtBulkTight.Execution.PrefixSliceMachine

/-!
# Executed private trees sharing every requested input prefix

Each slot names one maximal required prefix. The constructor makes one physical
chain for that slot and joins the chains through copies of the center label. Those
equal-label edges allow a binary physical representation without changing graph
feasibility. Every shorter requested prefix uses the same chain. The input arrays
remain shared and unchanged, and construction time is linear in the actual number
of copied vertices and slots.
-/

namespace BuyAtBulkTight.Execution.PrefixBranch

open BuyAtBulkTight.Execution.HeavyTree
open WordRAM WordRAM.Sep

def fanSize (slots : List (Nat × Nat)) : Nat := 1 + slots.length + (slots.map Prod.snd).sum

@[simp] theorem fanSize_nil : fanSize [] = 1 := rfl

@[simp] theorem fanSize_cons (slot : Nat × Nat) (slots : List (Nat × Nat)) :
    fanSize (slot :: slots) = 1 + slot.2 + fanSize slots := by simp [fanSize]; omega

def fan (xs : List Nat) (label : Nat) : List (Nat × Nat) → Nat → StoredTree
  | [], base => .node base label .nil .nil
  | (start, count) :: rest, base => .node base label
      (chain (slice xs start count) (base + 4))
      (fan xs label rest (base + 4 + 4 * count))

@[simp] theorem fan_root (xs : List Nat) (label : Nat) (slots : List (Nat × Nat)) (base : Nat) :
    (fan xs label slots base).root = base := by cases slots <;> rfl

theorem fan_nodes {xs : List Nat} (label : Nat) {slots : List (Nat × Nat)}
    (hv : ∀ slot ∈ slots, slot.1 + slot.2 ≤ xs.length) (base : Nat) :
    (fan xs label slots base).nodes = fanSize slots := by
  induction slots generalizing base with
  | nil => rfl
  | cons slot slots ih =>
    have hslot := hv slot (by simp)
    have hrest := ih (fun slot hm => hv slot (by simp [hm])) (base + 4 + 4 * slot.2)
    simp only [fan, StoredTree.nodes_node, chain_nodes, slice_length hslot, hrest, fanSize_cons]
    omega

theorem fan_compatible {R : Nat → Nat → Prop} {xs : List Nat} {label : Nat}
    {slots : List (Nat × Nat)} (hrefl : R label label)
    (hv : ∀ slot ∈ slots,
      (slice xs slot.1 slot.2).IsChain R ∧
      ∀ first ∈ (slice xs slot.1 slot.2).head?, R label first) (base : Nat) :
    Compatible R (fan xs label slots base).shape := by
  induction slots generalizing base with
  | nil => exact ⟨trivial, trivial, trivial, trivial⟩
  | cons slot slots ih =>
    have hslot := hv slot (by simp)
    have htail := ih (fun slot hm => hv slot (by simp [hm])) (base + 4 + 4 * slot.2)
    refine ⟨chain_compatible hslot.1 _, htail, ?_, ?_⟩
    · cases he : slice xs slot.1 slot.2 with
      | nil => trivial
      | cons first rest => exact hslot.2 first (by simp [he])
    · cases slots <;> exact hrefl

/-- Every occurrence of a shorter prefix is a route in the one retained chain. -/
theorem chain_prefix_route {labels : List Nat} {i : Nat} (hi : i < labels.length) (base : Nat) :
    Route (chain labels base).shape (List.replicate i false) (labels.take (i + 1)) := by
  induction labels generalizing i with
  | nil => simp at hi
  | cons label rest ih =>
    cases i with
    | zero => exact .here _ _ _
    | succ i =>
      have hr := ih (show i < rest.length by simp only [List.length_cons] at hi; omega)
      simpa only [chain, StoredTree.shape, List.replicate_succ, List.take_succ_cons] using Route.left hr

private theorem split_list (a : Nat) {xs : List Nat} {n : Nat} (hn : n ≤ xs.length) :
    Assn.list a xs = Assn.list a (xs.take n) * Assn.list (a + n) (xs.drop n) := by
  conv_lhs => rw [← List.take_append_drop n xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hn]

private theorem four_cons {xs : List Nat} (hlen : 4 ≤ xs.length) :
    ∃ a b c d rest, xs = a :: b :: c :: d :: rest := by
  cases xs with
  | nil => simp at hlen
  | cons a xs =>
    cases xs with
    | nil => simp at hlen
    | cons b xs =>
      cases xs with
      | nil => simp at hlen
      | cons c xs =>
        cases xs with
        | nil => simp at hlen
        | cons d xs => exact ⟨a, b, c, d, xs, rfl⟩

wram_def buildFan (self builder : Nat) (source, label, starts, lengths, count, base) {
  if count == 0 {
    mem[base] := label
    mem[base + 1] := 0
    mem[base + 2] := 0
    mem[base + 3] := 0
    return base
  }
  start := mem[starts]
  amount := mem[lengths]
  left := builder(source, start, amount, base + 4)
  right := self(source, label, starts + 1, lengths + 1, count - 1, base + 4 + 4 * amount)
  mem[base] := label
  mem[base + 1] := left
  mem[base + 2] := right
  mem[base + 3] := 0
  return base
}

def fanSpec (w : Nat) : Spec (List Nat × List (Nat × Nat) × List Nat) where
  pre := fun (xs, slots, old) args =>
    ⨆ (source : Nat) (label : Nat) (starts : Nat) (lengths : Nat) (base : Nat),
    ⌜args = [source, label, starts, lengths, slots.length, base] ∧
      old.length = 4 * fanSize slots ∧ (∀ slot ∈ slots, slot.1 + slot.2 ≤ xs.length) ∧
      0 < base ∧ source + xs.length < 2 ^ w ∧ starts + slots.length < 2 ^ w ∧
      lengths + slots.length < 2 ^ w ∧ base + old.length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list source xs * Assn.list starts (slots.map Prod.fst) *
      Assn.list lengths (slots.map Prod.snd) * Assn.list base old
  post := fun (xs, slots, _) args value =>
    ⨆ (source : Nat) (label : Nat) (starts : Nat) (lengths : Nat) (base : Nat),
    ⌜args = [source, label, starts, lengths, slots.length, base] ∧ value = base⌝ *
      Assn.list source xs * Assn.list starts (slots.map Prod.fst) *
      Assn.list lengths (slots.map Prod.snd) * (fan xs label slots base).own w false

theorem buildFan_meets {w : Nat} {program : Program} {self builder chainBuilder : Nat}
    (hp : program.procs[self]? = some (buildFan self builder))
    (hb : program.procs[builder]? = some (buildSlice chainBuilder))
    (hc : program.procs[chainBuilder]? = some (buildChain chainBuilder)) :
    Meets w program self ((fanSpec w).withCost fun x _ => 200 * fanSize x.2.1) := by
  have hbuilder := buildSlice_meets (w := w) hb hc
  refine meets_of_below (fun x _ => x.2.1.length) hp fun N hN => ?_
  sep_enter ⟨xs, slots, old⟩ with hsmall hlen hvalid hbase hsource hstarts hlengths hroom hcap
  have hsize : 1 ≤ fanSize slots := by simp only [fanSize]; omega
  obtain ⟨v₀, v₁, v₂, v₃, rest, rfl⟩ := four_cons (show 4 ≤ old.length by omega)
  sep_apply Assn.list_cons base v₀ (v₁ :: v₂ :: v₃ :: rest)
  sep_apply Assn.list_cons (base + 1) v₁ (v₂ :: v₃ :: rest)
  sep_apply Assn.list_cons (base + 1 + 1) v₂ (v₃ :: rest)
  sep_apply Assn.list_cons (base + 1 + 1 + 1) v₃ rest
  cases slots with
  | nil =>
    have hrest : rest = [] := by simpa using hlen
    subst rest
    simp only [fanSpec, Spec.withCost, Spec.below, fan, fanSize_nil,
      StoredTree.own_node, StoredTree.own_nil, StoredTree.root, StoredTree.nodes_nil,
      Assn.list_nil, List.length_nil, List.map_nil, Bool.false_eq_true, ite_false, Nat.add_assoc]
    sep_run
  | cons slot slots =>
    have hv := hvalid slot (by simp)
    have htail : ∀ slot ∈ slots, slot.1 + slot.2 ≤ xs.length :=
      fun slot hm => hvalid slot (by simp [hm])
    have hrest : rest.length = 4 * slot.2 + 4 * fanSize slots := by
      simp only [List.length_cons, fanSize_cons] at hlen
      omega
    sep_apply split_list (base + 1 + 1 + 1 + 1) (xs := rest) (n := 4 * slot.2) (by omega)
    simp only [fanSpec, Spec.withCost, Spec.below, fan, fanSize_cons,
      StoredTree.own_node, fan_root, Assn.list_cons, List.map_cons, List.length_cons, Nat.add_assoc,
      Bool.false_eq_true, ite_false]
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step from (xs, rest.take (4 * slot.2), slot.1, slot.2)
    sep_step from (xs, slots, rest.drop (4 * slot.2))
    sep_run

def fanProgram : Program := ⟨[buildFan 0 1, buildSlice 2, buildChain 2]⟩

theorem fanProgram_correct (w : Nat) :
    Meets w fanProgram 0 ((fanSpec w).withCost fun x _ => 200 * fanSize x.2.1) :=
  buildFan_meets (builder := 1) (chainBuilder := 2)
    (by simp [fanProgram]) (by simp [fanProgram]) (by simp [fanProgram])

theorem fanProgram_deterministic : fanProgram.IsDeterministic := by
  simp [fanProgram, Program.IsDeterministic, buildFan, buildSlice, buildChain, Stmt.NoRand]

end BuyAtBulkTight.Execution.PrefixBranch
