import BuyAtBulkTight.Execution.PrivateBranchPositions
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The actual physical path to a saved prefix endpoint

The predicate records literal parent-array reads and is proved for the chains
written by the constructors. Its requested initial segment is a simple physical
path. In any acyclic extension, every simple path with those endpoints is exactly
that segment. Consequently unused complete-path tails cannot enter such a query.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open SimpleGraph BuyAtBulkTight.Execution.CompactIntervals

structure ChainAt (parents : List Nat) (root first count : Nat) : Prop where
  root_lt : root < first
  room : first + count ≤ parents.length
  value : ∀ i < count, parents.getD (first + i) 0 = if i = 0 then root else first + i - 1

theorem chainAt_appended (before : List Nat) (root count : Nat) (hr : root < before.length) :
    ChainAt (before ++ chainParents before.length root count) root before.length count := by
  refine ⟨hr, by simp, ?_⟩
  intro i hi
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simpa using hi), chainParents_getElem _ _ _ hi]

theorem ChainAt.extend {parents : List Nat} {root first count : Nat}
    (h : ChainAt parents root first count) (after : List Nat) :
    ChainAt (parents ++ after) root first count := by
  have hroom := h.room
  refine ⟨h.root_lt, by simp; omega, ?_⟩
  intro i hi
  rw [List.getD_append _ _ _ _ (by have := h.room; omega)]
  exact h.value i hi

theorem branch_chainAt (before : List Nat) (root : Nat) (hr : root < before.length)
    {ds : List Interval} {index : Nat} (hi : index < ds.length) :
    ChainAt (before ++ branchParents before.length root ds) root
      ((branchStarts before.length ds)[index]'(by simpa using hi)) ds[index].length := by
  induction ds generalizing before index with
  | nil => simp at hi
  | cons d ds ih =>
    cases index with
    | zero =>
      simpa only [branchParents, branchStarts, List.getElem_cons_zero, List.append_assoc] using
        (chainAt_appended before root d.length hr).extend
          (branchParents (before.length + d.length) root ds)
    | succ index =>
      have hr' : root < (before ++ chainParents before.length root d.length).length := by simp; omega
      have hh := ih (before ++ chainParents before.length root d.length) hr' (by simpa using hi)
      simpa only [branchParents, branchStarts, List.getElem_cons_succ, List.length_append,
        chainParents_length, List.append_assoc] using hh

theorem ChainAt.adj {parents : List Nat} {root first count : Nat}
    (h : ChainAt parents root first count) {i : Nat} (hi : i < count) :
    (parentGraph parents).Adj (if i = 0 then root else first + i - 1) (first + i) := by
  have hr := h.root_lt
  have hroom := h.room
  refine ⟨?_, Or.inr ⟨by omega, h.value i hi⟩⟩
  split_ifs <;> omega

theorem ChainAt.prefix_chain {parents : List Nat} {root first count : Nat}
    (h : ChainAt parents root first count) (amount : Nat) (ha : amount ≤ count) :
    (root :: List.range' first amount).IsChain (parentGraph parents).Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hi' : i < amount := by simp only [List.length_cons, List.length_range'] at hi; omega
  have hadj := h.adj (i := i) (by omega)
  cases i with
  | zero => simpa using hadj
  | succ i => simpa [Nat.add_assoc] using hadj

theorem ChainAt.prefix_nodup {parents : List Nat} {root first count : Nat}
    (h : ChainAt parents root first count) (amount : Nat) :
    (root :: List.range' first amount).Nodup := by
  rw [List.nodup_cons]
  refine ⟨?_, List.nodup_range'⟩
  intro hm
  have hh := List.mem_range'_1.mp hm
  have hr := h.root_lt
  omega

set_option backward.isDefEq.respectTransparency false in
def ChainAt.prefixPath {parents : List Nat} {root first count : Nat}
    (h : ChainAt parents root first count) (amount : Nat) (hpos : 0 < amount) (ha : amount ≤ count) :
    (parentGraph parents).Path root (first + amount - 1) := by
  let hne : root :: List.range' first amount ≠ [] := List.cons_ne_nil _ _
  let walk := Walk.ofSupport (root :: List.range' first amount) hne (h.prefix_chain amount ha)
  have hend : (root :: List.range' first amount).getLast hne = first + amount - 1 := by
    rw [List.getLast_cons (by intro he; have := congrArg List.length he; simp only [List.length_range', List.length_nil] at this; omega)]
    simp
  let result : (parentGraph parents).Walk root (first + amount - 1) := walk.copy rfl hend
  refine ⟨result, Walk.IsPath.mk' ?_⟩
  change result.support.Nodup
  dsimp only [result]
  rw [Walk.support_copy]
  dsimp only [walk]
  rw [Walk.support_ofSupport]
  exact h.prefix_nodup amount

set_option backward.isDefEq.respectTransparency false in
theorem ChainAt.prefixPath_support {parents : List Nat} {root first count : Nat}
    (h : ChainAt parents root first count) (amount : Nat) (hpos : 0 < amount) (ha : amount ≤ count) :
    (h.prefixPath amount hpos ha).val.support = root :: List.range' first amount := by
  simp [ChainAt.prefixPath]

/-- Even after other centers and selected middle attachments are present, a simple
path from this root to its saved prefix endpoint uses exactly the requested initial
chain. This excludes every unused tail occurrence from the physical route. -/
theorem ChainAt.prefixPath_unique {parents : List Nat} {root first count : Nat}
    (h : ChainAt parents root first count) (amount : Nat) (hpos : 0 < amount) (ha : amount ≤ count)
    {H : SimpleGraph Nat} (hforest : H.IsAcyclic) (hle : parentGraph parents ≤ H)
    (path : H.Path root (first + amount - 1)) :
    path.val.support = root :: List.range' first amount := by
  let saved := h.prefixPath amount hpos ha
  have he := (hforest.subsingleton_path _ _).elim path
    (⟨saved.val.mapLe hle, saved.property.mapLe hle⟩ : H.Path root (first + amount - 1))
  rw [he]
  simpa only [Walk.support_mapLe_eq_support] using h.prefixPath_support amount hpos ha

end BuyAtBulkTight.Execution.PhysicalForest
