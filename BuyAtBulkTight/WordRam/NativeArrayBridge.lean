import BuyAtBulkTight.External.WordRAM.Sep.Layouts
import BuyAtBulkTight.External.WordRAM.Sep.Adequacy

/-! A small bridge for composing native `ListAt` contracts with verified
separation-logic array procedures.  The ghost heap owns exactly two bounded
disjoint intervals.  No memory allocation or input conversion is hidden in
the bridge: both arrays are the cells already present in the same memory. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam.NativeArrays
open _root_.WordRAM _root_.WordRAM.Sep

def domain (base length : ℕ) : Set ℕ := Set.Ico base (base + length)

noncomputable def heap (memory : ℕ → ℕ) (first firstLength second secondLength : ℕ) : Heap :=
  Heap.restrict (domain first firstLength ∪ domain second secondLength) memory

theorem intervals_disjoint (first firstLength second secondLength : ℕ)
    (separated : first + firstLength ≤ second ∨ second + secondLength ≤ first) :
    Disjoint (domain first firstLength) (domain second secondLength) := by
  apply Set.disjoint_left.mpr
  intro address left right
  simp only [domain, Set.mem_Ico] at left right
  omega

theorem contents {memory : ℕ → ℕ} {first second : ℕ} {xs ys : List ℕ}
    (left : ListAt memory first xs) (right : ListAt memory second ys)
    (separated : Disjoint (domain first xs.length) (domain second ys.length)) :
    (Assn.list first xs * Assn.list second ys)
      (heap memory first xs.length second ys.length) 0 := by
  rw [← Assn.cells_Ico_eq_list_of_listAt left, ← Assn.cells_Ico_eq_list_of_listAt right]
  change (Assn.cells (domain first xs.length) memory * Assn.cells (domain second ys.length) memory) _ _
  rw [← Assn.cells_union separated]
  exact ⟨rfl, rfl⟩

theorem in_memory (memory : ℕ → ℕ) (first firstLength second secondLength : ℕ) :
    (heap memory first firstLength second secondLength).In memory :=
  Heap.in_restrict.mpr (fun _ _ => rfl)

theorem address_words {memory : ℕ → ℕ} {w first firstLength second secondLength : ℕ}
    (left : first + firstLength ≤ 2 ^ w) (right : second + secondLength ≤ 2 ^ w) :
    (heap memory first firstLength second secondLength).AddrOk w := by
  apply Heap.addrOk_restrict.mpr
  intro address member
  simp only [domain, Set.mem_union, Set.mem_Ico] at member
  omega

theorem outside {memory : ℕ → ℕ} {first firstLength second secondLength address : ℕ}
    (left : address ∉ domain first firstLength) (right : address ∉ domain second secondLength) :
    heap memory first firstLength second secondLength address = none :=
  Heap.restrict_apply_of_not_mem (by simp only [Set.mem_union, not_or]; exact ⟨left, right⟩)

theorem listAt_of_assn_list {memory : ℕ → ℕ} {base : ℕ} {xs : List ℕ} {h : Heap} {credit : ℤ}
    (values : Assn.list base xs h credit) (present : h.In memory) : ListAt memory base xs := by
  rw [Assn.list_eq_cells] at values
  obtain ⟨rfl, _⟩ := values
  intro i bound
  have cell := Heap.in_restrict.mp present (base + i) (by simp only [Set.mem_Ico]; omega)
  rw [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ bound] at cell
  exact cell

theorem lists_of_product {memory : ℕ → ℕ} {first second : ℕ} {xs ys : List ℕ}
    {h : Heap} {credit : ℤ}
    (values : (Assn.list first xs * Assn.list second ys) h credit) (present : h.In memory) :
    ListAt memory first xs ∧ ListAt memory second ys := by
  obtain ⟨left, right, cl, cr, disjoint, rfl, _, firstValues, secondValues⟩ := Assn.mul_apply.mp values
  exact ⟨listAt_of_assn_list firstValues present.of_union_left,
    listAt_of_assn_list secondValues ((Heap.in_union disjoint).mp present).2⟩

theorem pure_lists_of_post {memory : ℕ → ℕ} {first second : ℕ} {xs ys : List ℕ} {fact : Prop}
    {h : Heap} {credit : ℤ}
    (values : ((⌜fact⌝ * Assn.list first xs * Assn.list second ys) * Assn.gc) h credit)
    (present : h.In memory) : fact ∧ ListAt memory first xs ∧ ListAt memory second ys := by
  have rearranged : (⌜fact⌝ * ((Assn.list first xs * Assn.list second ys) * Assn.gc)) h credit := by
    simpa only [mul_assoc] using values
  obtain ⟨fact, arrays⟩ := Assn.pure_mul_apply.mp rearranged
  obtain ⟨part, garbage, cp, cg, _, rfl, _, values, _⟩ := Assn.mul_apply.mp arrays
  exact ⟨fact, lists_of_product values present.of_union_left⟩

/-- Expose the word preservation that follows from the actual run semantics.
This lets a native call feed a separation-logic call in the same memory. -/
def withWords (w : ℕ) (contract : Contract) : Contract where
  pre args memory := contract.pre args memory ∧ ∀ a, memory a < 2 ^ w
  post args before value after := contract.post args before value after ∧ ∀ a, after a < 2 ^ w
  cost := contract.cost

theorem meets_withWords {w : ℕ} {program : Program} {entry : ℕ} {contract : Contract}
    (correct : MeetsContract w program entry contract) :
    MeetsContract w program entry (withWords w contract) := by
  intro args memory position coins argumentWords pre
  obtain ⟨originalPre, memoryWords⟩ := pre
  obtain ⟨body, placed, outcome, state, steps, run, post, cost⟩ :=
    correct args memory position coins argumentWords originalPre
  have preserved := (run.wordsOk (wordsOk_startState argumentWords memoryWords)).1.2
  exact ⟨body, placed, outcome, state, steps, run, ⟨post, preserved⟩, cost⟩

#print axioms contents
#print axioms pure_lists_of_post

end BuyAtBulkTight.WordRam.NativeArrays
