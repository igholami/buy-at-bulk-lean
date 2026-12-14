import BuyAtBulkTight.WordRam.ThresholdSearchProgram

/-! Native contract for the closed threshold search, in the same actual
memory as the graph producer and the later flow solver.  The returned
integer is the first successful threshold, or upper+1 exactly when the
whole searched range is infeasible. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

theorem persistentWorkspace_realize {w : ℕ} {invariant : (ℕ → ℕ) → Prop} {domain : Set ℕ}
    (localInvariant : ∀ first second, (∀ address ∈ domain, second address = first address) →
      (∀ address, second address < 2 ^ w) → invariant first → invariant second)
    {heap : Heap} {credit : ℤ} {memory : ℕ → ℕ}
    (values : (persistentWorkspace invariant domain * Assn.gc) heap credit)
    (present : heap.In memory) (words : ∀ address, memory address < 2 ^ w) : invariant memory := by
  obtain ⟨owned, garbage, firstCredit, restCredit, separated, rfl, creditValue, workspace, _⟩ :=
    Assn.mul_apply.mp values
  obtain ⟨named, workspace⟩ := (Assn.iSup_apply _ _ _).mp workspace
  obtain ⟨namedInvariant, rfl, _⟩ := Assn.pure_mul_apply.mp workspace
  exact localInvariant named memory (Heap.in_restrict.mp present.of_union_left) words namedInvariant

def nativeThresholdSearchC (w : ℕ) (context : ThresholdContext) (upper : ℕ) : Contract where
  pre args memory := args = [context.address, upper] ∧ context.Foundation w memory ∧ upper + 1 < 2 ^ w
  post _ before value after := value ≤ upper + 1 ∧
    (value ≤ upper → context.input.predicate value ∧ ∀ smaller < value, ¬ context.input.predicate smaller) ∧
    (value = upper + 1 → ∀ threshold ≤ upper, ¬ context.input.predicate threshold) ∧
    context.Foundation w after ∧ ∀ address ∉ context.domain, after address = before address
  cost _ _ := thresholdSearchCost context upper

theorem thresholdSearchProgram_native_meets (w : ℕ) (context : ThresholdContext) (upper : ℕ) :
    MeetsContract w thresholdSearchProgram 0 (nativeThresholdSearchC w context upper) := by
  have correct := thresholdSearchProgram_meets w context upper
  have debt : ∀ named args value, Assn.NoDebt
      (((findThresholdSpec w context.address upper context.input.predicate
        (persistentWorkspace (context.Foundation w) context.domain)).withCost
          fun _ _ => thresholdSearchCost context upper).post named args value) := by
    intro named args value
    exact (Assn.noDebt_pure _).mul (Assn.noDebt_iSup fun memory =>
      (Assn.noDebt_pure _).mul (Assn.noDebt_cells context.domain memory))
  intro args memory position coins argumentWords pre
  obtain ⟨rfl, initial, upperWord⟩ := pre
  let owned := Heap.restrict context.domain memory
  let budget := thresholdSearchCost context upper
  have assertion :
      ((findThresholdSpec w context.address upper context.input.predicate
        (persistentWorkspace (context.Foundation w) context.domain)).withCost
          fun _ _ => thresholdSearchCost context upper).pre () [context.address, upper] owned (budget : ℤ) := by
    change ((⌜[context.address, upper] = [context.address, upper] ∧ upper + 1 < 2 ^ w⌝ *
      persistentWorkspace (context.Foundation w) context.domain) * $ (budget : ℤ)) owned (budget : ℤ)
    rw [Assn.mul_credits_apply, sub_self]
    apply Assn.pure_mul_apply.mpr
    refine ⟨⟨rfl, upperWord⟩, ?_⟩
    apply (Assn.iSup_apply _ _ _).mpr
    exact ⟨memory, Assn.pure_mul_apply.mpr ⟨initial, rfl, rfl⟩⟩
  have ownedAddresses : owned.AddrOk w := by
    apply Heap.addrOk_restrict.mpr
    intro address member
    exact member.2.trans initial.1.1.scratchSpace
  have memoryWords := initial.1.2.2.2
  obtain ⟨body, placed, outcome, state, steps, run, post, cost⟩ :=
    (correct.meetsContract debt () owned (budget : ℤ)) [context.address, upper] memory position coins
      argumentWords ⟨assertion, Heap.in_restrict.mpr (fun _ _ => rfl), ownedAddresses, memoryWords⟩
  have finalWords := (run.wordsOk (wordsOk_startState argumentWords memoryWords)).1.2
  obtain ⟨⟨resultHeap, resultCredit, values, present⟩, frame⟩ := post
  change ((⌜[context.address, upper] = [context.address, upper] ∧ outcome.value ≤ upper + 1 ∧
    (outcome.value ≤ upper → context.input.predicate outcome.value ∧
      ∀ smaller < outcome.value, ¬ context.input.predicate smaller) ∧
    (outcome.value = upper + 1 → ∀ threshold ≤ upper, ¬ context.input.predicate threshold)⌝ *
      persistentWorkspace (context.Foundation w) context.domain) * Assn.gc) resultHeap resultCredit at values
  rw [mul_assoc, Assn.pure_mul_apply] at values
  obtain ⟨⟨_, range, found, absent⟩, workspace⟩ := values
  have final := persistentWorkspace_realize ThresholdContext.Foundation.wordLocal workspace present finalWords
  refine ⟨body, placed, outcome, state, steps, run, ⟨range, found, absent, final, ?_⟩, ?_⟩
  · intro address outside
    exact frame address (Heap.restrict_apply_of_not_mem outside)
  · simpa only [Spec.contract, Int.toNat_natCast, nativeThresholdSearchC, budget] using cost

#print axioms thresholdSearchProgram_native_meets

end BuyAtBulkTight.WordRam
