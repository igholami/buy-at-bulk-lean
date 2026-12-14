import BuyAtBulkTight.WordRam.WordLocalBridge
import BuyAtBulkTight.WordRam.ThresholdBisectionProgram

/-! Turn an actual native decision routine with a persistent memory
invariant into the specification used by the verified threshold bisection.
The bridge retains the same machine body and the same fixed cost. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

def persistentWorkspace (invariant : (ℕ → ℕ) → Prop) (domain : Set ℕ) : Assn :=
  ⨆ memory : ℕ → ℕ, ⌜invariant memory⌝ * Assn.cells domain memory

def persistentDecisionC (context threshold cost : ℕ) (predicate : ℕ → Prop)
    (invariant : (ℕ → ℕ) → Prop) (domain : Set ℕ) : Contract where
  pre args memory := args = [context, threshold] ∧ invariant memory
  post _ before value after := (value = 0 ∨ value = 1) ∧ (value = 1 ↔ predicate threshold) ∧
    invariant after ∧ ∀ address ∉ domain, after address = before address
  cost _ _ := cost

theorem persistentDecision_wordLocal {w context threshold cost : ℕ} {predicate : ℕ → Prop}
    {invariant : (ℕ → ℕ) → Prop} {domain : Set ℕ}
    (localInvariant : ∀ first second, (∀ address ∈ domain, second address = first address) →
      (∀ address, second address < 2 ^ w) → invariant first → invariant second) :
    WordLocalTo w (persistentDecisionC context threshold cost predicate invariant domain) (fun _ => domain) := by
  refine ⟨?_, ?_, ?_⟩
  · intro args first second agree words pre
    exact ⟨pre.1, localInvariant first second agree words pre.2⟩
  · intro args first second agree pre
    exact le_refl _
  · intro args before value after pre post address outside
    exact post.2.2.2 address outside

theorem persistentDecision_meets {w : ℕ} {program : Program} {entry : ℕ} {body : Stmt}
    (placed : program.procs[entry]? = some body) (context upper cost : ℕ)
    (predicate : ℕ → Prop) (invariant : (ℕ → ℕ) → Prop) (domain : Set ℕ)
    (localInvariant : ∀ first second, (∀ address ∈ domain, second address = first address) →
      (∀ address, second address < 2 ^ w) → invariant first → invariant second)
    (correct : ∀ threshold ≤ upper, MeetsContract w program entry
      (persistentDecisionC context threshold cost predicate invariant domain)) :
    Meets w program entry
      ((thresholdDecisionSpec context upper predicate (persistentWorkspace invariant domain)).withCost fun _ _ => cost) := by
  refine ⟨body, placed, fun threshold args => ?_⟩
  intro state coins owned framed credit pre disjoint present addressWords words
  obtain ⟨registers, pre⟩ := Assn.pure_mul_apply.mp pre
  change ((⌜args = [context, threshold] ∧ threshold ≤ upper⌝ * persistentWorkspace invariant domain) *
    $ (cost : ℤ)) owned credit at pre
  rw [Assn.mul_credits_apply] at pre
  obtain ⟨⟨argumentValues, bound⟩, workspace⟩ := Assn.pure_mul_apply.mp pre
  obtain ⟨initial, workspace⟩ := (Assn.iSup_apply _ _ _).mp workspace
  obtain ⟨initialInvariant, cells⟩ := Assn.pure_mul_apply.mp workspace
  have separated := native_wordLocal_meets (correct threshold bound)
    (persistentDecision_wordLocal localInvariant) placed
  have nativePre :
      (⌜state.regs = argRegs args⌝ *
        ((persistentDecisionC context threshold cost predicate invariant domain).specOn (fun _ => domain)).pre
          initial args) owned credit := by
    apply Assn.pure_mul_apply.mpr
    refine ⟨registers, ?_⟩
    apply Assn.pure_credits_apply.mpr
    exact ⟨⟨argumentValues, initialInvariant⟩, cells⟩
  obtain ⟨outcome, finalState, steps, finalHeap, finalCredit, run, post, rest⟩ :=
    separated.tri placed initial args state coins owned framed credit nativePre disjoint present addressWords words
  have postEntail :
      ((persistentDecisionC context threshold cost predicate invariant domain).specOn (fun _ => domain)).post
        initial args outcome.value ≤
      (thresholdDecisionSpec context upper predicate (persistentWorkspace invariant domain)).post
        threshold args outcome.value := by
    intro heap remaining values
    obtain ⟨after, values⟩ := (Assn.iSup_apply _ _ _).mp values
    obtain ⟨⟨before, agree, actualPre, actualPost⟩, afterCells⟩ := Assn.pure_mul_apply.mp values
    apply Assn.pure_mul_apply.mpr
    refine ⟨⟨argumentValues, actualPost.1, actualPost.2.1⟩, ?_⟩
    apply (Assn.iSup_apply _ _ _).mpr
    exact ⟨after, Assn.pure_mul_apply.mpr ⟨actualPost.2.2.1, afterCells⟩⟩
  exact ⟨outcome, finalState, steps, finalHeap, finalCredit, run,
    Assn.mul_le_mul_of_le postEntail le_rfl _ _ post, rest⟩

#print axioms persistentDecision_meets

end BuyAtBulkTight.WordRam
