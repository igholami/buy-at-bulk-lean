import BuyAtBulkTight.External.WordRAM.Sep.Bridge

/-! A bridge for native contracts that also require word-valued memory.
The separation logic already supplies that fact for the actual machine
state.  Locality therefore needs to preserve the precondition only for
word-valued replacement memories.  All execution and frame obligations
remain the ordinary verified native contract obligations. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM _root_.WordRAM.Sep

structure WordLocalTo (w : ℕ) (contract : Contract) (domain : List ℕ → Set ℕ) : Prop where
  pre : ∀ args (first second : ℕ → ℕ),
    (∀ address ∈ domain args, second address = first address) →
    (∀ address, second address < 2 ^ w) → contract.pre args first → contract.pre args second
  cost : ∀ args (first second : ℕ → ℕ),
    (∀ address ∈ domain args, second address = first address) →
    contract.pre args first → contract.cost args second ≤ contract.cost args first
  frame : ∀ args (before : ℕ → ℕ) value (after : ℕ → ℕ),
    contract.pre args before → contract.post args before value after →
    ∀ address ∉ domain args, after address = before address

theorem native_wordLocal_meets {w : ℕ} {program : Program} {entry : ℕ}
    {contract : Contract} {domain : List ℕ → Set ℕ} {body : Stmt}
    (correct : MeetsContract w program entry contract) (locality : WordLocalTo w contract domain)
    (placed : program.procs[entry]? = some body) :
    Meets w program entry (contract.specOn domain) := by
  refine ⟨body, placed, fun initial args => ?_⟩
  intro state coins owned framed credit pre disjoint present addressWords words
  obtain ⟨registers, pre⟩ := Assn.pure_mul_apply.mp pre
  obtain ⟨contractPre, rfl, costCredit⟩ := Assn.pure_credits_apply.mp pre
  have outsideFrame := Heap.disjoint_restrict_left.mp disjoint
  have agree : ∀ address ∈ domain args, state.mem address = initial address :=
    Heap.in_restrict.mp present.of_union_left
  have actualPre := locality.pre args initial state.mem agree words.2 contractPre
  have actualCost := locality.cost args initial state.mem agree contractPre
  obtain ⟨actualBody, actualPlaced, outcome, finalState, steps, run, post, cost⟩ :=
    correct args state.mem state.pos coins (args_lt_of_argRegs (registers ▸ words.1)) actualPre
  rw [placed] at actualPlaced
  cases actualPlaced
  rw [← eq_startState_of_regs registers] at run
  refine ⟨outcome, finalState, steps, Heap.restrict (domain args) finalState.mem,
    credit - steps, run, ?_, Heap.disjoint_restrict_left.mpr outsideFrame, ?_,
    Heap.addrOk_restrict.mpr (Heap.addrOk_restrict.mp addressWords), by omega⟩
  · refine Assn.mul_gc_of_nonneg ((Assn.iSup_apply _ _ _).mpr ⟨finalState.mem, ?_⟩) (by omega)
    exact Assn.pure_mul_apply.mpr ⟨⟨state.mem, agree, actualPre, post⟩, rfl, rfl⟩
  · refine (Heap.in_union (Heap.disjoint_restrict_left.mpr outsideFrame)).mpr
      ⟨Heap.in_restrict.mpr fun _ _ => rfl, fun address value atFrame => ?_⟩
    have outside : address ∉ domain args := fun member => by
      rw [outsideFrame address member] at atFrame
      cases atFrame
    rw [locality.frame args state.mem outcome.value finalState.mem actualPre post address outside]
    exact ((Heap.in_union disjoint).mp present).2 address value atFrame

#print axioms native_wordLocal_meets

end BuyAtBulkTight.WordRam
