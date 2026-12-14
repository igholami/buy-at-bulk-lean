import BuyAtBulkTight.WordRam.UnitThresholdProgram

/-! Relocatable fixed procedures of the concrete threshold test.  Placement
is a literal finite procedure-list lookup; every callee is supplied by this
same block. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM MinCostFlow.LowStretch

def unitThresholdBlock (base : ℕ) : List Stmt :=
  [unitThresholdTest (base + 1) (base + 3) (base + 4) (base + 10),
    initializeUnitWorkspace (base + 2), readUnitInitialWord, pqClear,
    dijRun (base + 5) (base + 6), pqPush (base + 9), dijStep (base + 7) (base + 8),
    pqPop (base + 9), relaxAll (base + 5), ttUpdate, readUnitFinite]

private theorem block_singleton {program : Program} {entry : ℕ} {body : Stmt}
    (placed : program.procs[entry]? = some body) : program.HasAt entry [body] := by
  intro i bound
  have zero : i = 0 := by simpa only [List.length_singleton, Nat.lt_one_iff] using bound
  subst i
  simpa only [Nat.add_zero, List.getElem_cons_zero] using placed

theorem unitThresholdBlock_meets {w : ℕ} {program : Program} {base : ℕ}
    (placed : program.HasAt base (unitThresholdBlock base)) (input : UnitThresholdInput) (threshold : ℕ) :
    MeetsContract w program base (unitThresholdC w input threshold) := by
  have tree : MeetsContract w program (base + 9) (ttUpdateC w) :=
    ttUpdate_spec (block_singleton (by simpa [unitThresholdBlock] using placed 9 (by simp [unitThresholdBlock])))
  have push : MeetsContract w program (base + 5) (pqPushC w) :=
    pqPush_spec (block_singleton (by simpa [unitThresholdBlock] using placed 5 (by simp [unitThresholdBlock]))) tree
  have pop : MeetsContract w program (base + 7) (pqPopC w) :=
    pqPop_spec (block_singleton (by simpa [unitThresholdBlock] using placed 7 (by simp [unitThresholdBlock]))) tree
  have relax : MeetsContract w program (base + 8) (relaxAllC w) :=
    relaxAll_spec (block_singleton (by simpa [unitThresholdBlock] using placed 8 (by simp [unitThresholdBlock]))) push
  have step : MeetsContract w program (base + 6) (dijStepC w) :=
    dijStep_spec (block_singleton (by simpa [unitThresholdBlock] using placed 6 (by simp [unitThresholdBlock]))) pop relax
  have runner : MeetsContract w program (base + 4) (dijRunC w) :=
    dijRun_spec (block_singleton (by simpa [unitThresholdBlock] using placed 4 (by simp [unitThresholdBlock]))) push step
  have clear : MeetsContract w program (base + 3) (pqClearC w) :=
    pqClear_spec (block_singleton (by simpa [unitThresholdBlock] using placed 3 (by simp [unitThresholdBlock])))
  exact unitThresholdTest_meets
    (by simpa [unitThresholdBlock] using placed 0 (by simp [unitThresholdBlock]))
    (by simpa [unitThresholdBlock] using placed 1 (by simp [unitThresholdBlock]))
    (by simpa [unitThresholdBlock] using placed 2 (by simp [unitThresholdBlock])) clear runner
    (by simpa [unitThresholdBlock] using placed 10 (by simp [unitThresholdBlock])) input threshold

theorem unitThresholdBlock_noRand (base : ℕ) : ∀ body ∈ unitThresholdBlock base, body.NoRand := by
  simp [unitThresholdBlock, unitThresholdTest, initializeUnitWorkspace, readUnitInitialWord, readUnitFinite,
    forRange, forUp, Stmt.NoRand, dijRun_noRand, pqPush_noRand, dijStep_noRand, pqPop_noRand,
    relaxAll_noRand, ttUpdate_noRand, pqClear_noRand]

#print axioms unitThresholdBlock_meets

end BuyAtBulkTight.WordRam
