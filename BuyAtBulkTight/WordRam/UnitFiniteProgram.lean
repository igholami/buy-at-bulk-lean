import BuyAtBulkTight.External.WordRAM.Std.Array
import BuyAtBulkTight.External.WordRAM.Tactic

/-! Read the actual stamp and tentative distance written by a unit-cost
Dijkstra run.  An untouched distance cell is ignored unless its stamp is
the fixed current stamp one. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open _root_.WordRAM

def unitTent (memory : ℕ → ℕ) (state vertices target : ℕ) : ℕ :=
  if memory (state + target) = 1 then memory (state + vertices + target) else vertices + 1

def readUnitFinite : Stmt :=
  .cond (.bin .eq (.load (.bin .add (.reg 0) (.reg 2))) (.const 1))
    (.cond (.bin .lt (.load (.bin .add (.bin .add (.reg 0) (.reg 1)) (.reg 2)))
        (.bin .add (.reg 1) (.const 1)))
      (.ret (.const 1)) (.ret (.const 0)))
    (.ret (.const 0))

def unitFiniteC (w state vertices target : ℕ) : Contract where
  pre args memory := args = [state, vertices, target] ∧ target < vertices ∧
    state + 2 * vertices + 2 < 2 ^ w ∧ ∀ a, memory a < 2 ^ w
  post _ before value after := (value = 0 ∨ value = 1) ∧
    (value = 1 ↔ unitTent before state vertices target < vertices + 1) ∧ after = before
  cost _ _ := 60

theorem readUnitFinite_meets {w : ℕ} {program : Program} {entry : ℕ}
    (placed : program.procs[entry]? = some readUnitFinite) (state vertices target : ℕ) :
    MeetsContract w program entry (unitFiniteC w state vertices target) := by
  apply meetsContract_of_runs placed
  intro args memory position coins words pre
  obtain ⟨rfl, targetBound, space, memoryWords⟩ := pre
  have stampWord := memoryWords (state + target)
  have valueWord := memoryWords (state + vertices + target)
  apply runs_start_le
  unfold readUnitFinite
  wram_run
  all_goals first
    | wram_cost
    | omega
    | (simp_all [unitFiniteC, unitTent, Outcome.value, Expr.size, startState] <;>
       (try split_ifs) <;> first | contradiction | rfl | omega)

#print axioms readUnitFinite_meets

end BuyAtBulkTight.WordRam
