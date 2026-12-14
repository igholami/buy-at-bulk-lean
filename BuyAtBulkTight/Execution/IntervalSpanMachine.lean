import BuyAtBulkTight.Execution.MiddleCopyMachine

/-!
# Executed span calculation for compact path descriptors

The procedure reads every low and high endpoint and adds the interval lengths.
The returned copy count is obtained from the descriptor array itself, so the
middle-forest caller does not need a separately supplied or stipulated length.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open BuyAtBulkTight.Execution.CompactIntervals
open WordRAM WordRAM.Sep

wram_def intervalSpan (self : Nat) (lows, highs, slots) {
  if slots == 0 { return 0 }
  low := mem[lows]
  high := mem[highs]
  rest := self(lows + 1, highs + 1, slots - 1)
  return high - low + rest
}

def intervalSpanSpec (w : Nat) : Spec (List Interval) where
  pre := fun ds args => ⨆ (lo : Nat) (hi : Nat),
    ⌜args = [lo, hi, ds.length] ∧
      (∀ d ∈ ds, d.low ≤ d.high) ∧ total ds < 2 ^ w ∧
      lo + ds.length < 2 ^ w ∧ hi + ds.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list lo (lows ds) * Assn.list hi (highs ds)
  post := fun ds args value => ⨆ (lo : Nat) (hi : Nat),
    ⌜args = [lo, hi, ds.length] ∧ value = total ds⌝ *
      Assn.list lo (lows ds) * Assn.list hi (highs ds)

theorem intervalSpan_meets {w : Nat} {program : Program} {self : Nat}
    (hp : program.procs[self]? = some (intervalSpan self)) :
    Meets w program self ((intervalSpanSpec w).withCost fun ds _ => 50 * ds.length + 10) := by
  refine meets_of_below (fun ds _ => ds.length) hp fun N hN => ?_
  sep_enter ds with hsmall hvalid htotal hlo hhi hcap
  cases ds with
  | nil =>
    simp only [intervalSpanSpec, Spec.withCost, Spec.below, total_nil, lows, highs,
      List.map_nil, List.length_nil, Assn.list_nil]
    sep_run
  | cons d ds =>
    have hordered : d.low ≤ d.high := hvalid d (by simp)
    have htail : ∀ e ∈ ds, e.low ≤ e.high := fun e he => hvalid e (by simp [he])
    have hlength : d.length = d.high - d.low := rfl
    have hspan : total (d :: ds) = d.high - d.low + total ds := rfl
    simp only [intervalSpanSpec, Spec.withCost, Spec.below, lows, highs, List.map_cons,
      List.length_cons, Assn.list_cons]
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step from ds
    sep_run
    all_goals omega

def intervalSpanProgram : Program := ⟨[intervalSpan 0]⟩

theorem intervalSpanProgram_correct (w : Nat) :
    Meets w intervalSpanProgram 0 ((intervalSpanSpec w).withCost fun ds _ => 50 * ds.length + 10) :=
  intervalSpan_meets (by simp [intervalSpanProgram])

theorem intervalSpanProgram_deterministic : intervalSpanProgram.IsDeterministic := by
  simp [intervalSpanProgram, Program.IsDeterministic, intervalSpan, Stmt.NoRand]

end BuyAtBulkTight.Execution.PhysicalForest
