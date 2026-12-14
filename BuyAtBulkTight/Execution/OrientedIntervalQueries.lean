import BuyAtBulkTight.Execution.CompactIntervals
import BuyAtBulkTight.Execution.SparseIntervalQueries

/-!
# Executed last-occurrence query for either interval orientation

The returned position is local to the oriented interval, with zero for absence.
The program reads only the shared sparse index and uses the actual linked binary search.
-/

namespace BuyAtBulkTight.Execution.CompactIntervals

open WordRAM WordRAM.Sep
open BuyAtBulkTight.Execution.OccurrenceKeys
open BuyAtBulkTight.Execution.IntervalOccurrence

wram_def localLast (lastProc firstProc : Nat) (a, n, label, low, high, backward) {
  if backward {
    answer := firstProc(a, n, label, low, high)
    if answer == 0 { return 0 }
    return high - answer + 1
  } else {
    answer := lastProc(a, n, label, low, high)
    if answer == 0 { return 0 }
    return answer - low
  }
}

def localSpec (w : Nat) : Spec (List Nat × Interval × Nat) where
  pre := fun (base, d, label) args => ⨆ a : Nat,
    ⌜args = [a, base.length, label, d.low, d.high, if d.backward then 1 else 0] ∧
      d.Valid base ∧ (label + 1) * (base.length + 1) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list a (sorted base)
  post := fun (base, d, label) args value => ⨆ a : Nat,
    ⌜args = [a, base.length, label, d.low, d.high, if d.backward then 1 else 0] ∧
      LastLabel (view base d) label value⌝ * Assn.list a (sorted base)

theorem localLast_meets {w : Nat} {program : Program} {proc lastProc firstProc : Nat}
    (hp : program.procs[proc]? = some (localLast lastProc firstProc))
    (hlast : Meets w program lastProc ((positionSpec w LastPosition).withCost
      fun x _ => 24 * Nat.clog 2 (x.1.length + 1) + 130))
    (hfirst : Meets w program firstProc ((positionSpec w FirstPosition).withCost
      fun x _ => 24 * Nat.clog 2 (x.1.length + 1) + 130)) :
    Meets w program proc ((localSpec w).withCost
      fun x _ => 24 * Nat.clog 2 (x.1.length + 1) + 190) := by
  sep_enter ⟨base, d, label⟩
  have hlow := h.1
  have hhigh := h.2
  cases hdir : d.backward <;> sep_run
  all_goals first
    | solve | simp at hcond
    | simpa only [hcond_1, ite_true, ite_false] using last_forward h hdir h_3
    | simpa only [hcond_1, ite_true, ite_false] using last_backward h hdir h_3

/-- Both orientations, their key decoder, and binary search have fixed actual placements. -/
def orientedProgram : Program :=
  ⟨[localLast 1 2, queryInterval 3, queryInterval 4,
    lastInInterval 5, firstInInterval 5, WordRAM.Std.lowerBound]⟩

theorem orientedProgram_correct (w : Nat) :
    Meets w orientedProgram 0 ((localSpec w).withCost
      fun x _ => 24 * Nat.clog 2 (x.1.length + 1) + 190) := by
  exact localLast_meets (lastProc := 1) (firstProc := 2) (by simp [orientedProgram])
    (lastQuery_meets (intervalProc := 3) (search := 5)
      (by simp [orientedProgram]) (by simp [orientedProgram]) (by simp [orientedProgram]))
    (firstQuery_meets (intervalProc := 4) (search := 5)
      (by simp [orientedProgram]) (by simp [orientedProgram]) (by simp [orientedProgram]))

theorem orientedProgram_deterministic : orientedProgram.IsDeterministic := by
  simp [orientedProgram, Program.IsDeterministic, localLast, queryInterval,
    lastInInterval, firstInInterval, WordRAM.Std.lowerBound, Stmt.NoRand]

theorem orientedProgram_meetsO (w : Nat) :
    MeetsO w orientedProgram 0 (localSpec w) (fun x _ => Nat.log 2 x.1.length + 1) := by
  refine MeetsO.of_meets (orientedProgram_correct w) ⟨214, fun xa => ?_⟩
  have hh := WordRAM.Std.clog_succ_le_log_add_one xa.1.1.length
  dsimp only
  omega

end BuyAtBulkTight.Execution.CompactIntervals
