import BuyAtBulkTight.Execution.CompactPathReporter

/-!
# Closed compact reporter and its genuine graph-path output

All nine procedures are linked to their verified bodies. The bound explicitly retains
both the descriptor count `m` and the number `Q` of reported labels. A separate forest
construction must establish the paper's bound on `m`; none is assumed here.
-/

namespace BuyAtBulkTight.Execution.CompactIntervals

open WordRAM WordRAM.Sep
open BuyAtBulkTight.Execution.OccurrenceKeys
open BuyAtBulkTight.Execution.LastOccurrence
open BuyAtBulkTight.Execution.IntervalOccurrence

def compactProgram : Program :=
  ⟨[compactReport 1 2, compactRead, compactLast 3, localLast 4 5,
    queryInterval 6, queryInterval 7, lastInInterval 8, firstInInterval 8, WordRAM.Std.lowerBound]⟩

theorem compactProgram_correct (w : Nat) :
    Meets w compactProgram 0 ((compactReportSpec w).withCost
      fun x _ => (indexedErase (expand x.1 x.2.1)).length * reportStepCost x.1 x.2.1 + 30) := by
  apply compactReport_meets (reader := 1) (finder := 2)
    (by simp [compactProgram]) (by simp [compactProgram])
  apply compactLast_meets (query := 3) (by simp [compactProgram])
  exact localLast_meets (lastProc := 4) (firstProc := 5) (by simp [compactProgram])
    (lastQuery_meets (intervalProc := 6) (search := 8)
      (by simp [compactProgram]) (by simp [compactProgram]) (by simp [compactProgram]))
    (firstQuery_meets (intervalProc := 7) (search := 8)
      (by simp [compactProgram]) (by simp [compactProgram]) (by simp [compactProgram]))

theorem compactProgram_deterministic : compactProgram.IsDeterministic := by
  simp [compactProgram, Program.IsDeterministic, compactReport, compactRead, compactLast,
    localLast, queryInterval, lastInInterval, firstInInterval, WordRAM.Std.lowerBound,
    forRange, forUp, Stmt.NoRand]

theorem reportStepCost_le (base : List Nat) (ds : List Interval) :
    reportStepCost base ds ≤ 404 * (ds.length * (Nat.log 2 base.length + 1) + 1) := by
  have hh := WordRAM.Std.clog_succ_le_log_add_one base.length
  have hm := Nat.mul_le_mul_left (24 * ds.length) hh
  unfold reportStepCost
  nlinarith

theorem compactProgram_meetsO (w : Nat) :
    MeetsO w compactProgram 0 (compactReportSpec w)
      (fun x _ => (indexedErase (expand x.1 x.2.1)).length *
        (x.2.1.length * (Nat.log 2 x.1.length + 1) + 1) + 1) := by
  refine MeetsO.of_meets (compactProgram_correct w) ⟨404, fun xa => ?_⟩
  have hh := Nat.mul_le_mul_left (indexedErase (expand xa.1.1 xa.1.2.1)).length
    (reportStepCost_le xa.1.1 xa.1.2.1)
  dsimp only
  nlinarith

/-- This path has the original represented walk's endpoints in its type. Equal-label
attachment edges are removed by the same literal last-occurrence rule that executes. -/
def compactPath {G : SimpleGraph Nat} (base : List Nat) (ds : List Interval)
    (hne : expand base ds ≠ [])
    (hwalk : (expand base ds).IsChain (fun u v => u = v ∨ G.Adj u v)) :
    G.Walk ((expand base ds).head hne) ((expand base ds).getLast hne) :=
  reportedExpandedPath hne hwalk

@[simp] theorem compactPath_support {G : SimpleGraph Nat} (base : List Nat) (ds : List Interval)
    (hne : expand base ds ≠ [])
    (hwalk : (expand base ds).IsChain (fun u v => u = v ∨ G.Adj u v)) :
    (compactPath base ds hne hwalk).support = indexedErase (expand base ds) :=
  reportedExpandedPath_support hne hwalk

theorem compactPath_isPath {G : SimpleGraph Nat} (base : List Nat) (ds : List Interval)
    (hne : expand base ds ≠ [])
    (hwalk : (expand base ds).IsChain (fun u v => u = v ∨ G.Adj u v)) :
    (compactPath base ds hne hwalk).IsPath := reportedExpandedPath_isPath hne hwalk

theorem compactPath_support_sublist {G : SimpleGraph Nat} (base : List Nat) (ds : List Interval)
    (hne : expand base ds ≠ [])
    (hwalk : (expand base ds).IsChain (fun u v => u = v ∨ G.Adj u v)) :
    List.Sublist (compactPath base ds hne hwalk).support (expand base ds) := by
  rw [compactPath_support]
  exact (indexedErase_correct (expand base ds)).2.1

/-- A fixed graph-input specification whose post owns the actual simple path's support. -/
def graphReportSpec (w : Nat) {G : SimpleGraph Nat} (base : List Nat) (ds : List Interval)
    (old : List Nat) (maximum : Nat) (hne : expand base ds ≠ [])
    (hwalk : (expand base ds).IsChain (fun u v => u = v ∨ G.Adj u v)) : Spec Unit where
  pre := fun _ args => (compactReportSpec w).pre (base, ds, old, maximum) args
  post := fun _ args value =>
    ⨆ (a : Nat) (ls : Nat) (hs : Nat) (dirs : Nat) (index : Nat) (out : Nat),
    ⌜args = [a, base.length, ls, hs, dirs, ds.length, total ds, index, out] ∧
      value = (compactPath base ds hne hwalk).support.length⌝ *
      Assn.list a base * Assn.list ls (lows ds) * Assn.list hs (highs ds) *
      Assn.list dirs (directions ds) * Assn.list index (sorted base) *
      Assn.list out (compactPath base ds hne hwalk).support

/-- The real closed program writes a genuine path, with the same endpoints, using only
original represented edges and with cost charged to the number of labels actually written. -/
theorem compactProgram_meets_path (w : Nat) {G : SimpleGraph Nat}
    (base : List Nat) (ds : List Interval) (old : List Nat) (maximum : Nat)
    (hne : expand base ds ≠ [])
    (hwalk : (expand base ds).IsChain (fun u v => u = v ∨ G.Adj u v)) :
    Meets w compactProgram 0 ((graphReportSpec w base ds old maximum hne hwalk).withCost
      fun _ _ => (compactPath base ds hne hwalk).support.length * reportStepCost base ds + 30) := by
  obtain ⟨body, hbody, hcorrect⟩ := compactProgram_correct w
  refine ⟨body, hbody, fun _ args => ?_⟩
  simpa only [graphReportSpec, Spec.withCost, compactReportSpec, compactPath_support] using
    hcorrect (base, ds, old, maximum) args

end BuyAtBulkTight.Execution.CompactIntervals
