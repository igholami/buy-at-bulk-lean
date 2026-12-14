import BuyAtBulkTight.Execution.CompactLastOccurrenceMachine

/-!
# Executed random access to a compact interval sequence

The procedure scans descriptor lengths and then loads the appropriate forward or reverse
base-array position. Its linear bound depends on the descriptor count, including empty
intervals, and not on the length of the expanded walk.
-/

namespace BuyAtBulkTight.Execution.CompactIntervals

open WordRAM WordRAM.Sep

wram_def compactRead (a, n, ls, hs, dirs, count, target) {
  remaining := target
  for i in 0 .. count {
    low := mem[ls + i]
    high := mem[hs + i]
    direction := mem[dirs + i]
    if remaining < high - low {
      if direction {
        return mem[a + (high - 1 - remaining)]
      } else {
        return mem[a + (low + remaining)]
      }
    }
    remaining := remaining - (high - low)
    low := 0
    high := 0
    direction := 0
  }
  return 0
}

def compactReadSpec (w : Nat) : Spec (List Nat × List Interval × Nat) where
  pre := fun (base, ds, target) args => ⨆ (a : Nat) (ls : Nat) (hs : Nat) (dirs : Nat),
    ⌜args = [a, base.length, ls, hs, dirs, ds.length, target] ∧
      (∀ d ∈ ds, d.Valid base) ∧ 2 < 2 ^ w⌝ * Assn.list a base *
      Assn.list ls (lows ds) * Assn.list hs (highs ds) * Assn.list dirs (directions ds)
  post := fun (base, ds, target) args value => ⨆ (a : Nat) (ls : Nat) (hs : Nat) (dirs : Nat),
    ⌜args = [a, base.length, ls, hs, dirs, ds.length, target] ∧
      value = (expand base ds).getD target 0⌝ * Assn.list a base *
      Assn.list ls (lows ds) * Assn.list hs (highs ds) * Assn.list dirs (directions ds)

theorem compactRead_meets {w : Nat} {program : Program} {proc : Nat}
    (hp : program.procs[proc]? = some compactRead) :
    Meets w program proc ((compactReadSpec w).withCost fun x _ => 80 * x.2.1.length + 20) := by
  sep_enter ⟨base, ds, target⟩
  have hls : (lows ds).length = ds.length := by simp [lows]
  have hhs : (highs ds).length = ds.length := by simp [highs]
  have hdirs : (directions ds).length = ds.length := by simp [directions]
  sep_step
  sep_for fun i => ⟨[a, base.length, ls, hs, dirs, ds.length, target,
      target - total (ds.take i), i, 0, 0, 0],
    i ≤ ds.length ∧ total (ds.take i) ≤ target,
    60 * (ds.length - i) + 2,
    [Assn.list a base, Assn.list ls (lows ds),
      Assn.list hs (highs ds), Assn.list dirs (directions ds)]⟩
  · have hd := h ds[i] (List.getElem_mem hhi)
    have hlo := hd.1
    have hhigh := hd.2
    have hstep := total_take_step hhi
    unfold Interval.length at hstep
    have hreadlow : (lows ds)[i] = ds[i].low := by simp [lows]
    have hreadhigh : (highs ds)[i] = ds[i].high := by simp [highs]
    have hreaddir : (directions ds)[i] = if ds[i].backward then 1 else 0 := by simp [directions]
    sep_step
    sep_step
    sep_step
    sep_step
    · have hlocal : target - total (ds.take i) < ds[i].length := by
        unfold Interval.length
        omega
      have hread := read_interval (base := base) hhi hinv_1 hlocal
      sep_step
      · have hdir : ds[i].backward = true := by
          cases hb : ds[i].backward
          · have hz : direction = 0 := by
              simpa only [hb, Bool.false_eq_true, ite_false] using hdirection.trans hreaddir
            omega
          · rfl
        have hpos : high - 1 - (target - total (ds.take i)) < base.length := by omega
        have hvalue : (expand base ds).getD target 0 =
            base[high - 1 - (target - total (ds.take i))] := by
          rw [hread]
          simp only [Interval.position, hdir, ite_true]
          have hh : high = ds[i].high := hhigh_1.trans hreadhigh
          rw [← hh, List.getD_eq_getElem _ _ hpos]
        sep_run
      · have hdir : ds[i].backward = false := by
          cases hb : ds[i].backward
          · rfl
          · have hz : direction = 1 := by
              simpa only [hb, ite_true] using hdirection.trans hreaddir
            omega
        have hpos : low + (target - total (ds.take i)) < base.length := by omega
        have hvalue : (expand base ds).getD target 0 =
            base[low + (target - total (ds.take i))] := by
          rw [hread]
          simp only [Interval.position, hdir, Bool.false_eq_true, ite_false]
          have hh : low = ds[i].low := hlow.trans hreadlow
          rw [← hh, List.getD_eq_getElem _ _ hpos]
        sep_run
    · sep_run
  · have hge : (expand base ds).length ≤ target := by simpa using hinv_1
    have hvalue : (expand base ds).getD target 0 = 0 := List.getD_eq_default _ _ hge
    sep_run
  · simp

end BuyAtBulkTight.Execution.CompactIntervals
