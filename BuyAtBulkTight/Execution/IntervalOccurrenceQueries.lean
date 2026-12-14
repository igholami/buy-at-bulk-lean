import BuyAtBulkTight.External.WordRAM.Std.Search

/-!
# Indexed occurrence queries for oriented path intervals

An occurrence list contains the sorted positions of one label in one base array.
One binary search finds the last occurrence in a forward interval, or the first
occurrence in a reverse interval. The routines below are actual WordRAM procedures,
linked to the verified binary search. Their specifications distinguish an absent
label from position zero by returning position plus one.

Constructing all occurrence lists and traversing the heavy-path interval lists are
separate preprocessing and reporting components; their costs are not assumed here.
-/

namespace BuyAtBulkTight.Execution.IntervalOccurrence

open WordRAM WordRAM.Sep

def Cut (xs : List Nat) (key cut : Nat) : Prop :=
  cut ≤ xs.length ∧ (∀ j < cut, xs.getD j 0 < key) ∧
    ∀ j, cut ≤ j → j < xs.length → key ≤ xs.getD j 0

def lastValue (xs : List Nat) (low cut : Nat) : Nat :=
  if cut = 0 then 0 else if xs.getD (cut - 1) 0 < low then 0 else xs.getD (cut - 1) 0 + 1

def firstValue (xs : List Nat) (high cut : Nat) : Nat :=
  if cut = xs.length then 0 else if xs.getD cut 0 < high then xs.getD cut 0 + 1 else 0

def LastResult (xs : List Nat) (low high result : Nat) : Prop :=
  (result = 0 ∧ ∀ x ∈ xs, low ≤ x → high ≤ x) ∨
  (0 < result ∧ result - 1 ∈ xs ∧ low ≤ result - 1 ∧ result - 1 < high ∧
    ∀ x ∈ xs, x < high → x ≤ result - 1)

def FirstResult (xs : List Nat) (low high result : Nat) : Prop :=
  (result = 0 ∧ ∀ x ∈ xs, low ≤ x → high ≤ x) ∨
  (0 < result ∧ result - 1 ∈ xs ∧ low ≤ result - 1 ∧ result - 1 < high ∧
    ∀ x ∈ xs, low ≤ x → result - 1 ≤ x)

theorem lastValue_correct {xs : List Nat} {low high cut : Nat}
    (hs : xs.Pairwise (· ≤ ·)) (hc : Cut xs high cut) :
    LastResult xs low high (lastValue xs low cut) := by
  obtain ⟨hcut, hbefore, hafter⟩ := hc
  by_cases hzero : cut = 0
  · left
    refine ⟨by simp [lastValue, hzero], ?_⟩
    intro x hx _
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    simpa only [List.getD_eq_getElem _ _ hj] using hafter j (by omega) hj
  · have hlast : cut - 1 < xs.length := by omega
    have hp : xs.getD (cut - 1) 0 < high := hbefore _ (by omega)
    by_cases hlo : xs.getD (cut - 1) 0 < low
    · left
      refine ⟨by simp only [lastValue, hzero, ite_false, hlo, ite_true], ?_⟩
      intro x hx hxl
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases hje : cut ≤ j
      · simpa only [List.getD_eq_getElem _ _ hj] using hafter j hje hj
      · have hjp := WordRAM.Std.getD_le_getD_of_sorted hs (by omega : j ≤ cut - 1) hlast
        rw [List.getD_eq_getElem _ _ hj] at hjp
        omega
    · right
      have he : lastValue xs low cut = xs.getD (cut - 1) 0 + 1 := by
        simp only [lastValue, hzero, ite_false, hlo]
      rw [he]
      simp only [Nat.add_sub_cancel]
      refine ⟨by omega, ?_, by omega, hp, ?_⟩
      · rw [List.getD_eq_getElem _ _ hlast]
        exact List.getElem_mem hlast
      · intro x hx hxh
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        have hjcut : j < cut := by
          by_contra hn
          have hh := hafter j (by omega) hj
          rw [List.getD_eq_getElem _ _ hj] at hh
          omega
        simpa only [List.getD_eq_getElem _ _ hj] using
          WordRAM.Std.getD_le_getD_of_sorted hs (by omega : j ≤ cut - 1) hlast

theorem firstValue_correct {xs : List Nat} {low high cut : Nat}
    (hs : xs.Pairwise (· ≤ ·)) (hc : Cut xs low cut) :
    FirstResult xs low high (firstValue xs high cut) := by
  obtain ⟨hcut, hbefore, hafter⟩ := hc
  by_cases hend : cut = xs.length
  · left
    refine ⟨by simp [firstValue, hend], ?_⟩
    intro x hx hxl
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hh := hbefore j (by omega)
    rw [List.getD_eq_getElem _ _ hj] at hh
    omega
  · have hi : cut < xs.length := by omega
    have hp := hafter cut le_rfl hi
    by_cases hhigh : xs.getD cut 0 < high
    · right
      have he : firstValue xs high cut = xs.getD cut 0 + 1 := by
        simp only [firstValue, hend, ite_false, hhigh, ite_true]
      rw [he]
      simp only [Nat.add_sub_cancel]
      refine ⟨by omega, ?_, hp, hhigh, ?_⟩
      · rw [List.getD_eq_getElem _ _ hi]
        exact List.getElem_mem hi
      · intro x hx hxl
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        have hcutj : cut ≤ j := by
          by_contra hn
          have hh := hbefore j (by omega)
          rw [List.getD_eq_getElem _ _ hj] at hh
          omega
        simpa only [List.getD_eq_getElem _ _ hj] using
          WordRAM.Std.getD_le_getD_of_sorted hs hcutj hj
    · left
      refine ⟨by simp only [firstValue, hend, ite_false, hhigh], ?_⟩
      intro x hx hxl
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      have hcutj : cut ≤ j := by
        by_contra hn
        have hh := hbefore j (by omega)
        rw [List.getD_eq_getElem _ _ hj] at hh
        omega
      have hh := WordRAM.Std.getD_le_getD_of_sorted hs hcutj hj
      rw [List.getD_eq_getElem _ _ hj] at hh
      omega

wram_def lastInInterval (search : Nat) (a, n, low, high) {
  cut := search(a, n, high)
  if cut == 0 { return 0 }
  value := mem[a + (cut - 1)]
  if value < low { return 0 }
  return value + 1
}

wram_def firstInInterval (search : Nat) (a, n, low, high) {
  cut := search(a, n, low)
  if cut == n { return 0 }
  value := mem[a + cut]
  if value < high { return value + 1 }
  return 0
}

def lastSpec (w : Nat) : Spec (List Nat × Nat × Nat) where
  pre := fun (xs, low, high) args => ⨆ a : Nat,
    ⌜args = [a, xs.length, low, high] ∧ xs.Pairwise (· ≤ ·) ∧ 2 < 2 ^ w⌝ * Assn.list a xs
  post := fun (xs, low, high) args value => ⨆ a : Nat,
    ⌜args = [a, xs.length, low, high] ∧ LastResult xs low high value⌝ * Assn.list a xs

def firstSpec (w : Nat) : Spec (List Nat × Nat × Nat) where
  pre := fun (xs, low, high) args => ⨆ a : Nat,
    ⌜args = [a, xs.length, low, high] ∧ xs.Pairwise (· ≤ ·) ∧ 2 < 2 ^ w⌝ * Assn.list a xs
  post := fun (xs, low, high) args value => ⨆ a : Nat,
    ⌜args = [a, xs.length, low, high] ∧ FirstResult xs low high value⌝ * Assn.list a xs

theorem lastInInterval_meets {w : Nat} {program : Program} {proc search : Nat}
    (hp : program.procs[proc]? = some (lastInInterval search))
    (hsearch : program.procs[search]? = some WordRAM.Std.lowerBound) :
    Meets w program proc ((lastSpec w).withCost fun x _ => 24 * Nat.clog 2 (x.1.length + 1) + 70) := by
  have hs := WordRAM.Std.lowerBound_meets (w := w) hsearch
  sep_enter ⟨xs, low, high⟩
  sep_run
  · simpa only [lastValue, hcond, ite_true] using
      lastValue_correct (low := low) h ⟨h_2, h_3, h_4⟩
  · have hread : xs.getD (cut - 1) 0 = value := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hvalue.symm
    simpa only [lastValue, hcond, ite_false, hread, hcond_1, ite_true] using
      lastValue_correct (low := low) h ⟨h_2, h_3, h_4⟩
  · have hh := h_3 (cut - 1) (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), ← hvalue] at hh
    omega
  · have hread : xs.getD (cut - 1) 0 = value := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hvalue.symm
    have hn : ¬value < low := by omega
    simpa only [lastValue, hcond, ite_false, hread, hn] using
      lastValue_correct (low := low) h ⟨h_2, h_3, h_4⟩

theorem firstInInterval_meets {w : Nat} {program : Program} {proc search : Nat}
    (hp : program.procs[proc]? = some (firstInInterval search))
    (hsearch : program.procs[search]? = some WordRAM.Std.lowerBound) :
    Meets w program proc ((firstSpec w).withCost fun x _ => 24 * Nat.clog 2 (x.1.length + 1) + 70) := by
  have hs := WordRAM.Std.lowerBound_meets (w := w) hsearch
  sep_enter ⟨xs, low, high⟩
  sep_run
  · simpa only [firstValue, hcond, ite_true] using
      firstValue_correct (high := high) h ⟨h_2, h_3, h_4⟩
  · have hread := List.getD_eq_getElem xs 0 (by omega : cut < xs.length)
    simpa only [firstValue, hcond, ite_false, hread, hcond_1, ite_true] using
      firstValue_correct (high := high) h ⟨h_2, h_3, h_4⟩
  · have hread := List.getD_eq_getElem xs 0 (by omega : cut < xs.length)
    have hn : ¬xs[cut] < high := by omega
    simpa only [firstValue, hcond, ite_false, hread, hn] using
      firstValue_correct (high := high) h ⟨h_2, h_3, h_4⟩

theorem lastInInterval_meetsO {w : Nat} {program : Program} {proc search : Nat}
    (hp : program.procs[proc]? = some (lastInInterval search))
    (hsearch : program.procs[search]? = some WordRAM.Std.lowerBound) :
    MeetsO w program proc (lastSpec w) (fun x _ => Nat.log 2 x.1.length + 1) := by
  refine MeetsO.of_meets (lastInInterval_meets hp hsearch) ⟨94, fun xa => ?_⟩
  have hh := WordRAM.Std.clog_succ_le_log_add_one xa.1.1.length
  dsimp only
  omega

theorem firstInInterval_meetsO {w : Nat} {program : Program} {proc search : Nat}
    (hp : program.procs[proc]? = some (firstInInterval search))
    (hsearch : program.procs[search]? = some WordRAM.Std.lowerBound) :
    MeetsO w program proc (firstSpec w) (fun x _ => Nat.log 2 x.1.length + 1) := by
  refine MeetsO.of_meets (firstInInterval_meets hp hsearch) ⟨94, fun xa => ?_⟩
  have hh := WordRAM.Std.clog_succ_le_log_add_one xa.1.1.length
  dsimp only
  omega

/-- Closed placement of both oriented interval queries and their actual binary search. -/
def intervalProgram : Program := ⟨[lastInInterval 2, firstInInterval 2, WordRAM.Std.lowerBound]⟩

theorem intervalProgram_deterministic : intervalProgram.IsDeterministic := by
  simp [intervalProgram, Program.IsDeterministic, lastInInterval, firstInInterval,
    WordRAM.Std.lowerBound, Stmt.NoRand]

theorem intervalProgram_correct (w : Nat) :
    Meets w intervalProgram 0 ((lastSpec w).withCost
      fun x _ => 24 * Nat.clog 2 (x.1.length + 1) + 70) ∧
    Meets w intervalProgram 1 ((firstSpec w).withCost
      fun x _ => 24 * Nat.clog 2 (x.1.length + 1) + 70) := by
  exact ⟨lastInInterval_meets (search := 2) (by simp [intervalProgram]) (by simp [intervalProgram]),
    firstInInterval_meets (search := 2) (by simp [intervalProgram]) (by simp [intervalProgram])⟩

end BuyAtBulkTight.Execution.IntervalOccurrence
