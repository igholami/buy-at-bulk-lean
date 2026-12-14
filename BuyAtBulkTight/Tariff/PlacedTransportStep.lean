import BuyAtBulkTight.Tariff.PlacedTransportLayout

/-! Loop invariant for the full transport tensor. A coordinate is written
exactly once in row-major order. All original scalar inputs and parent-map
entries survive every iteration. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.PlacedTransport
open OAI.Optimization.LinearProgramming
open RAM RAM.Block

def position (D : Data) (s : Memory ℚ) : ℕ :=
  CloneCounter.rank D.clones (s.index 6) (s.index 7) (s.index 8)

theorem Data.outputAddress_rank (D : Data) (i a b : ℕ) :
    D.outputAddress i a b = D.outputStart+CloneCounter.rank D.clones i a b := by
  simp only [Data.outputAddress, CloneCounter.rank, Nat.add_assoc]

structure Invariant (D : Data) (B : ℕ) (initial : Memory ℚ) (remaining : ℕ) (s : Memory ℚ) : Prop where
  stable : Stable D B initial s
  commodity : s.index 6 ≤ D.commodities
  left : s.index 7 < D.clones
  right : s.index 8 < D.clones
  remaining_eq : position D s+remaining = D.entries
  written : ∀ i : Fin D.commodities, ∀ a b : Fin D.clones,
    CloneCounter.rank D.clones i a b < position D s →
      s.data (D.outputAddress i a b) = D.value i a b

theorem Invariant.active {D : Data} {B n : ℕ} {initial s : Memory ℚ}
    (inv : Invariant D B initial (n+1) s) : s.index 6 < D.commodities := by
  have lower : s.index 6 * D.clones * D.clones ≤ position D s := by
    dsimp [position, CloneCounter.rank]
    nlinarith
  have total := inv.remaining_eq
  have upper := inv.commodity
  by_contra nonactive
  have equal : s.index 6 = D.commodities := by omega
  rw [equal] at lower
  change position D s+(n+1) = D.commodities*D.clones*D.clones at total
  omega

theorem Invariant.finished {D : Data} {B : ℕ} {initial s : Memory ℚ}
    (inv : Invariant D B initial 0 s) : s.index 6 = D.commodities := by
  have positive : 0 < D.clones := by have := inv.left; omega
  have equal : CloneCounter.rank D.clones (s.index 6) (s.index 7) (s.index 8) =
      CloneCounter.rank D.clones D.commodities 0 0 := by
    simpa [position, Data.entries, CloneCounter.rank] using inv.remaining_eq
  exact (CloneCounter.rank_injective inv.left inv.right positive positive equal).1

theorem coordinate_correct {D : Data} {B : ℕ} {initial s : Memory ℚ}
    (encoding : Encoding D B initial) (stable : Stable D B initial s)
    {i : Fin D.commodities} {a b : Fin D.clones} (current : Current D s i a b) :
    ∃ cost t, Eval (Bounded (3+10*B)) CloneCoordinate.block s cost t ∧
      cost ≤ CloneAddresses.instructionBound D.addressBound+6 ∧
      Stable D B initial t ∧ Current D t i a b ∧
      t.data (D.outputAddress i a b) = D.value i a b ∧
      (∀ j, 3 ≤ j → j ≠ D.outputAddress i a b → t.data j = s.data j) := by
  obtain ⟨cost, t, run, cost_bound, output, frame, small, parameters, parents⟩ :=
    CloneCoordinate.block_correct s B D.addressBound (stable.input encoding current)
  have destination := (stable.addresses encoding current).2.2.2
  rw [destination, stable.value encoding current] at output
  rw [destination] at frame
  refine ⟨cost, t, run, cost_bound, ?_, ?_, output, frame⟩
  · refine ⟨run.safe_end, small, ?_, ?_, ?_⟩
    · intro j low high
      exact (parameters j (by omega) high).trans (stable.parameters j low high)
    · intro j low
      exact (parents j low).trans (stable.parents j low)
    · intro j low high
      have different : j ≠ D.outputAddress i a b := by have := (D.output_range i a b).1; omega
      exact (frame j low different).trans (stable.sources j low high)
  · exact ⟨(parameters 6 (by decide) (by decide)).trans current.commodity,
      (parameters 7 (by decide) (by decide)).trans current.left,
      (parameters 8 (by decide) (by decide)).trans current.right⟩

def step : Block := .seq CloneCoordinate.block CloneCounter.block

theorem Invariant.step {D : Data} {B n : ℕ} {initial s : Memory ℚ}
    (encoding : Encoding D B initial) (inv : Invariant D B initial (n+1) s) :
    ∃ cost t, Eval (Bounded (3+10*B)) step s cost t ∧
      cost ≤ CloneAddresses.instructionBound D.addressBound+13 ∧ Invariant D B initial n t := by
  let i : Fin D.commodities := ⟨s.index 6, inv.active⟩
  let a : Fin D.clones := ⟨s.index 7, inv.left⟩
  let b : Fin D.clones := ⟨s.index 8, inv.right⟩
  have current : Current D s i a b := ⟨rfl, rfl, rfl⟩
  obtain ⟨k, u, write, kbound, stable, uc, output, frame⟩ :=
    coordinate_correct encoding inv.stable current
  have count : u.index 10 = D.clones :=
    (stable.parameters 10 (by decide) (by decide)).trans encoding.clones
  have c6 : u.index 6 = s.index 6 := uc.commodity
  have c7 : u.index 7 = s.index 7 := uc.left
  have c8 : u.index 8 = s.index 8 := uc.right
  have next_commodity_le : u.index 6+1 ≤ D.commodities := by
    rw [c6]
    exact Nat.succ_le_of_lt inv.active
  have positive : 0 < u.index 10 := by rw [count]; have := inv.left; omega
  have left : u.index 7 < u.index 10 := by rw [count, c7]; exact inv.left
  have right : u.index 8 < u.index 10 := by rw [count, c8]; exact inv.right
  obtain ⟨l, advance, lbound⟩ := CloneCounter.block_correct u (3+10*B) stable.safe
  let t := CloneCounter.result u
  have counters := CloneCounter.counters u positive left right
  rw [count] at counters
  have next_position : position D t = position D s+1 := by
    have rank := CloneCounter.rank_next u positive left right
    simpa only [t, position, count, c6, c7, c8] using rank
  have tdata : t.data = u.data := CloneCounter.data u
  have tframe (j : ℕ) (n6 : j ≠ 6) (n7 : j ≠ 7) (n8 : j ≠ 8) : t.index j = u.index j :=
    CloneCounter.frame u j n6 n7 n8
  have tstable : Stable D B initial t := by
    refine ⟨advance.safe_end, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases j6 : j.val = 6
      · rw [j6]
        exact counters.1.trans (next_commodity_le.trans D.size_bounds.1)
      by_cases j7 : j.val = 7
      · rw [j7]
        exact counters.2.1.le.trans D.size_bounds.2.2.1
      by_cases j8 : j.val = 8
      · rw [j8]
        exact counters.2.2.le.trans D.size_bounds.2.2.1
      rw [tframe _ j6 j7 j8]
      exact stable.small_indices j
    · intro j low high
      exact (tframe j (by omega) (by omega) (by omega)).trans (stable.parameters j low high)
    · intro j low
      exact (tframe j (by omega) (by omega) (by omega)).trans (stable.parents j low)
    · intro j low high
      exact (congrFun tdata j).trans (stable.sources j low high)
  refine ⟨k+l, t, write.seq advance, by omega, tstable, ?_, counters.2.1, counters.2.2, ?_, ?_⟩
  · exact counters.1.trans next_commodity_le
  · rw [next_position]
    have := inv.remaining_eq
    omega
  · intro j c d earlier
    rw [next_position] at earlier
    rw [show t.data = u.data from tdata]
    by_cases old : CloneCounter.rank D.clones j c d < position D s
    · have different : D.outputAddress j c d ≠ D.outputAddress i a b := by
        rw [Data.outputAddress_rank, Data.outputAddress_rank]
        change D.outputStart+CloneCounter.rank D.clones j c d ≠ D.outputStart+position D s
        omega
      rw [frame _ (D.start_low.trans (D.output_range j c d).1) different]
      exact inv.written j c d old
    · have equal : CloneCounter.rank D.clones j c d = CloneCounter.rank D.clones i a b := by
        change CloneCounter.rank D.clones j c d = position D s
        omega
      obtain ⟨ji, ca, db⟩ := CloneCounter.rank_injective c.isLt d.isLt a.isLt b.isLt equal
      have ji' : j = i := Fin.ext ji
      have ca' : c = a := Fin.ext ca
      have db' : d = b := Fin.ext db
      simpa only [ji', ca', db'] using output

end BuyAtBulkTight.Tariff.RationalMachine.PlacedTransport

#print axioms BuyAtBulkTight.Tariff.RationalMachine.PlacedTransport.Invariant.step
