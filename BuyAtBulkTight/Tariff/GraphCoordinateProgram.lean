import BuyAtBulkTight.Tariff.GraphCoordinateStep

/-! A fixed rectangular-loop program materializes an entire clone-coordinate
array. The explicit empty-row branch also covers zero commodities. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates
open OAI.Optimization.LinearProgramming RAM RAM.Block

def rowInit : Mode → Block
  | .product => .op (.addrCopy 11 2)
  | .difference => .op (.addrConst 11 1)

def gridInit (mode : Mode) : Block := .seq (.op (.addrConst 0 0))
  (.seq (.op (.addrConst 3 0)) (.seq (.op (.addrConst 4 0))
    (.seq (.op (.incr 9 2)) (.seq (.op (.addrConst 10 0)) (rowInit mode)))))

def gridInitialized (mode : Mode) (m : Memory ℚ) : Memory ℚ :=
  (((((m.putIndex 0 0).putIndex 3 0).putIndex 4 0).putIndex 9 (m.index 2+1)).putIndex 10 0).putIndex 11 (rows mode (m.index 2))

theorem gridInit_correct (mode : Mode) (m : Memory ℚ) (B : ℕ) (safe : Bounded B m) :
    Eval (Bounded B) (gridInit mode) m 6 (gridInitialized mode m) := by
  have constI (u : Memory ℚ) (ok : Bounded B u) (r x : ℕ) :
      Eval (Bounded B) (.op (.addrConst r x)) u 1 (u.putIndex r x) :=
    .op ok (ok.putIndex _ _) (fun _ => rfl)
  have a := constI m safe 0 0
  have b := constI _ a.safe_end 3 0
  have c := constI _ b.safe_end 4 0
  have d := increment _ c.safe_end 9 2
  have e := constI _ d.safe_end 10 0
  cases mode with
  | product =>
    have f := indexCopy _ e.safe_end 11 2
    simpa [gridInit, gridInitialized, rowInit, rows, Memory.putIndex, Bounded, Tape.Good] using a.seq (b.seq (c.seq (d.seq (e.seq f))))
  | difference =>
    have f := constI _ e.safe_end 11 1
    simpa [gridInit, gridInitialized, rowInit, rows, Memory.putIndex, Bounded, Tape.Good] using a.seq (b.seq (c.seq (d.seq (e.seq f))))

theorem gridInitial_invariant {V h : ℕ} {z : Fin V → Fin h → ℚ} {mode : Mode} {B : ℕ}
    {source initial : Memory ℚ} (old : Stable V h B source initial)
    (vertices : initial.index 1 = V) (commodities : initial.index 2 = h)
    (positive : 0 < rows mode h) :
    GridInvariant mode z B initial (entries mode V h) (gridInitialized mode initial) := by
  refine ⟨old.safe, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => rfl, ?_⟩
  · simp [gridInitialized, Memory.putIndex]
  · simpa [gridInitialized, Memory.putIndex] using positive
  · simp [gridInitialized, Memory.putIndex]
  · simpa [gridInitialized, Memory.putIndex] using vertices
  · simpa [gridInitialized, Memory.putIndex] using commodities
  · simp [gridInitialized, Memory.putIndex, commodities]
  · simp [gridInitialized, Memory.putIndex, commodities]
  · simp [gridInitialized, Memory.putIndex, RectCounter.rank]
  · intro v i j impossible
    simp only [Nat.sub_self, Nat.not_lt_zero] at impossible

def gridLoop (mode : Mode) : Block := .loop (.addrLT 0 1) (gridStep mode)

theorem gridLoop_correct {V h : ℕ} {z : Fin V → Fin h → ℚ} {mode : Mode} {B : ℕ}
    {source initial : Memory ℚ} (sources : Sources z B source) (old : Stable V h B source initial)
    (vertices : initial.index 1 = V) (commodities : initial.index 2 = h)
    (positive : 0 < rows mode h) :
    ∃ cost final, Eval (Bounded (workBits B)) (gridLoop mode) (gridInitialized mode initial) cost final ∧
      cost ≤ entries mode V h*(coordinateBound V h+9)+1 ∧ GridInvariant mode z B initial 0 final := by
  let I := GridInvariant mode z B initial
  have zero (s : Memory ℚ) (inv : I 0 s) : (Cond.addrLT 0 1).test s = false := by
    have finished : s.index 0 = V := by
      by_contra different
      have smaller : s.index 0 < V := by have := inv.vertex_le; omega
      have inside := RectCounter.rank_lt smaller inv.row_lt inv.copy_lt
      rw [inv.cursor, Nat.sub_zero] at inside
      exact (Nat.lt_irrefl _ inside)
    simp only [Cond.test, finished, inv.vertices, lt_self_iff_false, decide_false]
  have active (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) : (Cond.addrLT 0 1).test s = true := by
    have less : RectCounter.rank (rows mode h) (h+1) (s.index 0) (s.index 3) (s.index 4) <
        V*rows mode h*(h+1) := by
      rw [inv.cursor]
      change entries mode V h-(n+1) < entries mode V h
      have := inv.remaining_le
      omega
    have before := RectCounter.vertex_lt_of_rank_lt less
    simpa only [Cond.test, inv.vertices, decide_eq_true_eq] using before
  have step (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) :
      ∃ cost final, Eval (Bounded (workBits B)) (gridStep mode) s cost final ∧
        cost ≤ coordinateBound V h+7 ∧ I n final := inv.next sources old
  have initialInv : I (entries mode V h) (gridInitialized mode initial) :=
    gridInitial_invariant old vertices commodities positive
  obtain ⟨cost, final, run, count, done⟩ := Tape.loop_down (safe := Bounded (workBits B))
    (.addrLT 0 1) (gridStep mode) I (coordinateBound V h+7) (fun _ inv => inv.safe)
    zero active step (entries mode V h) (gridInitialized mode initial) initialInv
  refine ⟨cost, final, run, ?_, done⟩
  have equal : 1+(2+(coordinateBound V h+7))*entries mode V h =
      entries mode V h*(coordinateBound V h+9)+1 := by ring
  rw [equal] at count
  exact count

def gridBody (mode : Mode) : Block := .seq (gridInit mode)
  (.branch (.addrLT 10 11) (gridLoop mode) .skip)

def gridInstructionBound (mode : Mode) (V h : ℕ) : ℕ :=
  entries mode V h*(coordinateBound V h+9)+10

theorem gridBody_correct {V h : ℕ} {z : Fin V → Fin h → ℚ} {mode : Mode} {B : ℕ}
    {source initial : Memory ℚ} (sources : Sources z B source) (old : Stable V h B source initial)
    (vertices : initial.index 1 = V) (commodities : initial.index 2 = h) :
    ∃ cost final, Eval (Bounded (workBits B)) (gridBody mode) initial cost final ∧
      cost+1 ≤ gridInstructionBound mode V h ∧
      (∀ (v : Fin V) (i : Fin (rows mode h)) (j : Fin (h+1)),
        final.data (address mode V h v i j) = value mode z v i j) ∧
      (∀ k, 3 ≤ k → (k < base mode V h ∨ base mode V h+entries mode V h ≤ k) →
        final.data k = initial.data k) ∧
      final.index 1 = V ∧ final.index 2 = h ∧ Stable V h B source final := by
  have init := gridInit_correct mode initial _ old.safe
  by_cases positive : 0 < rows mode h
  · have test : (Cond.addrLT 10 11).test (gridInitialized mode initial) = true := by
      simp [Cond.test, gridInitialized, Memory.putIndex, commodities, positive]
    obtain ⟨cost, final, run, count, inv⟩ := gridLoop_correct sources old vertices commodities positive
    refine ⟨6+(1+cost+1), final, init.seq (.branchTrue test run), ?_, ?_, inv.data_frame,
      inv.vertices, inv.commodities, inv.stable old⟩
    · unfold gridInstructionBound
      omega
    · intro v i j
      apply inv.output
      simpa only [Nat.sub_zero, entries] using RectCounter.rank_lt v.isLt i.isLt j.isLt
  · have empty : rows mode h = 0 := by omega
    have test : (Cond.addrLT 10 11).test (gridInitialized mode initial) = false := by
      simp [Cond.test, gridInitialized, Memory.putIndex, commodities, empty]
    refine ⟨7, gridInitialized mode initial, init.seq (.branchFalse test (.skip init.safe_end)),
      by unfold gridInstructionBound; omega, ?_, fun _ _ _ => rfl, ?_, ?_, ?_⟩
    · intro v i
      have impossible := i.isLt
      omega
    · simpa [gridInitialized, Memory.putIndex] using vertices
    · simpa [gridInitialized, Memory.putIndex] using commodities
    · exact ⟨old.safe, old.source_frame⟩

theorem gridInstructionBound_polynomial (mode : Mode) (V h : ℕ) :
    gridInstructionBound mode V h ≤ 200000*(V+h+2)^8 := by
  let S := V+h+2
  have positive : 1 ≤ S := by dsimp [S]; omega
  have rowsBound : rows mode h ≤ S := by cases mode <;> dsimp [rows,S] <;> omega
  have count : entries mode V h ≤ S^3 := by
    have product := Nat.mul_le_mul (Nat.mul_le_mul (show V ≤ S by dsimp [S]; omega) rowsBound)
      (show h+1 ≤ S by dsimp [S]; omega)
    simpa only [entries, pow_succ, pow_zero, Nat.one_mul] using product
  have fifth : 1 ≤ S^5 := Nat.one_le_pow 5 S positive
  have eighth : 1 ≤ S^8 := Nat.one_le_pow 8 S positive
  have coordinate : coordinateBound V h+9 ≤ 100017*S^5 := by
    unfold coordinateBound headerBound
    have equal : V+h+1+1 = S := rfl
    rw [equal]
    omega
  have product := Nat.mul_le_mul count coordinate
  have equal : S^3*(100017*S^5) = 100017*S^8 := by ring
  rw [equal] at product
  change entries mode V h*(coordinateBound V h+9)+10 ≤ 200000*S^8
  omega

end BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates

#print axioms BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates.gridBody_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.GraphCoordinates.gridInstructionBound_polynomial
