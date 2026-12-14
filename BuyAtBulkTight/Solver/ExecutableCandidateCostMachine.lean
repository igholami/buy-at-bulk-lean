import BuyAtBulkTight.Solver.ExecutableCandidateCostLayout

set_option autoImplicit false

/-! The concrete candidate-cost scan reads the retained flow tables and
the same physical buying/rental cells. Its return is the exact integer
objective of that saved sweep, and every instruction is charged. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableCandidateCost

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableSequential ExecutableSequentialLoop

local instance costMachineDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance costMachineDecidableRel {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool) (rentals : Fin h → ℕ)
local instance costMachinePaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

/-- Proof-only initial feasible flows, all overwritten by the completed sweep. -/
def initialFlows : ∀ i, UnitFlow ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => UnitFlow.dirac (family.paths i)

def scalarBound (n h M B : ℕ) : ℕ := 10 + B + M + (n + h * n) * B * M

def contract (B w lower upper : ℕ) (x : GridOpening (Fin n) c) : Contract where
  pre args mem := ∃ table records coefficient,
    args = [table, records, h, 0, n, coefficient, 0] ∧
    Snapshot family c solver coins x lower upper table mem ∧
    table + h ≤ upper ∧ records + 6 * h ≤ upper ∧ coefficient + 3 * n ≤ upper ∧
    (∀ i : Fin h, mem (records + 6 * i.val + 4) = rentals i) ∧
    (∀ i, ListAt mem (rentals i) (List.ofFn (fun v => (family.rental i v).toNat))) ∧
    (∀ i, rentals i + n ≤ upper) ∧
    (∀ v : Fin n, mem (coefficient + 3 * v.val + 1) = (family.buying v).toNat) ∧
    upper < 2 ^ w ∧ scalarBound n h c.denominator B < 2 ^ w
  post args before returned after := returned = objective family (args.getD 0 0) before ∧ after = before
  cost _ _ := (450 * h + 250) * n + 40

theorem meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (ExecutableCostColumns.module b))
    (B lower upper : ℕ) (x : GridOpening (Fin n) c)
    (buying : ∀ v, (family.buying v).natAbs ≤ B) (rental : ∀ i v, (family.rental i v).natAbs ≤ B) :
    MeetsContract w host b (contract family c solver coins rentals B w lower upper x) := by
  intro args mem pos hostCoins words pre
  obtain ⟨table, records, coefficient, rfl, snapshot, tableBefore, recordsBefore, coefficientBefore,
    rentalPointers, rentalAt, rentalBefore, buyingAt, upperWord, scalarWord⟩ := pre
  let cs := columns family rentals table mem
  have count : cs.length = n := List.length_ofFn
  have MWord : c.denominator < 2 ^ w := by dsimp only [scalarBound] at scalarWord; omega
  have BWord : B < 2 ^ w := by dsimp only [scalarBound] at scalarWord; omega
  have valueWord : objective family table mem < 2 ^ w := by
    have bound := objective_le family c solver coins B snapshot (initialFlows family) buying rental
    dsimp only [scalarBound] at scalarWord
    omega
  have representation := columns_stored family c solver coins B w rentals snapshot (initialFlows family)
    buying rental rentalPointers rentalAt rentalBefore buyingAt upperWord MWord BWord
  have oldPre : (ExecutableCostColumns.contract w h 0 0 cs).pre
      [table, records, h, 0, n, coefficient, 0] mem := by
    refine ⟨table, records, coefficient, by rw [count], representation,
      tableBefore.trans_lt upperWord, recordsBefore.trans_lt upperWord, ?_, ?_, ?_, ?_⟩
    · rw [count]
      omega
    · rw [count]
      exact coefficientBefore.trans_lt upperWord
    · dsimp only [scalarBound] at scalarWord
      omega
    · simpa only [cs, columns_value, Nat.zero_add] using valueWord
  have original := ExecutableCostColumns.meetsContract (w := w) installed h 0 0 cs
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ := original _ mem pos hostCoins words oldPre
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ?_, ?_⟩
  · change outcome.value = objective family table mem ∧ finalState.mem = mem
    simpa only [ExecutableCostColumns.contract, cs, columns_value, Nat.zero_add] using post
  · simpa only [ExecutableCostColumns.contract, contract, count] using bound

/-- The returned machine integer is precisely M times the cost appearing
in the approximation proof, for this same saved sweep. -/
theorem exact_meetsContract {w b : ℕ} {host : Program} (installed : host.HasAt b (ExecutableCostColumns.module b))
    (B lower upper : ℕ) (requests : 0 < h) (x : GridOpening (Fin n) c)
    (buying : ∀ v, (family.buying v).natAbs ≤ B) (rental : ∀ i v, (family.rental i v).natAbs ≤ B) :
    MeetsContract w host b
      { pre := (contract family c solver coins rentals B w lower upper x).pre
        post := fun args before returned after =>
          (contract family c solver coins rentals B w lower upper x).post args before returned after ∧
          (returned : ℝ) = (c.denominator : ℝ) *
            (family.system.recordedCandidate c (family.oracle c.denominator c.positive solver coins)
              requests x (initialFlows family)).cost
        cost := (contract family c solver coins rentals B w lower upper x).cost } := by
  have original := meetsContract family c solver coins rentals (w := w) installed B lower upper x buying rental
  intro args mem pos hostCoins words pre
  obtain ⟨body, bodyAt, outcome, finalState, cost, run, post, bound⟩ := original args mem pos hostCoins words pre
  obtain ⟨table, records, coefficient, rfl, snapshot, _⟩ := pre
  refine ⟨body, bodyAt, outcome, finalState, cost, run, ⟨post, ?_⟩, bound⟩
  rw [post.1]
  exact objective_cast family c solver coins requests snapshot (initialFlows family)

end BuyAtBulkTight.Solver.ExecutableCandidateCost

#print axioms BuyAtBulkTight.Solver.ExecutableCandidateCost.exact_meetsContract
