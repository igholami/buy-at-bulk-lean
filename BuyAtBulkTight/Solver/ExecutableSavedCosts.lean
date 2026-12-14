import BuyAtBulkTight.Solver.ExecutableCandidateCostMachine
import BuyAtBulkTight.Solver.ExecutableMinimumModel
import BuyAtBulkTight.Solver.SequentialApproximation

set_option autoImplicit false

/-! The candidate list here is a proof view of the saved pointer cells in
the final memory. The minimum program reads those cells directly. In
particular, the list does not execute a new flow solver or reconstruct a
different path distribution. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSavedCosts

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableSequential
open ExecutableSequentialLoop ExecutableSequentialSweeps ExecutableCandidateCost

local instance savedCostsDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance savedCostsDecidableRel {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance savedCostsPaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

theorem saved_at_start {lower upper base T t : ℕ} {mem : ℕ → ℕ}
    (stored : SavedRange family c solver coins
      (family.system.start c (family.oracle c.denominator c.positive solver coins) t)
      lower upper base mem T) (j : ℕ) (within : j < T) :
    SavedAt family c solver coins
      (family.system.start c (family.oracle c.denominator c.positive solver coins) (t + j))
      lower upper (base + j) mem := by
  induction T generalizing t base j with
  | zero => omega
  | succ T induction =>
      cases j with
      | zero => simpa only [Nat.add_zero] using stored.1
      | succ j =>
          have tail : SavedRange family c solver coins
              (family.system.start c (family.oracle c.denominator c.positive solver coins) (t + 1))
              lower upper (base + 1) mem T := stored.2
          have next := induction tail j (by omega)
          simpa only [Nat.add_assoc, Nat.add_comm 1 j] using next

def candidates (rentals : Fin h → ℕ) (base T : ℕ) (mem : ℕ → ℕ) : List ExecutableMinimum.Candidate :=
  List.ofFn (fun j : Fin T =>
    ⟨mem (base + j.val), columns family rentals (mem (base + j.val)) mem⟩)

theorem candidates_length (rentals : Fin h → ℕ) (base T : ℕ) (mem : ℕ → ℕ) :
    (candidates family rentals base T mem).length = T := List.length_ofFn

theorem candidates_at (rentals : Fin h → ℕ) (base T : ℕ) (mem : ℕ → ℕ) :
    ListAt mem base ((candidates family rentals base T mem).map ExecutableMinimum.Candidate.table) := by
  simp only [candidates, List.map_ofFn, Function.comp_def]
  intro j within
  simp only [List.getElem_ofFn]

theorem candidates_stored (B w : ℕ) (rentals : Fin h → ℕ)
    {lower upper base T t records coefficient : ℕ} {mem : ℕ → ℕ}
    (stored : SavedRange family c solver coins
      (family.system.start c (family.oracle c.denominator c.positive solver coins) t)
      lower upper base mem T)
    (buyingBound : ∀ v, (family.buying v).natAbs ≤ B)
    (rentalBound : ∀ i v, (family.rental i v).natAbs ≤ B)
    (rentalPointers : ∀ i : Fin h, mem (records + 6 * i.val + 4) = rentals i)
    (rentalAt : ∀ i, ListAt mem (rentals i) (List.ofFn (fun v => (family.rental i v).toNat)))
    (rentalBefore : ∀ i, rentals i + n ≤ upper)
    (buyingAt : ∀ v : Fin n, mem (coefficient + 3 * v.val + 1) = (family.buying v).toNat)
    (upperWord : upper < 2 ^ w) (scalarWord : scalarBound n h c.denominator B < 2 ^ w) :
    ∀ candidate ∈ candidates family rentals base T mem,
      candidate.Stored w h n records coefficient mem := by
  intro candidate member
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
  have saved := saved_at_start family c solver coins stored j.val j.isLt
  have MWord : c.denominator < 2 ^ w := by dsimp only [scalarBound] at scalarWord; omega
  have BWord : B < 2 ^ w := by dsimp only [scalarBound] at scalarWord; omega
  refine ⟨List.length_ofFn, ?_, saved.2.1.trans_lt upperWord, ?_⟩
  · exact columns_stored family c solver coins B w rentals saved.2.2 (initialFlows family)
      buyingBound rentalBound rentalPointers rentalAt rentalBefore buyingAt upperWord MWord BWord
  · change ExecutableCostColumns.value (columns family rentals (mem (base + j.val)) mem) < 2 ^ w
    rw [columns_value]
    have bound := objective_le family c solver coins B saved.2.2 (initialFlows family) buyingBound rentalBound
    dsimp only [scalarBound] at scalarWord
    omega

theorem candidate_cost (rentals : Fin h → ℕ) (requests : 0 < h)
    {lower upper base T t : ℕ} {mem : ℕ → ℕ}
    (stored : SavedRange family c solver coins
      (family.system.start c (family.oracle c.denominator c.positive solver coins) t)
      lower upper base mem T) (j : ℕ) (within : j < T) :
    ((candidates family rentals base T mem)[j]'(by simpa only [candidates_length] using within)).value =
      objective family (mem (base + j)) mem := by
  simp only [candidates, List.getElem_ofFn, ExecutableMinimum.Candidate.value, columns_value]

theorem candidate_cost_cast (rentals : Fin h → ℕ) (requests : 0 < h)
    {lower upper base T t : ℕ} {mem : ℕ → ℕ}
    (stored : SavedRange family c solver coins
      (family.system.start c (family.oracle c.denominator c.positive solver coins) t)
      lower upper base mem T) (j : ℕ) (within : j < T) :
    (((candidates family rentals base T mem)[j]'(by simpa only [candidates_length] using within)).value : ℝ) =
      (c.denominator : ℝ) *
        (family.system.sweepCandidate c (family.oracle c.denominator c.positive solver coins) requests (t + j)).cost := by
  rw [candidate_cost family c solver coins rentals requests stored j within]
  have saved := saved_at_start family c solver coins stored j within
  have exactCost := objective_cast family c solver coins requests saved.2.2 (initialFlows family)
  rw [ResourceSystem.recordedCandidate_eq] at exactCost
  exact exactCost

/-- The concrete strict-improvement scan selects a candidate satisfying
the approximation bound for the same ordered oracle used by all sweeps. -/
theorem selected_approximation (rentals : Fin h → ℕ) (requests : 0 < h)
    {lower upper base T : ℕ} {mem : ℕ → ℕ} (positive : 0 < T)
    (stored : SavedRange family c solver coins (GridOpening.initial c) lower upper base mem T)
    (horizon : Real.log (2 * (c.denominator : ℝ)) ≤ (T : ℝ) * c.eta ^ 2)
    (reference : family.system.FractionalRouting)
    (grid : family.system.gridError c ≤ 2 * c.eta ^ 2 * reference.cost) :
    (family.system.sweepCandidate c (family.oracle c.denominator c.positive solver coins) requests
      (ExecutableMinimum.selected (candidates family rentals base T mem)).1).cost ≤
        (1 + 6 * c.eta) * reference.cost := by
  let cs := candidates family rentals base T mem
  have nonempty : cs ≠ [] := by
    intro empty
    have count := candidates_length family rentals base T mem
    change cs.length = T at count
    rw [empty, List.length_nil] at count
    omega
  let best := family.system.bestIndex c (family.oracle c.denominator c.positive solver coins) requests T positive
  have bestWithin : best < T := family.system.bestIndex_lt c
    (family.oracle c.denominator c.positive solver coins) requests T positive
  have selectedWithin : (ExecutableMinimum.selected cs).1 < T := by
    simpa only [cs, candidates_length] using ExecutableMinimum.selected_lt nonempty
  have selectedLe := ExecutableMinimum.selected_le nonempty best
    (by simpa only [cs, candidates_length] using bestWithin)
  rw [← ExecutableMinimum.selected_value nonempty] at selectedLe
  have selectedCast := candidate_cost_cast family c solver coins rentals requests
    (t := 0) stored (ExecutableMinimum.selected cs).1 selectedWithin
  have bestCast := candidate_cost_cast family c solver coins rentals requests (t := 0) stored best bestWithin
  simp only [Nat.zero_add] at selectedCast bestCast
  have scaled : (((cs[(ExecutableMinimum.selected cs).1]'(ExecutableMinimum.selected_lt nonempty)).value : ℕ) : ℝ) ≤
      ((cs[best]'(by simpa only [cs, candidates_length] using bestWithin)).value : ℝ) := by
    exact_mod_cast selectedLe
  rw [selectedCast, bestCast] at scaled
  have MPositive : (0 : ℝ) < c.denominator := by exact_mod_cast c.positive
  have better : (family.system.sweepCandidate c (family.oracle c.denominator c.positive solver coins) requests
      (ExecutableMinimum.selected cs).1).cost ≤
        (family.system.bestCandidate c (family.oracle c.denominator c.positive solver coins) requests T positive).cost := by
    change _ ≤ (family.system.sweepCandidate c (family.oracle c.denominator c.positive solver coins) requests best).cost
    nlinarith
  exact better.trans (family.system.bestCandidate_approximation c
    (family.oracle c.denominator c.positive solver coins) requests T positive horizon reference grid)

end BuyAtBulkTight.Solver.ExecutableSavedCosts

#print axioms BuyAtBulkTight.Solver.ExecutableSavedCosts.candidates_stored
#print axioms BuyAtBulkTight.Solver.ExecutableSavedCosts.candidate_cost_cast
#print axioms BuyAtBulkTight.Solver.ExecutableSavedCosts.selected_approximation
