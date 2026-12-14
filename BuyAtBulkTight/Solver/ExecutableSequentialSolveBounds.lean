import BuyAtBulkTight.Solver.ExecutableSequentialSolve

set_option autoImplicit false

/-! One host word bound and the complete charged instruction/storage
envelope for the sweep-and-selection program. The added cost scan is
read-only, so it introduces no heap allocation. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableSequentialSelection

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableSequential
open ExecutableSequentialLoop ExecutableSequentialSweeps ExecutableCandidateCost

local instance solveBoundsDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance solveBoundsDecidableRel {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
  (darts rentals : Fin h → ℕ)
local instance solveBoundsPaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

def wordEnvelope (B K limit T : ℕ) : ℕ :=
  10 + T + ExecutableSequentialSweeps.wordEnvelope family c solver B K limit +
    scalarBound n h c.denominator B

def hostWidth (B K limit T : ℕ) : ℕ := Nat.log 2 (wordEnvelope family c solver B K limit T) + 1

theorem uniform_words (B K limit T : ℕ) :
    let w := hostWidth family c solver B K limit T
    limit < 2 ^ w ∧ T < 2 ^ w ∧ 6 < 2 ^ w ∧
    scalarBound n h c.denominator B < 2 ^ w ∧ discountScalar c.denominator K B < 2 ^ w ∧
    ∀ i : Fin h, ExecutableOrderedStep.storageBound solver.wordConstant n (family.dartCount i)
      c.denominator K B (limit + 3 * n) < 2 ^ w := by
  have bound : wordEnvelope family c solver B K limit T < 2 ^ hostWidth family c solver B K limit T :=
    Nat.lt_pow_succ_log_self (by decide) _
  dsimp only [wordEnvelope, ExecutableSequentialSweeps.wordEnvelope] at bound
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro i
  have single := Finset.single_le_sum
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin h))) => Nat.zero_le
      (ExecutableOrderedStep.storageBound solver.wordConstant n (family.dartCount j)
        c.denominator K B (limit + 3 * n))) (Finset.mem_univ i)
  omega

theorem loop_instructions (B : ℕ) (entries : List (Entry h)) :
    ExecutableSequentialLoop.instructionBound family c solver B entries =
      (entries.map (fun entry => ExecutableOrderedStorage.instructionBound solver n
        (family.dartCount entry.index) c.denominator B)).sum +
        (950 * n + 850) * entries.length + 40 := by
  induction entries with
  | nil => simp [ExecutableSequentialLoop.instructionBound]
  | cons entry entries induction =>
      simp only [ExecutableSequentialLoop.instructionBound, List.map_cons, List.sum_cons,
        List.length_cons, Nat.mul_add, Nat.mul_one, induction]
      omega

/-- This includes the actual network builders, both MCF calls, label and
price traversal, opening/discount scans, saved tables, and final selection. -/
theorem instructionBound_explicit (B flowTable T : ℕ) :
    instructionBound family c solver darts rentals B flowTable T =
      T * ((∑ i : Fin h, ExecutableOrderedStorage.instructionBound solver n (family.dartCount i) c.denominator B) +
        (950 * n + 850) * h + 17 * h + 500 * n + 640 +
        ((450 * h + 250) * n + 400)) + 500 := by
  simp only [instructionBound, instructionUnit, loop_instructions, ExecutableMinimum.work,
    ExecutableSavedSweep.entries, schedule, List.map_ofFn, Function.comp_def, List.sum_ofFn, List.length_ofFn]
  ring

theorem argument_words {B K w guard limit flowTable T : ℕ} {row : Fin n → ℤ}
    {args : List ℕ} {mem : ℕ → ℕ}
    (pre : (contract family c solver coins darts rentals B K w guard limit flowTable T row).pre args mem) :
    ∀ value ∈ args, value < 2 ^ w :=
  ExecutableSequentialSweeps.argument_words family c solver coins darts rentals pre.1

/-- The read-only final selection preserves the sweep driver's complete
heap bound, including all saved raw-flow arrays. -/
theorem returned_storage {B K w guard limit flowTable T : ℕ} {row : Fin n → ℤ}
    {args : List ℕ} {before after : ℕ → ℕ} {index : ℕ}
    (post : (contract family c solver coins darts rentals B K w guard limit flowTable T row).post
      args before index after) :
    ∃ heapEnd, args.getD 9 0 ≤ heapEnd ∧
      heapEnd ≤ args.getD 9 0 + ExecutableSequentialSweeps.allocation family c solver B
        (ExecutableSavedSweep.entries darts rentals flowTable) * T ∧
      ZeroFrom after heapEnd := by
  obtain ⟨heapEnd, sweepPost, _, _⟩ := post
  exact ⟨heapEnd, sweepPost.1, sweepPost.2.1, sweepPost.2.2.2.2.2.2.2.1⟩

theorem program_approximation_meetsContract (B K w guard limit flowTable T : ℕ)
    (requests : 0 < h) (countPositive : 0 < T) (positive : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (buying : ∀ v, (family.buying v).natAbs ≤ B)
    (rental : ∀ i v, (family.rental i v).natAbs ≤ B)
    (row : Fin n → ℤ) (rowBound : ∀ v, (row v).natAbs ≤ B)
    (horizon : Real.log (2 * (c.denominator : ℝ)) ≤ (T : ℝ) * c.eta ^ 2)
    (reference : family.system.FractionalRouting)
    (grid : family.system.gridError c ≤ 2 * c.eta ^ 2 * reference.cost) :
    MeetsContract w (program solver) 0
      { pre := (contract family c solver coins darts rentals B K w guard limit flowTable T row).pre
        post := fun args before index after =>
          (contract family c solver coins darts rentals B K w guard limit flowTable T row).post args before index after ∧
          (family.system.sweepCandidate c (family.oracle c.denominator c.positive solver coins) requests index).cost ≤
            (1 + 6 * c.eta) * reference.cost
        cost := (contract family c solver coins darts rentals B K w guard limit flowTable T row).cost } :=
  approximation_meetsContract family c solver coins darts rentals (hasAt_self (module solver 0))
    B K guard limit flowTable T requests countPositive positive eta buying rental row rowBound horizon reference grid

end BuyAtBulkTight.Solver.ExecutableSequentialSelection

#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSelection.uniform_words
#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSelection.instructionBound_explicit
#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSelection.returned_storage
#print axioms BuyAtBulkTight.Solver.ExecutableSequentialSelection.program_approximation_meetsContract
