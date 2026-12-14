import BuyAtBulkTight.Solver.ExecutableSequentialSweepsUniform

set_option autoImplicit false

/-! The exact integer objective read from a saved actual flow table.
Maxima and weighted sums suffice; no path list is constructed. -/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableCandidateCost

open WordRAM MinCostFlow.Scaling.Machine Sequential ExecutableSequential ExecutableSequentialLoop

local instance candidateDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance candidateDecidableRel {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj := Classical.decRel _

variable {n h : ℕ} (family : Family n h) (c : Parameters)
  (solver : ExecutableMinCostFlow.Solver) (coins : ℕ → Bool)
local instance candidatePaths : ∀ i, Nonempty ((family.graphs i).Path (family.source i) (family.target i)) :=
  fun i => ⟨family.paths i⟩

def units (table : ℕ) (mem : ℕ → ℕ) (i : Fin h) (v : Fin n) : ℕ :=
  mem (mem (table + i.val) + 2 * v.val) + mem (mem (table + i.val) + (2 * v.val + 1))

def maximumUnits (table : ℕ) (mem : ℕ → ℕ) (v : Fin n) : ℕ :=
  Finset.univ.sup (fun i : Fin h => units table mem i v)

def objective (table : ℕ) (mem : ℕ → ℕ) : ℕ :=
  (∑ v : Fin n, (family.buying v).toNat * maximumUnits (h := h) table mem v) +
    ∑ i : Fin h, ∑ v : Fin n, (family.rental i v).toNat * units table mem i v

theorem units_cast {x : GridOpening (Fin n) c} {lower upper table : ℕ} {mem : ℕ → ℕ}
    (stored : Snapshot family c solver coins x lower upper table mem)
    (initial : ∀ i, UnitFlow ((family.graphs i).Path (family.source i) (family.target i)))
    (i : Fin h) (v : Fin n) :
    (units table mem i v : ℝ) = (c.denominator : ℝ) * family.system.load i
      ((family.system.recordedPrefix c (family.oracle c.denominator c.positive solver coins) x initial h).flows i) v := by
  simpa only [units, Nat.cast_add] using stored.load family c solver coins initial i v

theorem units_le {x : GridOpening (Fin n) c} {lower upper table : ℕ} {mem : ℕ → ℕ}
    (stored : Snapshot family c solver coins x lower upper table mem)
    (initial : ∀ i, UnitFlow ((family.graphs i).Path (family.source i) (family.target i)))
    (i : Fin h) (v : Fin n) : units table mem i v ≤ c.denominator := by
  have loadBound := family.system.load_le_one i
    ((family.system.recordedPrefix c (family.oracle c.denominator c.positive solver coins) x initial h).flows i) v
  have bound := (units_cast family c solver coins stored initial i v).trans_le
    (mul_le_mul_of_nonneg_left loadBound (Nat.cast_nonneg c.denominator))
  rw [mul_one] at bound
  exact_mod_cast bound

theorem maximum_cast (requests : 0 < h) {x : GridOpening (Fin n) c} {lower upper table : ℕ} {mem : ℕ → ℕ}
    (stored : Snapshot family c solver coins x lower upper table mem)
    (initial : ∀ i, UnitFlow ((family.graphs i).Path (family.source i) (family.target i))) (v : Fin n) :
    (maximumUnits (h := h) table mem v : ℝ) = (c.denominator : ℝ) *
      (family.system.recordedCandidate c (family.oracle c.denominator c.positive solver coins) requests x initial).opening v := by
  let flow := (family.system.recordedPrefix c (family.oracle c.denominator c.positive solver coins) x initial h).flows
  let candidate := family.system.recordedCandidate c (family.oracle c.denominator c.positive solver coins) requests x initial
  have nonempty : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, requests⟩, Finset.mem_univ _⟩
  apply le_antisymm
  · obtain ⟨i, _, attaining⟩ := Finset.exists_mem_eq_sup Finset.univ nonempty (fun i : Fin h => units table mem i v)
    change ((Finset.univ.sup (fun i : Fin h => units table mem i v) : ℕ) : ℝ) ≤ _
    rw [attaining, units_cast family c solver coins stored initial i v]
    exact mul_le_mul_of_nonneg_left (candidate.capacity i v) (Nat.cast_nonneg _)
  · obtain ⟨i, _, attaining⟩ := Finset.exists_mem_eq_sup' nonempty (fun i => family.system.load i (flow i) v)
    have opening : candidate.opening v = family.system.load i (flow i) v := attaining
    change (c.denominator : ℝ) * candidate.opening v ≤ _
    rw [opening, ← units_cast family c solver coins stored initial i v]
    exact_mod_cast (Finset.le_sup (f := fun i : Fin h => units table mem i v) (Finset.mem_univ i))

/-- The integer objective is precisely the candidate cost multiplied by
the common grid denominator, for the same actual saved arrays. -/
theorem objective_cast (requests : 0 < h) {x : GridOpening (Fin n) c} {lower upper table : ℕ} {mem : ℕ → ℕ}
    (stored : Snapshot family c solver coins x lower upper table mem)
    (initial : ∀ i, UnitFlow ((family.graphs i).Path (family.source i) (family.target i))) :
    (objective family table mem : ℝ) = (c.denominator : ℝ) *
      (family.system.recordedCandidate c (family.oracle c.denominator c.positive solver coins) requests x initial).cost := by
  let candidate := family.system.recordedCandidate c (family.oracle c.denominator c.positive solver coins) requests x initial
  have buyingCast : ∀ v, ((family.buying v).toNat : ℝ) = family.system.buying v := by
    intro v
    change ((family.buying v).toNat : ℝ) = (family.buying v : ℝ)
    exact_mod_cast Int.toNat_of_nonneg (family.buying_nonnegative v)
  have rentalCast : ∀ i v, ((family.rental i v).toNat : ℝ) = family.system.rental i v := by
    intro i v
    change ((family.rental i v).toNat : ℝ) = (family.rental i v : ℝ)
    exact_mod_cast Int.toNat_of_nonneg (family.rental_nonnegative i v)
  simp only [objective, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
  simp_rw [buyingCast, rentalCast, maximum_cast family c solver coins requests stored initial,
    units_cast family c solver coins stored initial]
  change (∑ v, family.system.buying v * ((c.denominator : ℝ) * candidate.opening v)) +
      (∑ i, ∑ v, family.system.rental i v * ((c.denominator : ℝ) * family.system.load i (candidate.flow i) v)) =
    (c.denominator : ℝ) * candidate.cost
  simp only [ResourceSystem.FractionalRouting.cost, ResourceSystem.FractionalRouting.buyingCost,
    ResourceSystem.FractionalRouting.rentalCost, mul_add, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro v _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro v _
    ring

theorem objective_le (B : ℕ) {x : GridOpening (Fin n) c} {lower upper table : ℕ} {mem : ℕ → ℕ}
    (stored : Snapshot family c solver coins x lower upper table mem)
    (initial : ∀ i, UnitFlow ((family.graphs i).Path (family.source i) (family.target i)))
    (buying : ∀ v, (family.buying v).natAbs ≤ B) (rental : ∀ i v, (family.rental i v).natAbs ≤ B) :
    objective family table mem ≤ (n + h * n) * B * c.denominator := by
  have useBound := units_le family c solver coins stored initial
  have maxBound : ∀ v : Fin n, maximumUnits (h := h) table mem v ≤ c.denominator := by
    intro v
    exact Finset.sup_le (fun i _ => useBound i v)
  have buyingBound : (∑ v : Fin n, (family.buying v).toNat * maximumUnits (h := h) table mem v) ≤ n * (B * c.denominator) := by
    calc
      _ ≤ ∑ _v : Fin n, B * c.denominator := Finset.sum_le_sum (fun v _ =>
        Nat.mul_le_mul (by have bound := buying v; omega) (maxBound v))
      _ = _ := by simp
  have rentalBound : (∑ i : Fin h, ∑ v : Fin n, (family.rental i v).toNat * units table mem i v) ≤
      h * (n * (B * c.denominator)) := by
    calc
      _ ≤ ∑ _i : Fin h, ∑ _v : Fin n, B * c.denominator := Finset.sum_le_sum (fun i _ =>
        Finset.sum_le_sum (fun v _ => Nat.mul_le_mul (by have bound := rental i v; omega) (useBound i v)))
      _ = _ := by simp
  calc
    objective family table mem ≤ n * (B * c.denominator) + h * (n * (B * c.denominator)) :=
      Nat.add_le_add buyingBound rentalBound
    _ = _ := by ring

end BuyAtBulkTight.Solver.ExecutableCandidateCost

#print axioms BuyAtBulkTight.Solver.ExecutableCandidateCost.objective_cast
#print axioms BuyAtBulkTight.Solver.ExecutableCandidateCost.objective_le
