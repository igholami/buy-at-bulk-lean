import BuyAtBulkTight.Solver.AveragePaths
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Size

set_option autoImplicit false

/-!
Finite output sizes for a concrete sequence of sampled simple paths. These
are counts of samples and incidences, not a machine-time bound for finding a
shortest path or evaluating an arbitrary finite path inventory.
-/

noncomputable section
namespace BuyAtBulkTight.Solver.OperationCounts
open BuyAtBulkTight.Rounding
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}
variable (lp : FinitePathLP G (Fin h) P)

def sampleList (sample : AveragePaths.Samples lp) (T : ℕ) :
    List (Σ i, G.Path (lp.source i) (lp.target i)) :=
  (Finset.univ : Finset (Fin T × Fin h)).toList.map
    (fun j => ⟨j.2, sample j.1 j.2⟩)

@[simp] theorem sample_count (sample : AveragePaths.Samples lp) (T : ℕ) :
    (sampleList lp sample T).length = T * h := by
  simp [sampleList]

def incidences (sample : AveragePaths.Samples lp) (T : ℕ) :
    Finset (Fin T × Fin h × V) :=
  Finset.univ.filter (fun j => j.2.2 ∈ (sample j.1 j.2.1).val.support)

def incidenceList (sample : AveragePaths.Samples lp) (T : ℕ) :
    List (Fin T × Fin h × V) := (incidences lp sample T).toList

@[simp] theorem mem_incidenceList (sample : AveragePaths.Samples lp) (T : ℕ)
    (t : Fin T) (i : Fin h) (v : V) :
    (t, i, v) ∈ incidenceList lp sample T ↔ v ∈ (sample t i).val.support := by
  simp [incidenceList, incidences]

theorem incidenceList_nodup (sample : AveragePaths.Samples lp) (T : ℕ) :
    (incidenceList lp sample T).Nodup := Finset.nodup_toList _

theorem incidence_count (sample : AveragePaths.Samples lp) (T : ℕ) :
    (incidenceList lp sample T).length ≤ T * h * Fintype.card V := by
  calc
    _ = (incidences lp sample T).card := Finset.length_toList _
    _ ≤ (Finset.univ : Finset (Fin T × Fin h × V)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = _ := by simp [Nat.mul_assoc]

theorem pathSupport_length_le (sample : AveragePaths.Samples lp) (t : ℕ) (i : Fin h) :
    (sample t i).val.support.length ≤ Fintype.card V :=
  (sample t i).property.support_nodup.length_le_card

def totalSupportLength (sample : AveragePaths.Samples lp) (T : ℕ) : ℕ :=
  ∑ t : Fin T, ∑ i : Fin h, (sample t i).val.support.length

theorem totalSupportLength_le (sample : AveragePaths.Samples lp) (T : ℕ) :
    totalSupportLength lp sample T ≤ T * h * Fintype.card V := by
  calc
    _ ≤ ∑ _t : Fin T, ∑ _i : Fin h, Fintype.card V := by
      apply Finset.sum_le_sum
      intro t _
      exact Finset.sum_le_sum fun i _ => pathSupport_length_le lp sample t i
    _ = _ := by simp [Nat.mul_assoc]

theorem usage_numerator_size (sample : AveragePaths.Samples lp) (T : ℕ)
    (i : Fin h) (v : V) :
    (AveragePaths.count lp sample T i v).size ≤ T.size :=
  Nat.size_le_size (AveragePaths.count_le_rounds lp sample T i v)

theorem opening_numerator_size (sample : AveragePaths.Samples lp) (T : ℕ) (v : V) :
    (AveragePaths.maxCount lp sample T v).size ≤ T.size :=
  Nat.size_le_size (AveragePaths.maxCount_le_rounds lp sample T v)

end BuyAtBulkTight.Solver.OperationCounts
