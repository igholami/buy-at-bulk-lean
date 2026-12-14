import BuyAtBulkTight.Solver.ThresholdInventory

set_option autoImplicit false

/-! Restoring original prices on the actual averaged retained paths. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Threshold
open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}
variable (lp : FinitePathLP G (Fin h) P) (threshold : ℝ) (connected : Connected lp threshold)
  (demand : Fin h → ℝ) (eta : ℝ)

theorem sample_cheap (t : ℕ) (i : Fin h) (v : V)
    (hv : v ∈ (CombinatorialRun.sample (seed lp threshold connected) demand eta t i).val.support) :
    lp.buying v ≤ threshold := by
  obtain ⟨p, hp, hpath⟩ := CombinatorialRun.sample_available (seed lp threshold connected) demand eta t i
  rw [hpath] at hv
  exact ((mem_retainedPaths lp threshold i p).mp hp).2 v hv

theorem average_opening_zero (T : ℕ) (hT : 0 < T) (v : V) (hv : threshold < lp.buying v) :
    (CombinatorialRun.averaged (seed lp threshold connected) demand eta T hT).opening v = 0 := by
  have hcount : ∀ i, AveragePaths.count (seed lp threshold connected)
      (CombinatorialRun.sample (seed lp threshold connected) demand eta) T i v = 0 := by
    intro i
    apply Finset.sum_eq_zero
    intro t _
    have hnot : v ∉ (CombinatorialRun.sample (seed lp threshold connected) demand eta t i).val.support :=
      fun hin => not_lt_of_ge (sample_cheap lp threshold connected demand eta t i v hin) hv
    simp [hnot]
  change (AveragePaths.maxCount (seed lp threshold connected)
    (CombinatorialRun.sample (seed lp threshold connected) demand eta) T v : ℝ) / (T : ℝ) = 0
  simp [AveragePaths.maxCount, hcount]

def output (T : ℕ) (hT : 0 < T) : FinitePathLP G (Fin h) (fun _ => Fin T) :=
  { CombinatorialRun.averaged (seed lp threshold connected) demand eta T hT with
    buying := lp.buying
    buying_nonneg := lp.buying_nonneg
    source_buying := lp.source_buying
    target_buying := lp.target_buying }

@[simp] theorem output_source (T : ℕ) (hT : 0 < T) :
    (output lp threshold connected demand eta T hT).source = lp.source := rfl

@[simp] theorem output_target (T : ℕ) (hT : 0 < T) :
    (output lp threshold connected demand eta T hT).target = lp.target := rfl

@[simp] theorem output_buying (T : ℕ) (hT : 0 < T) :
    (output lp threshold connected demand eta T hT).buying = lp.buying := rfl

@[simp] theorem output_length (T : ℕ) (hT : 0 < T) :
    (output lp threshold connected demand eta T hT).length = lp.length := rfl

theorem output_opening_zero (T : ℕ) (hT : 0 < T) (v : V) (hv : threshold < lp.buying v) :
    (output lp threshold connected demand eta T hT).opening v = 0 :=
  average_opening_zero lp threshold connected demand eta T hT v hv

theorem output_path_retained (T : ℕ) (hT : 0 < T) (i : Fin h) (t : Fin T) :
    ∃ p ∈ retainedPaths lp threshold i,
      (output lp threshold connected demand eta T hT).path i t = lp.path i p :=
  CombinatorialRun.sample_available (seed lp threshold connected) demand eta t i

/-- Zeroing prices during the test changes no output cost: no expensive
resource has positive opening in the actual returned path mixture. -/
theorem output_objective (T : ℕ) (hT : 0 < T) :
    Deletion.objective (output lp threshold connected demand eta T hT) demand =
      Deletion.objective (CombinatorialRun.averaged (seed lp threshold connected) demand eta T hT) demand := by
  change (∑ v, lp.buying v *
      (CombinatorialRun.averaged (seed lp threshold connected) demand eta T hT).opening v) +
      fractionalRental (CombinatorialRun.averaged (seed lp threshold connected) demand eta T hT) demand =
    (∑ v, retainedPrice lp threshold v *
      (CombinatorialRun.averaged (seed lp threshold connected) demand eta T hT).opening v) +
      fractionalRental (CombinatorialRun.averaged (seed lp threshold connected) demand eta T hT) demand
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  unfold retainedPrice
  by_cases hv : v ∈ Deletion.expensiveResources lp threshold
  · rw [if_pos hv, average_opening_zero lp threshold connected demand eta T hT v
      ((Deletion.mem_expensiveResources lp threshold v).mp hv)]
    simp
  · rw [if_neg hv]

end BuyAtBulkTight.Solver.Threshold
