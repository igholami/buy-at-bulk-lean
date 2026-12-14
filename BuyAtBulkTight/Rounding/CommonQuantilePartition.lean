import BuyAtBulkTight.Rounding.QuantileAveraging

/-! One finite retention partition works for every request distribution. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open scoped BigOperators
variable {I : Type*} [Fintype I] {P : I → Type*}

structure CommonQuantilePartition (paths : ∀ i, Finset (P i))
    (flow length : ∀ i, P i → ℝ) (a : ℝ) where
  partition : FinitePartition a 1
  no_breakpoint : ∀ i p, p ∈ paths i → ∀ j : Fin partition.count,
    ¬ (partition.left j < strictMass (paths i) (flow i) (length i) (length i p) ∧
      strictMass (paths i) (flow i) (length i) (length i p) < partition.right j)

theorem exists_commonQuantilePartition (paths : ∀ i, Finset (P i))
    (flow length : ∀ i, P i → ℝ) (a : ℝ) (ha : a ≤ 1) :
    Nonempty (CommonQuantilePartition paths flow length a) := by
  classical
  let core : Finset ℝ := Finset.univ.biUnion fun i =>
    (paths i).image (fun p => strictMass (paths i) (flow i) (length i) (length i p))
  let S := (insert a (insert 1 core)).filter (fun x => a ≤ x ∧ x ≤ 1)
  have haS : a ∈ S := by simp [S, ha]
  have h1S : (1 : ℝ) ∈ S := by simp [S, ha]
  obtain ⟨T, hT⟩ := exists_partition_of_finset S haS h1S (fun _ hx => (Finset.mem_filter.mp hx).2)
  refine ⟨⟨T, ?_⟩⟩
  intro i p hp j hbetween
  let z := strictMass (paths i) (flow i) (length i) (length i p)
  have hzcore : z ∈ core := Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  have hzbounds : a ≤ z ∧ z ≤ 1 :=
    ⟨(T.point_bounds j.val j.isLt.le).1.trans hbetween.1.le,
      hbetween.2.le.trans (T.point_bounds (j.val + 1) j.isLt).2⟩
  have hzS : z ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzcore), hzbounds⟩
  obtain ⟨k, hk, heq⟩ := hT z hzS
  apply T.no_point_between j k hk
  simpa only [heq] using hbetween

def commonQuantilePartition (paths : ∀ i, Finset (P i))
    (flow length : ∀ i, P i → ℝ) (a : ℝ) (ha : a ≤ 1) :
    CommonQuantilePartition paths flow length a :=
  Classical.choice (exists_commonQuantilePartition paths flow length a ha)

namespace CommonQuantilePartition
variable {paths : ∀ i, Finset (P i)} {flow length : ∀ i, P i → ℝ} {a : ℝ}
    (Q : CommonQuantilePartition paths flow length a)

theorem weighted_mean (hf : ∀ i p, 0 ≤ flow i p) (hl : ∀ i p, 0 ≤ length i p)
    (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (cutoff : Fin Q.partition.count → I → ℝ)
    (hq : ∀ j i, IsFiniteQuantile (paths i) (flow i) (length i)
      (Q.partition.right j) (cutoff j i)) :
    (∑ j, Q.partition.width j * ∑ i, weight i * cutoff j i) ≤
      ∑ i, weight i * (∑ p ∈ paths i, flow i p * length i p) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  have h := quantile_partition_mean Q.partition (paths i) (flow i) (length i)
    (hf i) (hl i) (fun j => cutoff j i) (fun j => hq j i) (Q.no_breakpoint i)
  have hscaled := mul_le_mul_of_nonneg_left h (hw i)
  convert hscaled using 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [Finset.mul_sum]

end CommonQuantilePartition
end BuyAtBulkTight.Rounding
