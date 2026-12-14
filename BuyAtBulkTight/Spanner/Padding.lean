import BuyAtBulkTight.Spanner.Entropy

set_option autoImplicit false

/-!
# Uniform padding for the weighted sweep

Adding `S/(1024n)` to every one of `n` nonnegative initial masses increases
their total by the factor `1025/1024`. It bounds every total-to-initial mass
ratio by `1025n`. These two facts give the weighted entropy bound and the
individual logarithmic hop bound simultaneously.
-/

namespace BuyAtBulkTight.Spanner
open scoped BigOperators

namespace Padding
variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable def paddedMass (weight : ι → ℝ) (i : ι) : ℝ :=
  weight i + Meeting.total weight / (1024 * (Fintype.card ι : ℝ))

theorem card_pos_real : (0 : ℝ) < Fintype.card ι := by
  exact_mod_cast Fintype.card_pos

theorem paddedMass_pos (weight : ι → ℝ) (nonneg : ∀ i, 0 ≤ weight i)
    (total_pos : 0 < Meeting.total weight) (i : ι) : 0 < paddedMass weight i := by
  have denominator : (0 : ℝ) < 1024 * (Fintype.card ι : ℝ) :=
    mul_pos (by norm_num) card_pos_real
  exact add_pos_of_nonneg_of_pos (nonneg i) (div_pos total_pos denominator)

theorem weight_le_paddedMass (weight : ι → ℝ) (total_nonneg : 0 ≤ Meeting.total weight)
    (i : ι) : weight i ≤ paddedMass weight i :=
  le_add_of_nonneg_right (div_nonneg total_nonneg (by positivity))

theorem floor_le_paddedMass (weight : ι → ℝ) (nonneg : ∀ i, 0 ≤ weight i) (i : ι) :
    Meeting.total weight / (1024 * (Fintype.card ι : ℝ)) ≤ paddedMass weight i :=
  le_add_of_nonneg_left (nonneg i)

theorem total_paddedMass (weight : ι → ℝ) :
    Meeting.total (paddedMass weight) = (1025 / 1024 : ℝ) * Meeting.total weight := by
  have cardinal_nonzero : (Fintype.card ι : ℝ) ≠ 0 := card_pos_real.ne'
  simp only [Meeting.total, paddedMass, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [cardinal_nonzero]
  ring

theorem total_to_initial_le (weight : ι → ℝ) (nonneg : ∀ i, 0 ≤ weight i)
    (total_pos : 0 < Meeting.total weight) (i : ι) :
    Meeting.total (paddedMass weight) / paddedMass weight i ≤ 1025 * (Fintype.card ι : ℝ) := by
  apply (div_le_iff₀ (paddedMass_pos weight nonneg total_pos i)).2
  have lower := floor_le_paddedMass weight nonneg i
  have scaled := mul_le_mul_of_nonneg_left lower
    (by positivity : (0 : ℝ) ≤ 1025 * (Fintype.card ι : ℝ))
  calc
    Meeting.total (paddedMass weight) =
        (1025 * (Fintype.card ι : ℝ)) *
          (Meeting.total weight / (1024 * (Fintype.card ι : ℝ))) := by
      rw [total_paddedMass]
      field_simp [card_pos_real.ne']
    _ ≤ _ := scaled

end Padding

namespace MergeTree

theorem padded_positive (T : MergeTree) (weight : T.Leaf → ℝ)
    (nonneg : ∀ leaf, 0 ≤ weight leaf) (total_pos : 0 < Meeting.total weight)
    (padded : ∀ leaf, T.initialMass leaf = Padding.paddedMass weight leaf) : T.Positive := by
  apply positive_of_initialMass_pos T
  intro terminal
  rw [padded]
  exact Padding.paddedMass_pos weight nonneg total_pos terminal

theorem padded_total (T : MergeTree) (weight : T.Leaf → ℝ)
    (padded : ∀ leaf, T.initialMass leaf = Padding.paddedMass weight leaf) :
    T.mass = Meeting.total (Padding.paddedMass weight) := by
  rw [← sum_initialMass]
  simp_rw [padded]
  rfl

/-- Each route keeps a logarithmic origin-change count after padding. -/
theorem padded_originHops_le (T : MergeTree) (weight : T.Leaf → ℝ)
    (nonneg : ∀ leaf, 0 ≤ weight leaf) (total_pos : 0 < Meeting.total weight)
    (padded : ∀ leaf, T.initialMass leaf = Padding.paddedMass weight leaf)
    (terminal : T.Leaf) :
    (T.originHops 2 terminal : ℝ) ≤
      2 * (Real.log (1025 * (Fintype.card T.Leaf : ℝ)) / Real.log 2) := by
  have positive := padded_positive T weight nonneg total_pos padded
  have count := originHops_two_le_log_ratio T positive terminal
  have ratio := Padding.total_to_initial_le weight nonneg total_pos terminal
  have ratio_pos : 0 < T.mass / T.initialMass terminal :=
    div_pos (mass_pos T positive) (initialMass_pos T positive terminal)
  rw [padded_total T weight padded, padded terminal] at count ratio_pos
  have logs := Real.log_le_log ratio_pos ratio
  have log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have divided := div_le_div_of_nonneg_right logs log_two_pos.le
  linarith

/-- The original, unpadded weights incur at most `1025/1024 * S log₂ n`
origin-change links, while the preceding theorem bounds every route. -/
theorem padded_weighted_hop_bound (T : MergeTree) (weight : T.Leaf → ℝ)
    (nonneg : ∀ leaf, 0 ≤ weight leaf) (total_pos : 0 < Meeting.total weight)
    (padded : ∀ leaf, T.initialMass leaf = Padding.paddedMass weight leaf) :
    (∑ leaf : T.Leaf, weight leaf * (T.originHops 2 leaf : ℝ)) ≤
      (1025 / 1024 : ℝ) * Meeting.total weight *
        (Real.log (Fintype.card T.Leaf) / Real.log 2) := by
  have positive := padded_positive T weight nonneg total_pos padded
  have bounded (terminal : T.Leaf) : weight terminal ≤ T.initialMass terminal := by
    rw [padded]
    exact Padding.weight_le_paddedMass weight total_pos.le terminal
  have count := subweights_hop_bound T positive weight bounded
  rw [padded_total T weight padded, Padding.total_paddedMass] at count
  exact count

end MergeTree
end BuyAtBulkTight.Spanner
