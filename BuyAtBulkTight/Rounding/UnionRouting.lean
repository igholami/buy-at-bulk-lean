import BuyAtBulkTight.Rounding.LiftingNetwork

/-! Purchasing two spanners once and choosing the shorter rounded label. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open SimpleGraph BuyAtBulkTight.Spanner TreeFamily
open scoped BigOperators
variable {V C : Type} {G : SimpleGraph V} [Fintype C]
    {representative : C → V} {price allowance : C → ℝ}
    {buying length : V → ℝ} {base : ℝ} {count : ℕ}
    (data : Fin count → RequestCenterData G C representative price allowance buying length base)
    (rounded firstAlternative : Fin count → ℝ)

def unionRouting
    (R : (roundedRequestFamily data rounded).RequestRouting (requestLeft data) (requestRight data))
    (R' : (roundedRequestFamily data firstAlternative).RequestRouting (requestLeft data) (requestRight data)) :
    (roundedRequestFamily data rounded).RequestRouting (requestLeft data) (requestRight data) where
  selected := R.selected ∪ R'.selected
  route t := if rounded t ≤ firstAlternative t then R.route t else R'.route t
  supported t := by
    classical
    intro e he
    change e ∈ (if rounded t ≤ firstAlternative t then R.route t else R'.route t).used at he
    by_cases ht : rounded t ≤ firstAlternative t
    · erw [ite_eq_left ht] at he
      exact Finset.mem_union_left _ (R.supported t e he)
    · erw [ite_eq_right ht] at he
      exact Finset.mem_union_right _ (R'.supported t e he)

theorem unionRouting_buying
    (R : (roundedRequestFamily data rounded).RequestRouting (requestLeft data) (requestRight data))
    (R' : (roundedRequestFamily data firstAlternative).RequestRouting (requestLeft data) (requestRight data)) :
    (unionRouting data rounded firstAlternative R R').buying price ≤ R.buying price + R'.buying price :=
  union_price_le ((roundedRequestFamily data rounded).bottleneck price)
    (fun _ => walkBottleneck_nonneg _ _) R.selected R'.selected

theorem unionRouting_length
    (linkLength : (roundedRequestFamily data rounded).Link → ℝ) (gamma : ℝ)
    (certificate : (roundedRequestFamily data rounded).PathSpannerCertificate
      price allowance linkLength gamma (requestLeft data) (requestRight data))
    (certificate' : (roundedRequestFamily data firstAlternative).PathSpannerCertificate
      price allowance linkLength gamma (requestLeft data) (requestRight data)) (t : Fin count) :
    (unionRouting data rounded firstAlternative certificate.toRequestRouting certificate'.toRequestRouting).augmentedLength
      linkLength allowance t ≤
        pathStretch gamma (Fintype.card C) * min (rounded t) (firstAlternative t) := by
  classical
  by_cases ht : rounded t ≤ firstAlternative t
  · rw [min_eq_left ht]
    change SelectedLinkWalk.cost linkLength
        (if rounded t ≤ firstAlternative t then certificate.route t else certificate'.route t) + _ + _ ≤ _
    erw [ite_eq_left ht]
    exact certificate.length_bound t
  · rw [min_eq_right (le_of_not_ge ht)]
    change SelectedLinkWalk.cost linkLength
        (if rounded t ≤ firstAlternative t then certificate.route t else certificate'.route t) + _ + _ ≤ _
    erw [ite_eq_right ht]
    exact certificate'.length_bound t

end BuyAtBulkTight.Rounding
