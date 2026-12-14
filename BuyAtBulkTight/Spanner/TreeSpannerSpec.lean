import BuyAtBulkTight.Spanner.TreeFamily
import BuyAtBulkTight.Spanner.WeightedLinkWalk
import Mathlib.NumberTheory.Real.GoldenRatio

set_option autoImplicit false

/-!
# Output types for the full spanner construction

These are specifications, not assumed existence theorems. Concrete
construction modules must produce the selected links and supported walks.
All length conclusions include both endpoint allowances.
-/

namespace BuyAtBulkTight.Spanner
open scoped BigOperators
namespace TreeFamily
variable {C : Type} (F : TreeFamily C)

def pointLinks : LinkSystem C F.Link where
  left := F.source
  right := F.target

def projectedLinks {K : Type} (cluster : C → K) : LinkSystem K F.Link where
  left := cluster ∘ F.source
  right := cluster ∘ F.target

structure RequestRouting (left right : (t : Fin F.count) → Fin (F.occCount t)) where
  selected : Finset F.Link
  route : ∀ t, SelectedLinkWalk F.pointLinks (F.occurrence t (left t)) (F.occurrence t (right t))
  supported : ∀ t, (route t).UsesOnly selected

namespace RequestRouting
variable {F} {left right : (t : Fin F.count) → Fin (F.occCount t)}

noncomputable def buying (R : F.RequestRouting left right) (price : C → ℝ) : ℝ :=
  ∑ e ∈ R.selected, F.bottleneck price e

def augmentedLength (R : F.RequestRouting left right) (length : F.Link → ℝ)
    (allowance : C → ℝ) (t : Fin F.count) : ℝ :=
  SelectedLinkWalk.cost length (R.route t) +
    allowance (F.occurrence t (left t)) + allowance (F.occurrence t (right t))

end RequestRouting

noncomputable def pathStretch (gamma : ℝ) (N : ℕ) : ℝ :=
  18 + 16 * (Real.log N / Real.log gamma) + 8 * (Real.log N / Real.log Real.goldenRatio)

noncomputable def weightedPathStretch (gamma : ℝ) (N : ℕ) : ℝ :=
  18 + 16 * (Real.log N / Real.log gamma) +
    8 * (1025/1024 : ℝ) * (Real.log N / Real.log 2)

structure PathSpannerCertificate [Fintype C]
    (price allowance : C → ℝ) (length : F.Link → ℝ) (gamma : ℝ)
    (left right : (t : Fin F.count) → Fin (F.occCount t)) extends F.RequestRouting left right where
  buying_bound : toRequestRouting.buying price ≤ (1+2*gamma) * ∑ c, price c
  length_bound : ∀ t, toRequestRouting.augmentedLength length allowance t ≤
    pathStretch gamma (Fintype.card C) * F.label t

structure WeightedPathSpannerCertificate [Fintype C]
    (price allowance : C → ℝ) (length : F.Link → ℝ) (gamma : ℝ)
    (left right : (t : Fin F.count) → Fin (F.occCount t)) (weight : Fin F.count → ℝ)
    extends F.RequestRouting left right where
  buying_bound : toRequestRouting.buying price ≤ (1+2*gamma) * ∑ c, price c
  length_bound : (∑ t, weight t * toRequestRouting.augmentedLength length allowance t) ≤
    ∑ t, weight t * (weightedPathStretch gamma (Fintype.card C) * F.label t)
  zero_length : ∀ t, F.label t = 0 → toRequestRouting.augmentedLength length allowance t ≤ 0

end TreeFamily
end BuyAtBulkTight.Spanner
