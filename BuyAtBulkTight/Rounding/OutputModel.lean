import BuyAtBulkTight.Rounding.FinitePathLP
import BuyAtBulkTight.Rounding.WalkSupport

/-! Output and budget types shared by the rounding and graph transport. -/
noncomputable section
namespace BuyAtBulkTight.Rounding
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type}

structure IntegralOutput (lp : FinitePathLP G (Fin h) P) where
  bought : Finset V
  path : ∀ i, G.Path (lp.source i) (lp.target i)
  supported : ∀ i, WalkSupported bought (path i).val

namespace IntegralOutput
variable {lp : FinitePathLP G (Fin h) P} (out : IntegralOutput lp)
def buying : ℝ := ∑ v ∈ out.bought, lp.buying v
def rental (weight : Fin h → ℝ) : ℝ := ∑ i, weight i * walkCost lp.length (out.path i).val
def objective (weight : Fin h → ℝ) : ℝ := out.buying + out.rental weight
end IntegralOutput

def fractionalRental (lp : FinitePathLP G (Fin h) P) (weight : Fin h → ℝ) : ℝ :=
  ∑ i, weight i * lp.fractionalLength i

theorem fractionalRental_nonneg (lp : FinitePathLP G (Fin h) P)
    (weight : Fin h → ℝ) (hw : ∀ i, 0 ≤ weight i) : 0 ≤ fractionalRental lp weight :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (lp.fractionalLength_nonneg i))

end BuyAtBulkTight.Rounding
