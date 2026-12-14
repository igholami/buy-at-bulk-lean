import BuyAtBulkTight.Spanner.TreeSpannerSpec

set_option autoImplicit false

/-!
# Concrete routing specification for the buying--length tradeoff

This type contains selected links and actual supported walks. Its
existence is supplied by the multi-survivor construction, not assumed
as an axiom. Radius and buying cap are deliberately separate.
-/

namespace BuyAtBulkTight.Spanner.TreeFamily
open scoped BigOperators
variable {C : Type} (F : TreeFamily C)

noncomputable def tradeoffStretch (g : ℝ) (N : ℕ) : ℝ :=
  22 + 40 * (Real.log N / Real.log g)

structure TradeoffSpannerCertificate [Fintype C]
    (price allowance : C → ℝ) (length : F.Link → ℝ) (g : ℝ)
    (left right : (t : Fin F.count) → Fin (F.occCount t))
    extends F.RequestRouting left right where
  buying_bound : toRequestRouting.buying price ≤ (1 + 2 * g ^ 3) * ∑ c, price c
  length_bound : ∀ t, toRequestRouting.augmentedLength length allowance t ≤
    tradeoffStretch g (Fintype.card C) * F.label t

theorem tradeoffStretch_nonneg (g : ℝ) (N : ℕ) (hg : 1 < g) :
    0 ≤ tradeoffStretch g N := by
  have hlog : 0 ≤ Real.log (N : ℝ) := by
    by_cases hN : N = 0
    · simp only [hN, Nat.cast_zero, Real.log_zero, le_refl]
    · apply Real.log_nonneg
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hglog := (Real.log_pos hg).le
  unfold tradeoffStretch
  positivity

end BuyAtBulkTight.Spanner.TreeFamily
