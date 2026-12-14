import BuyAtBulkTight.Solver.BottleneckScale
import BuyAtBulkTight.Solver.SequentialRoutingGrid
import BuyAtBulkTight.Solver.SequentialSupportTransport

/-! Exact denominators and single-path support for the zero-bottleneck output. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.ResourceSystem
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
  (S : ResourceSystem R h P)

theorem bottleneckRouting_onGrid (M : ℕ) (hM : 0 < M) (hh : 0 < h) :
    FractionalRouting.OnGrid S M (S.bottleneckRouting hh) := by
  classical
  apply S.candidate_onGrid
  intro i p
  change Sequential.OnGrid M (if p = S.bottleneckPath i then 1 else 0)
  split_ifs
  · exact ⟨M, (div_self (by exact_mod_cast hM.ne' : (M : ℝ) ≠ 0)).symm⟩
  · exact ⟨0, by simp⟩

theorem bottleneckRouting_support (hh : 0 < h) (i : Fin h) :
    ((S.bottleneckRouting hh).flow i).positiveSupport.card = 1 :=
  UnitFlow.dirac_support_card _

end BuyAtBulkTight.Solver.Sequential.ResourceSystem
