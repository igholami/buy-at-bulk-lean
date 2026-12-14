import BuyAtBulkTight.Solver.SequentialSolver
import BuyAtBulkTight.Solver.SequentialReindex
import BuyAtBulkTight.Solver.SequentialScaling
import BuyAtBulkTight.Solver.SequentialRestriction
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false
/-! Common-denominator preservation through the actual selected candidate. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem onGrid_sum {A : Type} [Fintype A] (M : ℕ) (f : A → ℝ)
    (hf : ∀ a, OnGrid M (f a)) : OnGrid M (∑ a, f a) := by
  choose k hk using hf
  refine ⟨∑ a, k a,?_⟩
  simp only [hk,← Finset.sum_div,Nat.cast_sum]

theorem onGrid_rational {M : ℕ} {x : ℝ} (hx : OnGrid M x) : ∃ q : ℚ, x = q := by
  obtain ⟨k,hk⟩ := hx
  exact ⟨(k : ℚ)/M,by simpa only [Rat.cast_div,Rat.cast_natCast] using hk⟩

variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
namespace ResourceSystem
variable (S : ResourceSystem R h P)

def ExcessOracle.GridValued (M : ℕ) (oracle : S.ExcessOracle M) : Prop :=
  ∀ i x grid bounds p, OnGrid M ((oracle.solve i x grid bounds).flow.mass p)

def FractionalRouting.OnGrid (M : ℕ) (f : S.FractionalRouting) : Prop :=
  (∀ i p, Sequential.OnGrid M ((f.flow i).mass p)) ∧
    ∀ v, Sequential.OnGrid M (f.opening v)

theorem load_onGrid (M : ℕ) (i : Fin h) (f : UnitFlow (P i))
    (grid : ∀ p, Sequential.OnGrid M (f.mass p)) (v : R) :
    Sequential.OnGrid M (S.load i f v) := by
  apply onGrid_sum
  intro p
  split_ifs
  · exact grid p
  · exact ⟨0,by simp⟩

theorem candidate_onGrid (M : ℕ) (hh : 0 < h) (flow : ∀ i, UnitFlow (P i))
    (grid : ∀ i p, Sequential.OnGrid M ((flow i).mass p)) :
    FractionalRouting.OnGrid S M (S.candidate hh flow) := by
  refine ⟨grid,?_⟩
  intro v
  have hn : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0,hh⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' hn (fun i => S.load i (flow i) v)
  change Sequential.OnGrid M (Finset.univ.sup' hn (fun i => S.load i (flow i) v))
  rw [hi]
  exact S.load_onGrid M i (flow i) (grid i) v

theorem solve_onGrid (K : ℕ) (hr : 0 < Fintype.card R) (hh : 0 < h) (hK : 4 ≤ K)
    (oracle : S.ExcessOracle (denominator (Fintype.card R) h K))
    (grid : oracle.GridValued S (denominator (Fintype.card R) h K)) :
    FractionalRouting.OnGrid S (denominator (Fintype.card R) h K)
      (S.solve K hr hh hK oracle) := by
  rw [S.solve_eq_bestCandidate]
  apply S.candidate_onGrid _ hh
  intro i p
  exact grid i _ _ _ p

theorem reindexOracle_grid {Q : Fin h → Type} [∀ i, Fintype (Q i)]
    [∀ i, Nonempty (Q i)] (e : ∀ i, Q i ≃ P i) (M : ℕ) (oracle : S.ExcessOracle M)
    (grid : oracle.GridValued S M) :
    (S.reindexOracle e M oracle).GridValued (S.reindex e) M := by
  intro i x hx hb q
  exact grid i x hx hb (e i q)

theorem fromRounded_onGrid (Q M : ℕ) (L : ℝ)
    (f : (S.rounded Q L).FractionalRouting)
    (grid : FractionalRouting.OnGrid (S.rounded Q L) M f) :
    FractionalRouting.OnGrid S M (S.fromRounded Q L f) := grid

theorem fromRestricted_onGrid (B : ℝ) (M : ℕ)
    (f : (S.restrictedSystem B).FractionalRouting)
    (grid : FractionalRouting.OnGrid (S.restrictedSystem B) M f) :
    FractionalRouting.OnGrid S M (S.fromRestricted B f) := by
  refine ⟨?_,?_⟩
  · intro i p
    change Sequential.OnGrid M (if hp : S.Admissible B i p then (f.flow i).mass ⟨p,hp⟩ else 0)
    split
    · exact grid.1 i _
    · exact ⟨0,by simp⟩
  · intro v
    change Sequential.OnGrid M (if S.buying v ≤ B then f.opening v else 0)
    split
    · exact grid.2 v
    · exact ⟨0,by simp⟩

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.solve_onGrid
