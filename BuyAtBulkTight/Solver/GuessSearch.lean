import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-! Actual binary search retaining a failed lower endpoint and a successful
upper endpoint. The outcome predicate need not be monotone. -/
namespace BuyAtBulkTight.Solver.GuessSearch

structure Bracket where
  lower : ℕ
  upper : ℕ
  queries : ℕ
deriving Repr

def bisect (test : ℕ → Bool) : ℕ → ℕ → ℕ → Bracket
  | 0,lo,hi => ⟨lo,hi,0⟩
  | fuel+1,lo,hi =>
    if hi ≤ lo+1 then ⟨lo,hi,0⟩ else
      let mid := (lo+hi)/2
      let next := if test mid then bisect test fuel lo mid else bisect test fuel mid hi
      ⟨next.lower,next.upper,next.queries+1⟩

theorem bisect_spec (test : ℕ → Bool) (fuel lo hi : ℕ)
    (horder : lo < hi) (hlow : test lo = false) (hhigh : test hi = true)
    (hwidth : hi-lo ≤ 2^fuel) :
    let result := bisect test fuel lo hi
    lo ≤ result.lower ∧ result.lower < result.upper ∧ result.upper ≤ hi ∧
      test result.lower = false ∧ test result.upper = true ∧
      result.upper = result.lower+1 ∧ result.queries ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [pow_zero] at hwidth
    have hadj : hi = lo+1 := by omega
    exact ⟨le_refl _,horder,le_refl _,hlow,hhigh,hadj,le_refl _⟩
  | succ fuel ih =>
    by_cases hadj : hi ≤ lo+1
    · simp only [bisect,ite_eq_left hadj]
      exact ⟨le_refl _,horder,le_refl _,hlow,hhigh,by omega,Nat.zero_le _⟩
    · have hmidlo : lo < (lo+hi)/2 := by omega
      have hmidhi : (lo+hi)/2 < hi := by omega
      have hwleft : (lo+hi)/2-lo ≤ 2^fuel := by
        rw [pow_succ] at hwidth
        omega
      have hwright : hi-(lo+hi)/2 ≤ 2^fuel := by
        rw [pow_succ] at hwidth
        omega
      by_cases hmid : test ((lo+hi)/2) = true
      · have ih' := ih lo ((lo+hi)/2) hmidlo hlow hmid hwleft
        simp only [bisect,ite_eq_right hadj,ite_eq_left hmid]
        exact ⟨ih'.1,ih'.2.1,ih'.2.2.1.trans hmidhi.le,
          ih'.2.2.2.1,ih'.2.2.2.2.1,ih'.2.2.2.2.2.1,Nat.add_le_add_right ih'.2.2.2.2.2.2 1⟩
      · have hmidfalse : test ((lo+hi)/2) = false := Bool.eq_false_of_not_eq_true hmid
        have ih' := ih ((lo+hi)/2) hi hmidhi hmidfalse hhigh hwright
        simp only [bisect,ite_eq_right hadj,ite_eq_right hmid]
        exact ⟨hmidlo.le.trans ih'.1,ih'.2.1,ih'.2.2.1,
          ih'.2.2.2.1,ih'.2.2.2.2.1,ih'.2.2.2.2.2.1,Nat.add_le_add_right ih'.2.2.2.2.2.2 1⟩

def search (test : ℕ → Bool) (upper : ℕ) : Bracket :=
  bisect test (Nat.clog 2 upper) 0 upper

/-- At most ceil(log2 upper) new queries suffice to find adjacent opposite
outcomes, assuming only the two supplied endpoint outcomes. -/
theorem search_spec (test : ℕ → Bool) (upper : ℕ) (hupper : 0 < upper)
    (hzero : test 0 = false) (hgood : test upper = true) :
    let result := search test upper
    result.lower < result.upper ∧ result.upper ≤ upper ∧
      test result.lower = false ∧ test result.upper = true ∧
      result.upper = result.lower+1 ∧ result.queries ≤ Nat.clog 2 upper := by
  have h := bisect_spec test (Nat.clog 2 upper) 0 upper hupper hzero hgood
    (by simpa only [Nat.sub_zero] using Nat.le_pow_clog (by decide : 1<2) upper)
  exact h.2

#print axioms search_spec

end BuyAtBulkTight.Solver.GuessSearch
