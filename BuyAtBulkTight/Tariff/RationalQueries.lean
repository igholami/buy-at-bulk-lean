import BuyAtBulkTight.Tariff.SortedDemands
import BuyAtBulkTight.Tariff.RationalAllocation

/-! Every canonical tariff query is rational for rational demands. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff
open scoped BigOperators

def IsRational (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

namespace IsRational
theorem of_rat (q : ℚ) : IsRational (q : ℝ) := ⟨q,rfl⟩
theorem zero : IsRational (0 : ℝ) := ⟨0,by simp⟩
theorem one : IsRational (1 : ℝ) := ⟨1,by simp⟩
theorem natCast (n : ℕ) : IsRational (n : ℝ) := ⟨n,by simp⟩
theorem add {x y : ℝ} (hx : IsRational x) (hy : IsRational y) : IsRational (x+y) := by
  rcases hx with ⟨a,rfl⟩; rcases hy with ⟨b,rfl⟩
  exact ⟨a+b,by simp⟩
theorem sub {x y : ℝ} (hx : IsRational x) (hy : IsRational y) : IsRational (x-y) := by
  rcases hx with ⟨a,rfl⟩; rcases hy with ⟨b,rfl⟩
  exact ⟨a-b,by simp⟩
theorem mul {x y : ℝ} (hx : IsRational x) (hy : IsRational y) : IsRational (x*y) := by
  rcases hx with ⟨a,rfl⟩; rcases hy with ⟨b,rfl⟩
  exact ⟨a*b,by simp⟩
theorem div {x y : ℝ} (hx : IsRational x) (hy : IsRational y) : IsRational (x/y) := by
  rcases hx with ⟨a,rfl⟩; rcases hy with ⟨b,rfl⟩
  exact ⟨a/b,by simp⟩
theorem max {x y : ℝ} (hx : IsRational x) (hy : IsRational y) : IsRational (max x y) := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]
theorem sum {J : Type*} (S : Finset J) (f : J → ℝ) (hf : ∀ j ∈ S, IsRational (f j)) :
    IsRational (∑ j ∈ S, f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))
end IsRational

namespace OrderedDemands
variable {h : ℕ} (d : OrderedDemands h) (rational : ∀ i < h, IsRational (d.value i))

include rational in
theorem prefix_rational {k : ℕ} (hk : k ≤ h) : IsRational (demandPrefix d.value k) :=
  IsRational.sum (Finset.range k) d.value (fun i hi => rational i ((Finset.mem_range.mp hi).trans_le hk))

include rational in
theorem queryPoint_rational (c : ℕ) (p : Fin h × Fin (c+1)) : IsRational (d.queryPoint c p) := by
  have low : IsRational (d.lower p.1.val) :=
    (rational p.1.val p.1.isLt).max (d.prefix_rational rational p.1.isLt.le)
  have up : IsRational (d.upper p.1.val) :=
    d.prefix_rational rational (Nat.succ_le_of_lt p.1.isLt)
  exact low.add (((up.sub low).mul (IsRational.natCast p.2.val)).div (IsRational.natCast c))

include rational in
theorem querySet_rational {c : ℕ} {t : ℝ} (ht : t ∈ d.querySet c) : IsRational t := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
  exact d.queryPoint_rational rational c p
end OrderedDemands

theorem orderedDemands_rational {h : ℕ} (demand : Fin h → ℚ)
    (hd : ∀ i, (0 : ℝ) < (demand i : ℝ)) :
    ∀ j < h, IsRational ((orderedDemands (fun i => (demand i : ℝ)) hd).value j) := by
  intro j hj
  rw [orderedDemands.value_at (fun i => (demand i : ℝ)) hd ⟨j,hj⟩]
  exact IsRational.of_rat _

def RationalValueOracle (D : ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ D → IsRational (C (q : ℝ))

theorem RationalValueOracle.at {D : ℝ} {C : ℝ → ℝ} (oracle : RationalValueOracle D C)
    {t : ℝ} (rational : IsRational t) (ht : 0 ≤ t) (htD : t ≤ D) : IsRational (C t) := by
  rcases rational with ⟨q,rfl⟩
  exact oracle q ht htD

end BuyAtBulkTight.Tariff
