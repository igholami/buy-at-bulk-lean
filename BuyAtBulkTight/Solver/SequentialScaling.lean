import BuyAtBulkTight.Solver.SequentialSolver

set_option autoImplicit false

/-! Upward rounding of costs for the sequential solver, with an explicit
transport of the actual feasible routing back to the original objective.
No optimum or fractional-optimization conclusion is assumed by the scaling
lemmas. The solver composition retains the one-request oracle interface. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators

def roundedCoefficient (Q : ℕ) (L a : ℝ) : ℝ := ⌈(Q : ℝ)*a/L⌉₊

theorem roundedCoefficient_nonneg (Q : ℕ) (L a : ℝ) :
    0 ≤ roundedCoefficient Q L a := by unfold roundedCoefficient; positivity

theorem roundedCoefficient_lower (Q : ℕ) (L a : ℝ) :
    (Q : ℝ)/L*a ≤ roundedCoefficient Q L a := by
  simpa only [roundedCoefficient, div_mul_eq_mul_div] using (Nat.le_ceil ((Q : ℝ)*a/L))

theorem roundedCoefficient_mul_upper (Q : ℕ) {L a z : ℝ}
    (hL : 0 < L) (ha : 0 ≤ a) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    roundedCoefficient Q L a*z ≤ (Q : ℝ)/L*a*z+1 := by
  have hc := (Nat.ceil_lt_add_one (show 0 ≤ (Q : ℝ)*a/L by positivity)).le
  have hm := mul_le_mul_of_nonneg_right hc hz
  dsimp only [roundedCoefficient]
  have he : (Q : ℝ)*a/L = (Q : ℝ)/L*a := by ring
  rw [he] at hm
  nlinarith

theorem roundedCoefficient_bounded (Q h : ℕ) {L a : ℝ}
    (hL : 0 < L) (ha : a ≤ (h : ℝ)*L) :
    roundedCoefficient Q L a ≤ (h : ℝ)*Q := by
  have hm : (Q : ℝ)*a/L ≤ ((h*Q : ℕ) : ℝ) := by
    apply (div_le_iff₀ hL).mpr
    have hb := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
    push_cast
    nlinarith
  have hc : ⌈(Q : ℝ)*a/L⌉₊ ≤ h*Q := Nat.ceil_le.mpr hm
  unfold roundedCoefficient
  exact_mod_cast hc

variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
namespace ResourceSystem
variable (S : ResourceSystem R h P)

def rounded (Q : ℕ) (L : ℝ) : ResourceSystem R h P where
  uses := S.uses
  buying := roundedCoefficient Q L ∘ S.buying
  rental := fun i v => roundedCoefficient Q L (S.rental i v)
  buying_nonneg := fun v => roundedCoefficient_nonneg Q L (S.buying v)
  rental_nonneg := fun i v => roundedCoefficient_nonneg Q L (S.rental i v)

@[simp] theorem rounded_load (Q : ℕ) (L : ℝ) (i : Fin h)
    (f : UnitFlow (P i)) (v : R) :
    (S.rounded Q L).load i f v = S.load i f v := rfl

def toRounded (Q : ℕ) (L : ℝ) (f : S.FractionalRouting) :
    (S.rounded Q L).FractionalRouting where
  flow := f.flow
  opening := f.opening
  opening_nonneg := f.opening_nonneg
  opening_le_one := f.opening_le_one
  capacity := f.capacity

def fromRounded (Q : ℕ) (L : ℝ) (f : (S.rounded Q L).FractionalRouting) :
    S.FractionalRouting where
  flow := f.flow
  opening := f.opening
  opening_nonneg := f.opening_nonneg
  opening_le_one := f.opening_le_one
  capacity := f.capacity

theorem toRounded_cost_lower (Q : ℕ) (L : ℝ) (f : S.FractionalRouting) :
    (Q : ℝ)/L*f.cost ≤ (S.toRounded Q L f).cost := by
  change (Q : ℝ)/L*((∑ v, S.buying v*f.opening v)+
    ∑ i, ∑ v, S.rental i v*S.load i (f.flow i) v) ≤
    (∑ v, roundedCoefficient Q L (S.buying v)*f.opening v)+
    ∑ i, ∑ v, roundedCoefficient Q L (S.rental i v)*S.load i (f.flow i) v
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro v _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (roundedCoefficient_lower Q L (S.buying v)) (f.opening_nonneg v)
  · apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (roundedCoefficient_lower Q L (S.rental i v)) (S.load_nonneg i (f.flow i) v)

theorem toRounded_cost_upper (Q : ℕ) {L : ℝ} (hL : 0 < L)
    (f : S.FractionalRouting) :
    (S.toRounded Q L f).cost ≤ (Q : ℝ)/L*f.cost+
      (Fintype.card R : ℝ)+(h : ℝ)*Fintype.card R := by
  have hb : (S.toRounded Q L f).buyingCost ≤
      (Q : ℝ)/L*f.buyingCost+(Fintype.card R : ℝ) := by
    calc
      _ ≤ ∑ v, ((Q : ℝ)/L*S.buying v*f.opening v+1) := by
        exact Finset.sum_le_sum fun v _ => roundedCoefficient_mul_upper Q hL
          (S.buying_nonneg v) (f.opening_nonneg v) (f.opening_le_one v)
      _ = _ := by simp [FractionalRouting.buyingCost, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
  have hc : (S.toRounded Q L f).rentalCost ≤
      (Q : ℝ)/L*f.rentalCost+(h : ℝ)*Fintype.card R := by
    calc
      _ ≤ ∑ i : Fin h, ∑ v, ((Q : ℝ)/L*S.rental i v*S.load i (f.flow i) v+1) := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum fun v _ => roundedCoefficient_mul_upper Q hL
          (S.rental_nonneg i v) (S.load_nonneg i (f.flow i) v)
          (S.load_le_one i (f.flow i) v)
      _ = _ := by simp [FractionalRouting.rentalCost, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
  unfold FractionalRouting.cost
  nlinarith

theorem fromRounded_cost_lower (Q : ℕ) (L : ℝ)
    (f : (S.rounded Q L).FractionalRouting) :
    (Q : ℝ)/L*(S.fromRounded Q L f).cost ≤ f.cost :=
  S.toRounded_cost_lower Q L (S.fromRounded Q L f)

theorem fromRounded_cost_le (Q : ℕ) (hQ : 0 < Q) {L : ℝ} (hL : 0 < L)
    (f : (S.rounded Q L).FractionalRouting) :
    (S.fromRounded Q L f).cost ≤ L/(Q : ℝ)*f.cost := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hl := S.fromRounded_cost_lower Q L f
  have ht : (S.fromRounded Q L f).cost ≤ f.cost/((Q : ℝ)/L) :=
    (le_div_iff₀ (div_pos hq hL)).mpr (by simpa only [mul_comm] using hl)
  calc
    _ ≤ f.cost/((Q : ℝ)/L) := ht
    _ = _ := by field_simp [hq.ne', hL.ne']

theorem rounded_buying_bounded (Q : ℕ) {L : ℝ} (hL : 0 < L)
    (hb : ∀ v, S.buying v ≤ (h : ℝ)*L) :
    ∀ v, (S.rounded Q L).buying v ≤ (h : ℝ)*Q :=
  fun v => roundedCoefficient_bounded Q h hL (hb v)

theorem rounded_rental_bounded (Q : ℕ) {L : ℝ} (hL : 0 < L)
    (hc : ∀ i v, S.rental i v ≤ (h : ℝ)*L) :
    ∀ i v, (S.rounded Q L).rental i v ≤ (h : ℝ)*Q :=
  fun i v => roundedCoefficient_bounded Q h hL (hc i v)

end ResourceSystem

def costScale (r h K : ℕ) : ℕ := 2*r*h*K

theorem costScale_pos {r h K : ℕ} (hr : 0 < r) (hh : 0 < h) (hK : 0 < K) :
    0 < costScale r h K := by unfold costScale; positivity

def accuracyReciprocal (eps : ℝ) : ℕ := ⌈9/eps⌉₊

theorem accuracyReciprocal_ge {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1) :
    4 ≤ accuracyReciprocal eps := by
  have hc := Nat.le_ceil ((9 : ℝ)/eps)
  have h9 : (9 : ℝ) ≤ 9/eps := (le_div_iff₀ heps).mpr (by linarith)
  have h4 : (4 : ℝ) ≤ (accuracyReciprocal eps : ℝ) := by
    unfold accuracyReciprocal
    linarith
  exact_mod_cast h4

theorem accuracyReciprocal_accuracy {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1) :
    9*((1 : ℝ)/accuracyReciprocal eps) ≤ eps := by
  have hk : (0 : ℝ) < accuracyReciprocal eps := by
    exact_mod_cast (show 0 < accuracyReciprocal eps by have := accuracyReciprocal_ge heps heps1; omega)
  have hc : 9/eps ≤ (accuracyReciprocal eps : ℝ) := Nat.le_ceil _
  have hc' := (div_le_iff₀ heps).mp hc
  have ht : 9/(accuracyReciprocal eps : ℝ) ≤ eps := (div_le_iff₀ hk).mpr (by nlinarith)
  simpa only [mul_one_div] using ht

namespace ResourceSystem
variable (S : ResourceSystem R h P)

theorem toRounded_cost_relative (K : ℕ) (hK : 0 < K) (hh : 0 < h)
    {L : ℝ} (hL : 0 < L) (f : S.FractionalRouting) (lower : L ≤ f.cost) :
    (S.toRounded (costScale (Fintype.card R) h K) L f).cost ≤
      (1+(1 : ℝ)/K)*((costScale (Fintype.card R) h K : ℝ)/L*f.cost) := by
  let Q := costScale (Fintype.card R) h K
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hr : (0 : ℝ) ≤ Fintype.card R := Nat.cast_nonneg _
  have hql : 0 ≤ (Q : ℝ)/L := div_nonneg (Nat.cast_nonneg Q) hL.le
  have hqf : (Q : ℝ) ≤ (Q : ℝ)/L*f.cost := by
    calc
      _ = (Q : ℝ)/L*L := by field_simp [hL.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left lower hql
  have herr : (Fintype.card R : ℝ)+(h : ℝ)*Fintype.card R ≤
      ((1 : ℝ)/K)*((Q : ℝ)/L*f.cost) := by
    calc
      _ ≤ 2*(Fintype.card R : ℝ)*h := by nlinarith
      _ = ((1 : ℝ)/K)*(Q : ℝ) := by
        dsimp only [Q, costScale]
        push_cast
        field_simp [hk.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hqf (by positivity)
  have hu := S.toRounded_cost_upper Q hL f
  change (S.toRounded Q L f).cost ≤ _
  nlinarith

/-- The scaled sequential run, returned as a feasible original routing. The
reference comparator does not occur in this definition. -/
def solveRounded (K : ℕ) (hr : 0 < Fintype.card R) (hh : 0 < h) (hK : 4 ≤ K)
    (L : ℝ) (oracle : (S.rounded (costScale (Fintype.card R) h K) L).ExcessOracle
      (denominator (Fintype.card R) h K)) : S.FractionalRouting :=
  S.fromRounded (costScale (Fintype.card R) h K) L
    ((S.rounded (costScale (Fintype.card R) h K) L).solve K hr hh hK oracle)

theorem solveRounded_approximation (K : ℕ) (hr : 0 < Fintype.card R) (hh : 0 < h)
    (hK : 4 ≤ K) {L eps : ℝ} (hL : 0 < L) (heps : 9*((1 : ℝ)/K) ≤ eps)
    (hb : ∀ v, S.buying v ≤ (h : ℝ)*L)
    (oracle : (S.rounded (costScale (Fintype.card R) h K) L).ExcessOracle
      (denominator (Fintype.card R) h K))
    (f : S.FractionalRouting) (lower : L ≤ f.cost) :
    (S.solveRounded K hr hh hK L oracle).cost ≤ (1+eps)*f.cost := by
  let Q := costScale (Fintype.card R) h K
  let S' := S.rounded Q L
  have hkN : 0 < K := by omega
  have hk : (0 : ℝ) < K := by exact_mod_cast hkN
  have hk4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hQ : 0 < Q := costScale_pos hr hh hkN
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hscaled : (Q : ℝ) ≤ (S.toRounded Q L f).cost := by
    calc
      _ = (Q : ℝ)/L*L := by field_simp [hL.ne']
      _ ≤ (Q : ℝ)/L*f.cost := mul_le_mul_of_nonneg_left lower (by positivity)
      _ ≤ _ := S.toRounded_cost_lower Q L f
  have hrun := S'.solve_approximation K hr hh hK oracle (Q : ℝ) hq.le
    (S.rounded_buying_bounded Q hL hb) (S.toRounded Q L f) hscaled
  have hround := S.toRounded_cost_relative K hkN hh hL f lower
  have hrecover := S.fromRounded_cost_le Q hQ hL (S'.solve K hr hh hK oracle)
  have hquarter : (1 : ℝ)/K ≤ 1/4 :=
    (div_le_div_iff₀ hk (by norm_num)).mpr (by linarith)
  have hloss := scaling_loss_le (show 0 ≤ (1 : ℝ)/K by positivity) hquarter heps
  have hcost : 0 ≤ f.cost := add_nonneg f.buying_nonneg f.rental_nonneg
  calc
    _ ≤ L/(Q : ℝ)*(S'.solve K hr hh hK oracle).cost := hrecover
    _ ≤ L/(Q : ℝ)*((1+6*((1 : ℝ)/K))*(S.toRounded Q L f).cost) :=
      mul_le_mul_of_nonneg_left hrun (by positivity)
    _ ≤ L/(Q : ℝ)*((1+6*((1 : ℝ)/K))*
        ((1+(1 : ℝ)/K)*((Q : ℝ)/L*f.cost))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hround (by positivity)
    _ = ((1+6*((1 : ℝ)/K))*(1+(1 : ℝ)/K))*f.cost := by
      field_simp [hq.ne', hL.ne', hk.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hloss hcost

theorem accuracyReciprocal_solveRounded {eps L : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hr : 0 < Fintype.card R) (hh : 0 < h) (hL : 0 < L)
    (hb : ∀ v, S.buying v ≤ (h : ℝ)*L)
    (oracle : (S.rounded (costScale (Fintype.card R) h (accuracyReciprocal eps)) L).ExcessOracle
      (denominator (Fintype.card R) h (accuracyReciprocal eps)))
    (f : S.FractionalRouting) (lower : L ≤ f.cost) :
    (S.solveRounded (accuracyReciprocal eps) hr hh (accuracyReciprocal_ge heps heps1)
      L oracle).cost ≤ (1+eps)*f.cost :=
  S.solveRounded_approximation _ hr hh (accuracyReciprocal_ge heps heps1) hL
    (accuracyReciprocal_accuracy heps heps1) hb oracle f lower

end ResourceSystem
end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.toRounded_cost_upper
#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.solveRounded_approximation
#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.accuracyReciprocal_solveRounded
