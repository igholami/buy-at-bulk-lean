import BuyAtBulkTight.Solver.CostSupport
import BuyAtBulkTight.Solver.SequentialSplitNetwork
import Mathlib.Data.NNReal.Basic

/-!
# Comparison bottlenecks and the Section 13 scale

The finite minima below specify the values that a bottleneck search must
return. The scale inequalities hold for every real feasible routing. No LP
optimum is an input to the selected paths or to their associated routing.
-/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.ResourceSystem
open scoped BigOperators NNReal
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
  (S : ResourceSystem R h P)

def pathBottleneck (i : Fin h) (p : P i) : ℝ≥0 :=
  (S.uses i p).sup fun v =>
    ⟨max (S.buying v) (S.rental i v), (S.buying_nonneg v).trans (le_max_left _ _)⟩

def requestBottleneck (i : Fin h) : ℝ≥0 :=
  Finset.univ.inf' Finset.univ_nonempty (S.pathBottleneck i)

def bottleneck (hh : 0 < h) : ℝ≥0 :=
  Finset.univ.sup' ⟨⟨0, hh⟩, Finset.mem_univ _⟩ S.requestBottleneck

theorem coefficient_le_pathBottleneck (i : Fin h) (p : P i)
    (v : R) (used : v ∈ S.uses i p) :
    S.buying v ≤ (S.pathBottleneck i p : ℝ) ∧
      S.rental i v ≤ (S.pathBottleneck i p : ℝ) := by
  have bound : (⟨max (S.buying v) (S.rental i v),
      (S.buying_nonneg v).trans (le_max_left _ _)⟩ : ℝ≥0) ≤ S.pathBottleneck i p := by
    unfold pathBottleneck
    exact Finset.le_sup (f := fun u =>
      (⟨max (S.buying u) (S.rental i u),
        (S.buying_nonneg u).trans (le_max_left _ _)⟩ : ℝ≥0)) used
  exact max_le_iff.mp bound

theorem pathBottleneck_le_pathCost (i : Fin h) (p : P i) :
    (S.pathBottleneck i p : ℝ) ≤ S.pathCost i S.buying p := by
  have nonnegative : 0 ≤ S.pathCost i S.buying p :=
    Finset.sum_nonneg fun v _ => add_nonneg (S.rental_nonneg i v) (S.buying_nonneg v)
  change S.pathBottleneck i p ≤ (⟨S.pathCost i S.buying p, nonnegative⟩ : ℝ≥0)
  apply Finset.sup_le
  intro v used
  change max (S.buying v) (S.rental i v) ≤ S.pathCost i S.buying p
  have single : S.rental i v + S.buying v ≤ S.pathCost i S.buying p :=
    Finset.single_le_sum (fun u _ => add_nonneg (S.rental_nonneg i u) (S.buying_nonneg u)) used
  exact (max_le (by linarith [S.rental_nonneg i v])
    (by linarith [S.buying_nonneg v])).trans single

theorem requestBottleneck_le_path (i : Fin h) (p : P i) :
    S.requestBottleneck i ≤ S.pathBottleneck i p :=
  Finset.inf'_le _ (Finset.mem_univ p)

theorem requestBottleneck_le_cost (i : Fin h) (f : S.FractionalRouting) :
    (S.requestBottleneck i : ℝ) ≤ f.cost := by
  have allPaths (p : P i) : (S.requestBottleneck i : ℝ) ≤ S.pathCost i S.buying p := by
    have first : (S.requestBottleneck i : ℝ) ≤ (S.pathBottleneck i p : ℝ) :=
      S.requestBottleneck_le_path i p
    exact first.trans (S.pathBottleneck_le_pathCost i p)
  have average : (S.requestBottleneck i : ℝ) ≤
      ∑ v, (S.rental i v + S.buying v) * S.load i (f.flow i) v := by
    rw [← S.mean_pathCost i S.buying (f.flow i)]
    calc
      _ = ∑ p, (f.flow i).mass p * (S.requestBottleneck i : ℝ) := by
        rw [← Finset.sum_mul, (f.flow i).unit, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (allPaths p) ((f.flow i).nonneg p)
  have buying : (∑ v, S.buying v * S.load i (f.flow i) v) ≤ f.buyingCost :=
    Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (f.capacity i v) (S.buying_nonneg v)
  have rental : (∑ v, S.rental i v * S.load i (f.flow i) v) ≤ f.rentalCost :=
    Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (S.rental_nonneg j v) (S.load_nonneg j (f.flow j) v)) (Finset.mem_univ i)
  simp_rw [add_mul, Finset.sum_add_distrib] at average
  unfold FractionalRouting.cost
  linarith

theorem bottleneck_le_cost (hh : 0 < h) (f : S.FractionalRouting) :
    (S.bottleneck hh : ℝ) ≤ f.cost := by
  have costNonneg := add_nonneg f.buying_nonneg f.rental_nonneg
  change S.bottleneck hh ≤ (⟨f.cost, costNonneg⟩ : ℝ≥0)
  apply Finset.sup'_le
  intro i _
  exact S.requestBottleneck_le_cost i f

def bottleneckPath (i : Fin h) : P i :=
  Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty (S.pathBottleneck i))

theorem bottleneckPath_value (i : Fin h) :
    S.pathBottleneck i (S.bottleneckPath i) = S.requestBottleneck i :=
  (Classical.choose_spec
    (Finset.exists_mem_eq_inf' Finset.univ_nonempty (S.pathBottleneck i))).2.symm

theorem bottleneckPath_coefficients (hh : 0 < h) (i : Fin h) (v : R)
    (used : v ∈ S.uses i (S.bottleneckPath i)) :
    S.buying v ≤ (S.bottleneck hh : ℝ) ∧ S.rental i v ≤ (S.bottleneck hh : ℝ) := by
  have bounds := S.coefficient_le_pathBottleneck i (S.bottleneckPath i) v used
  rw [S.bottleneckPath_value] at bounds
  have request : S.requestBottleneck i ≤ S.bottleneck hh :=
    Finset.le_sup' S.requestBottleneck (Finset.mem_univ i)
  exact ⟨bounds.1.trans request, bounds.2.trans request⟩

variable {S}

theorem CostSupport.pathCost_le_two_cap {r : ℕ} (support : S.CostSupport r)
    (i : Fin h) (p : P i) {B : ℝ} (nonnegative : 0 ≤ B)
    (bound : ∀ v ∈ S.uses i p, S.buying v ≤ B ∧ S.rental i v ≤ B) :
    S.pathCost i S.buying p ≤ 2 * (r : ℝ) * B := by
  classical
  have restrict : S.pathCost i S.buying p =
      ∑ v ∈ S.uses i p ∩ support.carrier, (S.rental i v + S.buying v) := by
    symm
    apply Finset.sum_subset (Finset.inter_subset_left)
    intro v used outside
    have off : v ∉ support.carrier := fun hv => outside (Finset.mem_inter.mpr ⟨used, hv⟩)
    rw [support.rental_off i v off, support.buying_off v off, add_zero]
  have count : (S.uses i p ∩ support.carrier).card ≤ r :=
    (Finset.card_le_card Finset.inter_subset_right).trans support.card_le
  rw [restrict]
  calc
    _ ≤ ∑ _v ∈ S.uses i p ∩ support.carrier, (2 * B) := by
      apply Finset.sum_le_sum
      intro v member
      obtain ⟨hb, hc⟩ := bound v (Finset.mem_inter.mp member).1
      linarith
    _ = ((S.uses i p ∩ support.carrier).card : ℝ) * (2 * B) := by simp
    _ ≤ (r : ℝ) * (2 * B) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
    _ = _ := by ring

variable (S)

theorem candidate_cost_le_total_mean (hh : 0 < h) (flows : ∀ i, UnitFlow (P i)) :
    (S.candidate hh flows).cost ≤
      ∑ i, ∑ v, (S.rental i v + S.buying v) * S.load i (flows i) v := by
  have buying : (S.candidate hh flows).buyingCost ≤
      ∑ i, ∑ v, S.buying v * S.load i (flows i) v := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro v _
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (S.buying_nonneg v)
    apply S.candidate_opening_le
    intro i
    exact Finset.single_le_sum (fun j _ => S.load_nonneg j (flows j) v) (Finset.mem_univ i)
  change (S.candidate hh flows).buyingCost +
    (∑ i, ∑ v, S.rental i v * S.load i (flows i) v) ≤ _
  simp_rw [add_mul, Finset.sum_add_distrib]
  linarith

def bottleneckRouting (hh : 0 < h) : S.FractionalRouting :=
  S.candidate hh (fun i => UnitFlow.dirac (S.bottleneckPath i))

theorem bottleneckRouting_cost {r : ℕ} (support : S.CostSupport r) (hh : 0 < h) :
    (S.bottleneckRouting hh).cost ≤ 2 * (r : ℝ) * h * (S.bottleneck hh : ℝ) := by
  classical
  have mean (i : Fin h) :
      (∑ v, (S.rental i v + S.buying v) *
        S.load i (UnitFlow.dirac (S.bottleneckPath i)) v) =
      S.pathCost i S.buying (S.bottleneckPath i) := by
    rw [← S.mean_pathCost]
    simp [UnitFlow.dirac]
  calc
    _ ≤ ∑ i, ∑ v, (S.rental i v + S.buying v) *
        S.load i (UnitFlow.dirac (S.bottleneckPath i)) v :=
      S.candidate_cost_le_total_mean hh _
    _ = ∑ i, S.pathCost i S.buying (S.bottleneckPath i) := by simp_rw [mean]
    _ ≤ ∑ _i : Fin h, 2 * (r : ℝ) * (S.bottleneck hh : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact support.pathCost_le_two_cap i _ (S.bottleneck hh).coe_nonneg
        (S.bottleneckPath_coefficients hh i)
    _ = _ := by simp; ring

theorem bottleneck_zero_optimal {r : ℕ} (support : S.CostSupport r) (hh : 0 < h)
    (zero : S.bottleneck hh = 0) : (S.bottleneckRouting hh).cost = 0 := by
  have bound := S.bottleneckRouting_cost support hh
  rw [zero] at bound
  simp only [NNReal.coe_zero, mul_zero] at bound
  exact le_antisymm bound (add_nonneg (S.bottleneckRouting hh).buying_nonneg
    (S.bottleneckRouting hh).rental_nonneg)

theorem bottleneck_scale {r : ℕ} (support : S.CostSupport r) (hh : 0 < h)
    {Z : ℝ} (lower : Z ≤ (S.bottleneck hh : ℝ))
    (upper : (S.bottleneck hh : ℝ) ≤ 2 * Z) :
    (∀ f : S.FractionalRouting, Z ≤ f.cost) ∧
      (S.bottleneckRouting hh).cost ≤ (4 * (r : ℝ) * h) * Z := by
  refine ⟨fun f => lower.trans (S.bottleneck_le_cost hh f), ?_⟩
  calc
    _ ≤ 2 * (r : ℝ) * h * (S.bottleneck hh : ℝ) := S.bottleneckRouting_cost support hh
    _ ≤ 2 * (r : ℝ) * h * (2 * Z) := mul_le_mul_of_nonneg_left upper (by positivity)
    _ = _ := by ring

end BuyAtBulkTight.Solver.Sequential.ResourceSystem

#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.bottleneck_le_cost
#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.bottleneckRouting_cost
#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.bottleneck_scale
