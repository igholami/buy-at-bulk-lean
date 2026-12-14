import BuyAtBulkTight.Marginal.Oracle
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic

set_option autoImplicit false

/-!
# The actual finite multiplicative-weights run

Each recursive state chooses an object at the padded current prices and
then updates all coordinate weights. The output is the chronological list
of those actual oracle responses, retaining repetitions. The logarithmic
potential bounds below follow from those updates.
-/

namespace BuyAtBulkTight.Marginal
open scoped BigOperators
noncomputable section

theorem log_one_add_lower (c u : ℝ) (hc : 1 < c) (hu : 0 ≤ u) (hsmall : u ≤ 1/c) :
    (1-1/c)*u ≤ Real.log (1+u) := by
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  have hpos : 0 < 1+u := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hid : 1 - (1+u)⁻¹ = u/(1+u) := by field_simp; ring
  rw [hid] at hlog
  apply le_trans _ hlog
  apply (le_div_iff₀ hpos).mpr
  have qnon : 0 ≤ 1/c := by positivity
  have remainder : 0 ≤ u*((1/c-u)+(1/c)*u) :=
    mul_nonneg hu (add_nonneg (sub_nonneg.mpr hsmall) (mul_nonneg qnon hu))
  nlinarith

namespace PricingOracle
variable {I O : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  {usage : O → I → ℝ} {K : ℝ} (oracle : PricingOracle usage K)
  (c : ℝ) (hc : 0 < c) (hK : 0 < K)

def state : ℕ → PositiveWeights I
  | 0 => PositiveWeights.initial
  | n+1 => oracle.update c hc (state n) hK

def output (n : ℕ) : O := oracle.response c hc (oracle.state c hc hK n)

def outputs (T : ℕ) : List O := List.ofFn (fun i : Fin T => oracle.output c hc hK i.val)

@[simp] theorem outputs_length (T : ℕ) : (oracle.outputs c hc hK T).length = T := by
  simp [outputs]

theorem outputs_property (P : O → Prop)
    (hP : ∀ z hz, P (oracle.choose z hz)) (T : ℕ) :
    ∀ o ∈ oracle.outputs c hc hK T, P o := by
  intro o ho
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ho
  exact hP _ _

theorem outputs_usage_sum (T : ℕ) (i : I) :
    ((oracle.outputs c hc hK T).map (fun o => usage o i)).sum =
      ∑ n ∈ Finset.range T, usage (oracle.output c hc hK n) i := by
  simp only [outputs, List.map_ofFn, List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun n => usage (oracle.output c hc hK n) i) T

theorem log_total_step (w : PositiveWeights I) :
    Real.log (oracle.update c hc w hK).total ≤ Real.log w.total +
      (1+1/c)*K/(c*amplitude I c K) := by
  have hA := amplitude_pos (I := I) c K hc hK
  have hfactor : 0 < 1+(1+1/c)*K/(c*amplitude I c K) := by positivity
  have hlog := Real.log_le_log (oracle.update c hc w hK).total_pos
    (oracle.update_total_le c hc w hK)
  rw [Real.log_mul w.total_pos.ne' hfactor.ne'] at hlog
  have hsmall := Real.log_le_sub_one_of_pos hfactor
  linarith

theorem log_weight_step (hc1 : 1 < c) (w : PositiveWeights I) (i : I) :
    Real.log (w.value i) + ((1-1/c)/(c*amplitude I c K))*
      usage (oracle.response c hc w) i ≤
      Real.log ((oracle.update c hc w hK).value i) := by
  have hA := amplitude_pos (I := I) c K hc hK
  have hr := oracle.response_nonneg c hc w i
  have hu : 0 ≤ usage (oracle.response c hc w) i/(c*amplitude I c K) := by positivity
  have hsmall : usage (oracle.response c hc w) i/(c*amplitude I c K) ≤ 1/c := by
    apply (div_le_iff₀ (mul_pos hc hA)).mpr
    have hid : (1/c)*(c*amplitude I c K) = amplitude I c K := by field_simp
    rw [hid]
    exact oracle.response_coordinate c hc w i
  have hlower := log_one_add_lower c _ hc1 hu hsmall
  change _ ≤ Real.log (w.value i * (1+usage (oracle.response c hc w) i/(c*amplitude I c K)))
  rw [Real.log_mul (w.positive i).ne' (by positivity)]
  convert add_le_add (le_refl (Real.log (w.value i))) hlower using 1 <;> ring

theorem log_total_bound (T : ℕ) :
    Real.log (oracle.state c hc hK T).total ≤ Real.log (Fintype.card I) +
      T*((1+1/c)*K/(c*amplitude I c K)) := by
  induction T with
  | zero => simp [state]
  | succ T ih =>
    calc
      _ ≤ Real.log (oracle.state c hc hK T).total + (1+1/c)*K/(c*amplitude I c K) :=
        oracle.log_total_step c hc hK _
      _ ≤ (Real.log (Fintype.card I) + T*((1+1/c)*K/(c*amplitude I c K))) +
          (1+1/c)*K/(c*amplitude I c K) := add_le_add ih (le_refl _)
      _ = _ := by push_cast; ring

theorem log_weight_bound (hc1 : 1 < c) (T : ℕ) (i : I) :
    ((1-1/c)/(c*amplitude I c K))*
      (∑ n ∈ Finset.range T, usage (oracle.output c hc hK n) i) ≤
      Real.log ((oracle.state c hc hK T).value i) := by
  induction T with
  | zero => simp [state, PositiveWeights.initial]
  | succ T ih =>
    rw [Finset.sum_range_succ, mul_add]
    calc
      _ ≤ Real.log ((oracle.state c hc hK T).value i) +
          ((1-1/c)/(c*amplitude I c K))*usage (oracle.output c hc hK T) i :=
        add_le_add ih (le_refl _)
      _ ≤ _ := oracle.log_weight_step c hc hK hc1 _ i

theorem accumulated_bound (hc1 : 1 < c) (T : ℕ) (i : I) :
    ((1-1/c)/(c*amplitude I c K))*
      (∑ n ∈ Finset.range T, usage (oracle.output c hc hK n) i) ≤
      Real.log (Fintype.card I) + T*((1+1/c)*K/(c*amplitude I c K)) := by
  apply (oracle.log_weight_bound c hc hK hc1 T i).trans
  exact (Real.log_le_log ((oracle.state c hc hK T).positive i)
    ((oracle.state c hc hK T).le_total i)).trans (oracle.log_total_bound c hc hK T)

end PricingOracle
end
end BuyAtBulkTight.Marginal
