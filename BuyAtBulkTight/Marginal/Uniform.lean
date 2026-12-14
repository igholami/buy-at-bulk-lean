import BuyAtBulkTight.Marginal.Algorithm
import BuyAtBulkTight.Marginal.Rounds

set_option autoImplicit false

/-!
# Simultaneous marginal bounds from actual pricing-oracle calls

For c = 1024, the chronological output list has the exact length in the
paper. Its uniform average satisfies every coordinate bound at once. No
distribution-existence premise is used.
-/

namespace BuyAtBulkTight.Marginal
open scoped BigOperators
noncomputable section

theorem average_from_potentials (c A K T s L : ℝ) (hc : 1 < c)
    (hA : 0 < A) (hT : 0 < T)
    (potential : ((1-1/c)/(c*A))*s ≤ L + T*((1+1/c)*K/(c*A)))
    (budget : c*A*L/T ≤ K/c) : s/T ≤ ((c+2)/(c-1))*K := by
  have hcpos : 0 < c := lt_trans zero_lt_one hc
  have hscale : 0 ≤ c*A/T := by positivity
  have h := mul_le_mul_of_nonneg_left potential hscale
  have scaled : (1-1/c)*(s/T) ≤ c*A*L/T + (1+1/c)*K := by
    convert h using 1 <;> field_simp
  have final : (1-1/c)*(s/T) ≤ (1+2/c)*K := by
    calc
      _ ≤ K/c + (1+1/c)*K := scaled.trans (add_le_add budget (le_refl _))
      _ = _ := by ring
  have hcoef : 0 < 1-1/c := by
    have hsmall : 1/c < 1 := (div_lt_one hcpos).mpr hc
    linarith
  have hid : (1+2/c)*K = (1-1/c)*(((c+2)/(c-1))*K) := by
    have hcm : c-1 ≠ 0 := ne_of_gt (sub_pos.mpr hc)
    field_simp
  rw [hid] at final
  exact (mul_le_mul_iff_right₀ hcoef).mp final

namespace PricingOracle
variable {I O : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  {usage : O → I → ℝ} {K : ℝ} (oracle : PricingOracle usage K)
  (hK : 0 < K) (c : ℕ) (hc : 1 < c)

def uniformList : List O :=
  oracle.outputs (c : ℝ) (by exact_mod_cast lt_trans Nat.zero_lt_one hc) hK
    (duration c (Fintype.card I))

@[simp] theorem uniformList_length :
    (oracle.uniformList hK c hc).length = duration c (Fintype.card I) := by
  exact oracle.outputs_length _ _ _ _

theorem uniformList_nonempty : (oracle.uniformList hK c hc) ≠ [] := by
  intro hnil
  have hlen := congrArg List.length hnil
  rw [oracle.uniformList_length] at hlen
  have hpos := duration_pos c (Fintype.card I) (lt_trans Nat.zero_lt_one hc) Fintype.card_pos
  simp only [List.length_nil] at hlen
  exact (Nat.ne_of_gt hpos) hlen

theorem uniformList_property (P : O → Prop)
    (hP : ∀ z hz, P (oracle.choose z hz)) :
    ∀ o ∈ oracle.uniformList hK c hc, P o :=
  oracle.outputs_property _ _ _ P hP _

theorem uniformList_size :
    (oracle.uniformList hK c hc).length ≤ 4*c^2*(c+1)*(Fintype.card I)^2 := by
  rw [oracle.uniformList_length]
  exact duration_polynomial_size _ _ Fintype.card_pos

theorem uniformList_mean_le (i : I) :
    ((oracle.uniformList hK c hc).map (fun o => usage o i)).sum /
      ((oracle.uniformList hK c hc).length : ℝ) ≤
      (((c : ℝ)+2)/((c : ℝ)-1))*K := by
  have hcpos : (0 : ℝ) < c := by exact_mod_cast lt_trans Nat.zero_lt_one hc
  have hc1 : (1 : ℝ) < c := by exact_mod_cast hc
  have hT : (0 : ℝ) < duration c (Fintype.card I) := by
    exact_mod_cast duration_pos c (Fintype.card I) (lt_trans Nat.zero_lt_one hc) Fintype.card_pos
  have potential := oracle.accumulated_bound (c : ℝ) hcpos hK hc1
    (duration c (Fintype.card I)) i
  have budget : (c : ℝ)*amplitude I (c : ℝ) K*Real.log (Fintype.card I) /
      (duration c (Fintype.card I) : ℝ) ≤ K/(c : ℝ) :=
    duration_budget c (Fintype.card I) (lt_trans Nat.zero_lt_one hc) Fintype.card_pos K hK
  have result := average_from_potentials (c : ℝ) (amplitude I (c : ℝ) K) K
    (duration c (Fintype.card I)) _ (Real.log (Fintype.card I)) hc1
    (amplitude_pos (I := I) (c : ℝ) K hcpos hK) hT potential budget
  change ((oracle.outputs (c : ℝ) hcpos hK (duration c (Fintype.card I))).map
    (fun o => usage o i)).sum / _ ≤ _
  rw [oracle.uniformList_length, oracle.outputs_usage_sum]
  exact result

end PricingOracle

theorem objective_scalar (H : ℝ) (hH : 0 ≤ H) :
    ((1024+2)/(1024-1) : ℝ)*((342/5 : ℝ)*H) ≤ 69*H := by
  norm_num
  linarith

theorem simultaneous_scalar (H : ℝ) (hH : 0 ≤ H) :
    ((1024+2)/(1024-1) : ℝ)*((603/5 : ℝ)*H) ≤ 121*H := by
  norm_num
  linarith

theorem objective_mean_le {I O : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (usage : O → I → ℝ) (H : ℝ) (hH : 0 < H)
    (oracle : PricingOracle usage ((342/5 : ℝ)*H)) (i : I) :
    ((oracle.uniformList (by positivity) 1024 (by norm_num)).map (fun o => usage o i)).sum /
      ((oracle.uniformList (by positivity) 1024 (by norm_num)).length : ℝ) ≤ 69*H := by
  exact (oracle.uniformList_mean_le (by positivity) 1024 (by norm_num) i).trans
    (objective_scalar H hH.le)

theorem simultaneous_mean_le {I O : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (usage : O → I → ℝ) (H : ℝ) (hH : 0 < H)
    (oracle : PricingOracle usage ((603/5 : ℝ)*H)) (i : I) :
    ((oracle.uniformList (by positivity) 1024 (by norm_num)).map (fun o => usage o i)).sum /
      ((oracle.uniformList (by positivity) 1024 (by norm_num)).length : ℝ) ≤ 121*H := by
  exact (oracle.uniformList_mean_le (by positivity) 1024 (by norm_num) i).trans
    (simultaneous_scalar H hH.le)

#print axioms PricingOracle.uniformList_mean_le
#print axioms objective_mean_le
#print axioms simultaneous_mean_le

end
end BuyAtBulkTight.Marginal
