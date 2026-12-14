import BuyAtBulkTight.Marginal.Uniform

set_option autoImplicit false

/-!
# Positive fractional resource benchmarks

The price oracle here has the ordinary objective guarantee against a
fixed fractional resource vector. Rescaling its input prices constructs
the normalized oracle used by the finite multiplicative-weights run.
The resulting list bounds every unnormalized expected resource use.
The coordinate type may combine buying indicators and traffic loads.
-/

namespace BuyAtBulkTight.Marginal
open scoped BigOperators
noncomputable section

structure ResourceOracle {I O : Type*} [Fintype I]
    (usage : O → I → ℝ) (benchmark : I → ℝ) (K : ℝ) where
  choose : (price : I → ℝ) → (∀ i, 0 ≤ price i) → O
  nonnegative : ∀ price hp i, 0 ≤ usage (choose price hp) i
  objective : ∀ price hp, (∑ i, price i * usage (choose price hp) i) ≤
    K * ∑ i, price i * benchmark i

def normalizedUsage {I O : Type*} (usage : O → I → ℝ) (benchmark : I → ℝ)
    (object : O) (i : I) : ℝ := usage object i / benchmark i

namespace ResourceOracle
variable {I O : Type*} [Fintype I]
  {usage : O → I → ℝ} {benchmark : I → ℝ} {K : ℝ}
  (oracle : ResourceOracle usage benchmark K) (positive : ∀ i, 0 < benchmark i)

def normalized : PricingOracle (normalizedUsage usage benchmark) K where
  choose z hz := oracle.choose (fun i => z i / benchmark i)
    (fun i => div_nonneg (hz i) (positive i).le)
  nonnegative z hz i := div_nonneg (oracle.nonnegative _ _ i) (positive i).le
  weighted z hz := by
    have h := oracle.objective (fun i => z i / benchmark i)
      (fun i => div_nonneg (hz i) (positive i).le)
    have hcost : (∑ i, (z i / benchmark i) *
        usage (oracle.choose (fun i => z i / benchmark i) (fun i => div_nonneg (hz i) (positive i).le)) i) =
        ∑ i, z i * normalizedUsage usage benchmark
          (oracle.choose (fun i => z i / benchmark i) (fun i => div_nonneg (hz i) (positive i).le)) i := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold normalizedUsage
      ring
    have hbenchmark : (∑ i, (z i / benchmark i)*benchmark i) = ∑ i, z i := by
      apply Finset.sum_congr rfl
      intro i hi
      field_simp [(positive i).ne']
    rw [hcost, hbenchmark] at h
    exact h

variable [DecidableEq I] [Nonempty I] (hK : 0 < K) (c : ℕ) (hc : 1 < c)

def uniformList : List O := (oracle.normalized positive).uniformList hK c hc

@[simp] theorem uniformList_length :
    (oracle.uniformList positive hK c hc).length = duration c (Fintype.card I) :=
  (oracle.normalized positive).uniformList_length hK c hc

theorem uniformList_nonempty : oracle.uniformList positive hK c hc ≠ [] :=
  (oracle.normalized positive).uniformList_nonempty hK c hc

theorem uniformList_property (P : O → Prop)
    (hP : ∀ price hp, P (oracle.choose price hp)) :
    ∀ object ∈ oracle.uniformList positive hK c hc, P object :=
  (oracle.normalized positive).uniformList_property hK c hc P (fun _ _ => hP _ _)

theorem uniformList_size :
    (oracle.uniformList positive hK c hc).length ≤ 4*c^2*(c+1)*(Fintype.card I)^2 :=
  (oracle.normalized positive).uniformList_size hK c hc

theorem sum_map_div (objects : List O) (f : O → ℝ) (d : ℝ) :
    (objects.map (fun object => f object / d)).sum = (objects.map f).sum / d := by
  induction objects with
  | nil => simp
  | cons object objects ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

theorem uniformList_mean_le (i : I) :
    ((oracle.uniformList positive hK c hc).map (fun object => usage object i)).sum /
      ((oracle.uniformList positive hK c hc).length : ℝ) ≤
      ((((c : ℝ)+2)/((c : ℝ)-1))*K)*benchmark i := by
  have h := (oracle.normalized positive).uniformList_mean_le hK c hc i
  have hscaled := mul_le_mul_of_nonneg_right h (positive i).le
  change (((oracle.uniformList positive hK c hc).map
    (fun object => usage object i / benchmark i)).sum /
    ((oracle.uniformList positive hK c hc).length : ℝ))*benchmark i ≤ _ at hscaled
  rw [sum_map_div] at hscaled
  have hid : (((oracle.uniformList positive hK c hc).map (fun object => usage object i)).sum /
      benchmark i / ((oracle.uniformList positive hK c hc).length : ℝ))*benchmark i =
      ((oracle.uniformList positive hK c hc).map (fun object => usage object i)).sum /
        ((oracle.uniformList positive hK c hc).length : ℝ) := by
    rw [div_right_comm]
    exact div_mul_cancel₀ _ (positive i).ne'
  rw [hid] at hscaled
  exact hscaled

end ResourceOracle

theorem objective_resource_mean_le {I O : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (usage : O → I → ℝ) (benchmark : I → ℝ) (positive : ∀ i, 0 < benchmark i)
    (H : ℝ) (hH : 0 < H) (oracle : ResourceOracle usage benchmark ((342/5 : ℝ)*H)) (i : I) :
    ((oracle.uniformList positive (by positivity) 1024 (by norm_num)).map
      (fun object => usage object i)).sum /
      ((oracle.uniformList positive (by positivity) 1024 (by norm_num)).length : ℝ) ≤
      (69*H)*benchmark i := by
  exact (oracle.uniformList_mean_le positive (by positivity) 1024 (by norm_num) i).trans
    (mul_le_mul_of_nonneg_right (objective_scalar H hH.le) (positive i).le)

theorem simultaneous_resource_mean_le {I O : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (usage : O → I → ℝ) (benchmark : I → ℝ) (positive : ∀ i, 0 < benchmark i)
    (H : ℝ) (hH : 0 < H) (oracle : ResourceOracle usage benchmark ((603/5 : ℝ)*H)) (i : I) :
    ((oracle.uniformList positive (by positivity) 1024 (by norm_num)).map
      (fun object => usage object i)).sum /
      ((oracle.uniformList positive (by positivity) 1024 (by norm_num)).length : ℝ) ≤
      (121*H)*benchmark i := by
  exact (oracle.uniformList_mean_le positive (by positivity) 1024 (by norm_num) i).trans
    (mul_le_mul_of_nonneg_right (simultaneous_scalar H hH.le) (positive i).le)

#print axioms ResourceOracle.uniformList_mean_le
#print axioms objective_resource_mean_le
#print axioms simultaneous_resource_mean_le

end
end BuyAtBulkTight.Marginal
