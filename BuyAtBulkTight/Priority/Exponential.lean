import BuyAtBulkTight.Rounding.NaturalLPTheorems

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Exponential resource lengths separate consecutive priority levels.
Only lengths are changed: the original graph, all paths, buying prices,
resource incidence and fractional feasibility remain the same. -/

noncomputable section
namespace BuyAtBulkTight.Priority
open BuyAtBulk
open scoped BigOperators

def Eligible (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (i : Fin D.requestCount)
    (p : Fin D.toInstance.pathCount) : Prop :=
  ∀ a ∈ D.toInstance.uses p, release a ≤ deadline i

def FractionalEligible (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (f : D.toInstance.FractionalSolution) : Prop :=
  ∀ i p, 0 < f.flow i p → Eligible D release deadline i p

def RoutingEligible (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (routing : D.toInstance.IntegralRouting) : Prop :=
  ∀ i, Eligible D release deadline i (routing.path i)

def separationBase (D : GraphData) : ℚ :=
  1 + 121*(Rounding.roundingHeight D.requestCount : ℚ)*D.resourceCount

theorem separationBase_ge_one (D : GraphData) : 1 ≤ separationBase D := by
  unfold separationBase
  have hn : (0 : ℚ) ≤ 121*(Rounding.roundingHeight D.requestCount : ℚ)*D.resourceCount := by positivity
  linarith

theorem separationBase_pos (D : GraphData) : 0 < separationBase D :=
  lt_of_lt_of_le (by norm_num) (separationBase_ge_one D)

def weightedData (D : GraphData) (release : Fin D.resourceCount → ℕ) : GraphData :=
  { D with
    length := fun a => separationBase D ^ release a
    length_nonneg := fun a => pow_nonneg (separationBase_pos D).le (release a) }

@[simp] theorem weighted_decode (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (p : Fin D.toInstance.pathCount) : (weightedData D release).decode p = D.decode p := rfl

@[simp] theorem weighted_pathResources (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (p : D.TaggedPath) : (weightedData D release).pathResources p = D.pathResources p := by
  classical
  ext a
  simp only [GraphData.pathResources,Finset.mem_filter,Finset.mem_univ,true_and]
  cases ha : D.location a <;> simp [weightedData,ha]

@[simp] theorem weighted_uses (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (p : Fin D.toInstance.pathCount) :
    (weightedData D release).toInstance.uses p = D.toInstance.uses p := by
  classical
  change (weightedData D release).pathResources ((weightedData D release).decode p) =
    D.pathResources (D.decode p)
  rw [weighted_decode,weighted_pathResources]

def weightedFractional (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (f : D.toInstance.FractionalSolution) : (weightedData D release).toInstance.FractionalSolution where
  opening := f.opening
  flow := f.flow

theorem weighted_feasible (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (f : D.toInstance.FractionalSolution) (hf : D.toInstance.Feasible f) :
    (weightedData D release).toInstance.Feasible (weightedFractional D release f) := by
  classical
  refine ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,?_⟩
  intro i a
  have he : (weightedData D release).toInstance.resourceFlow (weightedFractional D release f) i a =
      D.toInstance.resourceFlow f i a := by
    unfold Instance.resourceFlow
    apply Finset.sum_congr rfl
    intro p _
    by_cases ha : a ∈ D.toInstance.uses p
    · simp [weighted_pathResources,weighted_decode,weightedFractional,ha]
    · simp [weighted_pathResources,weighted_decode,weightedFractional,ha]
  rw [he]
  exact hf.2.2.2.2 i a

@[simp] theorem weighted_buying (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (f : D.toInstance.FractionalSolution) :
    (weightedData D release).toInstance.buyingCost (weightedFractional D release f) =
      D.toInstance.buyingCost f := rfl

def originalRouting (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (routing : (weightedData D release).toInstance.IntegralRouting) : D.toInstance.IntegralRouting where
  path := routing.path
  allowed_path := routing.allowed_path

@[simp] theorem originalRouting_buying (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (routing : (weightedData D release).toInstance.IntegralRouting) :
    D.toInstance.integralBuyingCost (originalRouting D release routing) =
      (weightedData D release).toInstance.integralBuyingCost routing := by
  simp only [Instance.integralBuyingCost,Instance.usedResources,weighted_pathResources,weighted_decode]
  rfl

theorem originalRouting_supported (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (f : D.toInstance.FractionalSolution)
    (routing : (weightedData D release).toInstance.IntegralRouting)
    (hs : Rounding.GraphBridge.OriginalSourceSupported (weightedData D release)
      (weightedFractional D release f) routing) :
    Rounding.GraphBridge.OriginalSourceSupported D f (originalRouting D release routing) := hs

theorem eligible_path_length (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (i : Fin D.requestCount)
    (p : Fin D.toInstance.pathCount) (eligible : Eligible D release deadline i p) :
    (weightedData D release).toInstance.pathLength p ≤
      D.resourceCount * separationBase D ^ deadline i := by
  simp only [Instance.pathLength,weighted_pathResources,weighted_decode]
  change (∑ a ∈ D.toInstance.uses p, separationBase D ^ release a) ≤ _
  calc
    (∑ a ∈ D.toInstance.uses p, separationBase D ^ release a) ≤
        ∑ _a ∈ D.toInstance.uses p, separationBase D ^ deadline i :=
      Finset.sum_le_sum (fun a ha => pow_le_pow_right₀ (separationBase_ge_one D) (eligible a ha))
    _ = ((D.toInstance.uses p).card : ℚ) * separationBase D ^ deadline i := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show (D.toInstance.uses p).card ≤ D.resourceCount by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (D.toInstance.uses p)))
      (pow_nonneg (separationBase_pos D).le _)

theorem eligible_fractional_length (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (eligible : FractionalEligible D release deadline f)
    (i : Fin D.requestCount) :
    (weightedData D release).toInstance.fractionalLength (weightedFractional D release f) i ≤
      D.resourceCount * separationBase D ^ deadline i := by
  change (∑ p, (weightedData D release).toInstance.pathLength p * f.flow i p) ≤ _
  calc
    (∑ p, (weightedData D release).toInstance.pathLength p * f.flow i p) ≤
        ∑ p, (D.resourceCount * separationBase D ^ deadline i) * f.flow i p := by
      apply Finset.sum_le_sum
      intro p _
      by_cases positive : 0 < f.flow i p
      · exact mul_le_mul_of_nonneg_right
          (eligible_path_length D release deadline i p (eligible i p positive)) (hf.2.1 i p)
      · have zero : f.flow i p = 0 := le_antisymm (le_of_not_gt positive) (hf.2.1 i p)
        simp only [zero,mul_zero,le_refl]
    _ = _ := by rw [← Finset.mul_sum,hf.2.2.2.1 i,mul_one]

theorem separation_gap (D : GraphData) (level : ℕ) :
    121*(Rounding.roundingHeight D.requestCount : ℚ)*
        (D.resourceCount * separationBase D ^ level) < separationBase D ^ (level+1) := by
  have hp := pow_pos (separationBase_pos D) level
  calc
    _ = (separationBase D-1)*separationBase D^level := by unfold separationBase; ring
    _ < separationBase D*separationBase D^level := mul_lt_mul_of_pos_right (by linarith) hp
    _ = _ := by rw [pow_succ]; ring

theorem resource_le_path (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (p : Fin D.toInstance.pathCount) (a : Fin D.resourceCount) (ha : a ∈ D.toInstance.uses p) :
    separationBase D ^ release a ≤ (weightedData D release).toInstance.pathLength p := by
  simp only [Instance.pathLength,weighted_pathResources,weighted_decode]
  change separationBase D ^ release a ≤ ∑ b ∈ D.toInstance.uses p, separationBase D ^ release b
  exact Finset.single_le_sum (fun b _ => pow_nonneg (separationBase_pos D).le _) ha

theorem short_path_eligible (D : GraphData) (release : Fin D.resourceCount → ℕ)
    (deadline : Fin D.requestCount → ℕ) (i : Fin D.requestCount)
    (p : Fin D.toInstance.pathCount)
    (short : (weightedData D release).toInstance.pathLength p < separationBase D ^ (deadline i+1)) :
    Eligible D release deadline i p := by
  intro a ha
  by_contra late
  have order : deadline i+1 ≤ release a := Nat.succ_le_iff.mpr (Nat.lt_of_not_ge late)
  have first := pow_le_pow_right₀ (separationBase_ge_one D) order
  exact (not_lt_of_ge (first.trans (resource_le_path D release p a ha))) short

#print axioms eligible_fractional_length
#print axioms short_path_eligible

end BuyAtBulkTight.Priority
