import BuyAtBulkTight.Execution.CenterPrefixRequests

/-!
# The remaining half of an arm belongs to its assigned request

The original arm recipe determines an actual prefix of an input path in its source
row, including a one-vertex prefix for a trivial arm. Thus removing the center's
prefix leaves data belonging to the assigned request, independently of the request
that created the center. This is the provenance required for the middle-copy bound.
-/

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators

section Generic

variable {V R : Type*} {P : R → Type*} [DecidableEq V] {G : SimpleGraph V}
    {paths : (r : R) → Finset (P r)} {terminal target : R → V}
    {path : (r : R) → P r → G.Walk (terminal r) (target r)}
    {buying : V → ℝ} {τ : ℝ} {bought : Finset V} {r c : R}

def ArmRecipe.sourceRequirement (default : ∀ r, ↥(paths r))
    (recipe : ArmRecipe paths terminal target path buying τ bought r c) : ↥(paths r) × Nat := by
  cases recipe with
  | trivial => exact (default r, 1)
  | marked p hp _ _ v _ hfirst _ =>
    exact (⟨p, hp⟩, ((path r p).takeUntil v
      (mem_of_mem_thresholdPrefix buying τ hfirst)).support.length)

theorem ArmRecipe.sourceRequirement_spec (default : ∀ r, ↥(paths r))
    (recipe : ArmRecipe paths terminal target path buying τ bought r c) :
    recipe.sourcePrefix.support =
        (path r (recipe.sourceRequirement default).1.val).support.take
          (recipe.sourceRequirement default).2 ∧
      0 < (recipe.sourceRequirement default).2 ∧
      (recipe.sourceRequirement default).2 ≤
        (path r (recipe.sourceRequirement default).1.val).support.length := by
  cases recipe with
  | trivial =>
    refine ⟨?_, by norm_num [sourceRequirement], ?_⟩
    · change [terminal r] = (path r (default r).val).support.take 1
      rw [(path r (default r).val).support_eq_cons]
      rfl
    · simp only [sourceRequirement, SimpleGraph.Walk.length_support]
      omega
  | marked p hp q hq v hv hfirst hsecond =>
    have hprefix := (path r p).support_takeUntil_prefix_support
      (mem_of_mem_thresholdPrefix buying τ hfirst)
    refine ⟨List.prefix_iff_eq_take.mp hprefix, ?_, hprefix.length_le⟩
    simp only [sourceRequirement, SimpleGraph.Walk.length_support]
    omega

end Generic

section Active

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : Nat} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i) (base : ℝ)

def requestInputSize (i : Fin h) : Nat :=
  ∑ p : ↥(ret i).paths, (lp.path i p.val).val.support.length

theorem path_support_le_requestInputSize (i : Fin h) (p : ↥(ret i).paths) :
    (lp.path i p.val).val.support.length ≤ requestInputSize lp ret i := by
  change (lp.path i p.val).val.support.length ≤
    ∑ q : ↥(ret i).paths, (lp.path i q.val).val.support.length
  exact Finset.single_le_sum (f := fun q : ↥(ret i).paths => (lp.path i q.val).val.support.length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)

theorem requestInputSize_pos (i : Fin h) : 0 < requestInputSize lp ret i := by
  have hh := path_support_le_requestInputSize lp ret i ⟨(ret i).chosen, (ret i).chosen_mem⟩
  rw [SimpleGraph.Walk.length_support] at hh
  omega

theorem requestInputSize_sum : (∑ i, requestInputSize lp ret i) = retainedInputSize lp ret := by
  unfold requestInputSize retainedInputSize
  exact (Fintype.sum_sigma (fun p : InputPath lp ret =>
    (lp.path p.1 p.2.val).val.support.length)).symm

def activeDefault {j : Nat} (r : ActiveRow lp ret base j) : ↥(activePaths lp ret base r) :=
  ⟨(ret r.1.val).chosen, (ret r.1.val).chosen_mem⟩

theorem sourcePrefix_support_le {j : Nat} {r c : ActiveRow lp ret base j}
    {bought : Finset V}
    (recipe : ArmRecipe (activePaths lp ret base) (activeSource lp ret base) (activeTarget lp ret base)
      (activeWalk lp ret base) lp.buying (buyingLevel base j) bought r c) :
    recipe.sourcePrefix.support.length ≤ requestInputSize lp ret r.1.val := by
  let request := recipe.sourceRequirement (activeDefault lp ret base)
  have hh := recipe.sourceRequirement_spec (activeDefault lp ret base)
  rw [hh.1, List.length_take, Nat.min_eq_left hh.2.2]
  exact (hh.2.2.trans_eq (activeWalk_support_length lp ret base r request.1.val)).trans
    (path_support_le_requestInputSize lp ret r.1.val request.1)

end Active

end BuyAtBulkTight.Execution.CenterPrefix
