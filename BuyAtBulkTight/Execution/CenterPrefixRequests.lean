import BuyAtBulkTight.Execution.CenterPrefixMultiplicity

/-!
# Prefix requests derived from the retained center-arm recipes

Each nontrivial arm supplies the identity and actual support length of its center
prefix. The identity belongs to the finite center/path domain whose total storage
was bounded in `CenterPrefixMultiplicity`. A trivial arm stays at the center and
needs no copied branch. These are data-preserving mathematical refinements of the
arm producer; generating the request arrays in the full rounding program remains
a separate execution obligation.
-/

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing

section Generic

variable {V R : Type*} {P : R → Type*} [DecidableEq V] {G : SimpleGraph V}
    {paths : (r : R) → Finset (P r)} {terminal target : R → V}
    {path : (r : R) → P r → G.Walk (terminal r) (target r)}
    {buying : V → ℝ} {τ : ℝ} {bought : Finset V} {r c : R}

def ArmRecipe.centerRequirement : ArmRecipe paths terminal target path buying τ bought r c →
    Option (↥(paths c) × Nat)
  | .trivial _ => none
  | .marked _ _ q hq v _ _ hsecond =>
    some (⟨q, hq⟩, ((path c q).takeUntil v
      (mem_of_mem_thresholdPrefix buying τ hsecond)).support.length)

theorem ArmRecipe.centerRequirement_spec
    (recipe : ArmRecipe paths terminal target path buying τ bought r c)
    {request : ↥(paths c) × Nat} (he : recipe.centerRequirement = some request) :
    recipe.centerPrefix.support = (path c request.1.val).support.take request.2 ∧
      0 < request.2 ∧ request.2 ≤ (path c request.1.val).support.length := by
  cases recipe with
  | trivial => simp only [centerRequirement, reduceCtorEq] at he
  | marked p hp q hq v hv hfirst hsecond =>
    simp only [centerRequirement, Option.some.injEq] at he
    subst request
    have hprefix := (path c q).support_takeUntil_prefix_support
      (mem_of_mem_thresholdPrefix buying τ hsecond)
    refine ⟨List.prefix_iff_eq_take.mp hprefix, ?_, hprefix.length_le⟩
    simp only [SimpleGraph.Walk.length_support]
    omega

theorem ArmRecipe.centerRequirement_none
    (recipe : ArmRecipe paths terminal target path buying τ bought r c)
    (he : recipe.centerRequirement = none) : recipe.centerPrefix.support = [terminal c] := by
  cases recipe with
  | trivial => rfl
  | marked => simp only [centerRequirement, reduceCtorEq] at he

end Generic

section Active

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : Nat} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i) (base : ℝ) (J : Nat)

def centerPathLabels (b : CenterPath lp ret base J) : List V :=
  (activeWalk lp ret base (chosenRow lp ret base J b.1) b.2.val).support

theorem activeWalk_support_length {j : Nat} (r : ActiveRow lp ret base j) (p : P r.1.val) :
    (activeWalk lp ret base r p).support.length = (lp.path r.1.val p).val.support.length := by
  rcases r with ⟨i, side⟩
  cases side
  · rfl
  · change (lp.path i.val p).val.reverse.support.length = (lp.path i.val p).val.support.length
    rw [SimpleGraph.Walk.support_reverse, List.length_reverse]

@[simp] theorem centerPathLabels_length (b : CenterPath lp ret base J) :
    (centerPathLabels lp ret base J b).length =
      (lp.path (chosenRow lp ret base J b.1).1.val b.2.val).val.support.length :=
  activeWalk_support_length lp ret base _ _

def AssignedRecipeArm.centerRequest {bought : Finset V} {j : Fin J}
    {r : ActiveRow lp ret base j.val} (a : AssignedRecipeArm lp ret base J bought j r) :
    Option (CenterPath lp ret base J × Nat) :=
  a.recipe.centerRequirement.map fun request => (⟨⟨j, a.centerIndex⟩, request.1⟩, request.2)

theorem AssignedRecipeArm.centerRequest_spec {bought : Finset V} {j : Fin J}
    {r : ActiveRow lp ret base j.val} (a : AssignedRecipeArm lp ret base J bought j r)
    {request : CenterPath lp ret base J × Nat}
    (he : a.centerRequest lp ret base J = some request) :
    request.1.1 = ⟨j, a.centerIndex⟩ ∧
      a.recipe.centerPrefix.support = (centerPathLabels lp ret base J request.1).take request.2 ∧
      0 < request.2 ∧ request.2 ≤
        (lp.path (chosenRow lp ret base J request.1.1).1.val request.1.2.val).val.support.length := by
  unfold centerRequest at he
  cases hr : a.recipe.centerRequirement with
  | none => simp only [hr, Option.map_none, reduceCtorEq] at he
  | some payload =>
    simp only [hr, Option.map_some, Option.some.injEq] at he
    subst request
    have hs := a.recipe.centerRequirement_spec hr
    refine ⟨rfl, hs.1, hs.2.1, ?_⟩
    exact hs.2.2.trans_eq (activeWalk_support_length lp ret base _ _)

theorem AssignedRecipeArm.centerRequest_none {bought : Finset V} {j : Fin J}
    {r : ActiveRow lp ret base j.val} (a : AssignedRecipeArm lp ret base J bought j r)
    (he : a.centerRequest lp ret base J = none) :
    a.recipe.centerPrefix.support = [centerRepresentative lp ret base J ⟨j, a.centerIndex⟩] := by
  have hr : a.recipe.centerRequirement = none := Option.map_eq_none_iff.mp he
  exact a.recipe.centerRequirement_none hr

end Active

end BuyAtBulkTight.Execution.CenterPrefix
