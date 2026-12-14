import BuyAtBulkTight.Rounding.CenterConstruction

/-!
# Retaining the two actual input prefixes of every center arm

The chronological overlap proof already constructs an arm through a bought mark.
This file retains both input-path identities and that mark as data, while proving the
same buying and length bounds. It supplies a stronger producer for the physical
prefix-sharing representation. No prefix shape is inferred from the older arm
interface, whose exported fields retain only a walk and its bounds.
-/

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing

section Generic

variable {V R : Type*} {P : R → Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The path identities are retained as data, including the chronological center's
own input path. The two prefixes meet at the same bought vertex. -/
inductive ArmRecipe (paths : (r : R) → Finset (P r)) (terminal target : R → V)
    (path : (r : R) → P r → G.Walk (terminal r) (target r))
    (buying : V → ℝ) (τ : ℝ) (bought : Finset V) : R → R → Type _
  | trivial (r : R) : ArmRecipe paths terminal target path buying τ bought r r
  | marked {r c : R} (p : P r) (hp : p ∈ paths r) (q : P c) (hq : q ∈ paths c)
      (meeting : V) (hbought : meeting ∈ bought)
      (hfirst : meeting ∈ thresholdPrefix buying τ (path r p).support)
      (hsecond : meeting ∈ thresholdPrefix buying τ (path c q).support) :
      ArmRecipe paths terminal target path buying τ bought r c

def ArmRecipe.walk {paths : (r : R) → Finset (P r)} {terminal target : R → V}
    {path : (r : R) → P r → G.Walk (terminal r) (target r)}
    {buying : V → ℝ} {τ : ℝ} {bought : Finset V} {r c : R} :
    ArmRecipe paths terminal target path buying τ bought r c → G.Walk (terminal r) (terminal c)
  | .trivial _ => .nil
  | .marked p _ q _ _ _ hp hq => markedArm buying τ (path r p) (path c q) hp hq

def ArmRecipe.meeting {paths : (r : R) → Finset (P r)} {terminal target : R → V}
    {path : (r : R) → P r → G.Walk (terminal r) (target r)}
    {buying : V → ℝ} {τ : ℝ} {bought : Finset V} {r c : R}
    (recipe : ArmRecipe paths terminal target path buying τ bought r c) : V := by
  cases recipe with
  | trivial => exact terminal r
  | marked _ _ _ _ v _ _ _ => exact v

def ArmRecipe.sourcePrefix {paths : (r : R) → Finset (P r)} {terminal target : R → V}
    {path : (r : R) → P r → G.Walk (terminal r) (target r)}
    {buying : V → ℝ} {τ : ℝ} {bought : Finset V} {r c : R}
    (recipe : ArmRecipe paths terminal target path buying τ bought r c) :
    G.Walk (terminal r) recipe.meeting :=
  match recipe with
  | .trivial _ => .nil
  | .marked p _ _ _ v _ hp _ => (path r p).takeUntil v (mem_of_mem_thresholdPrefix buying τ hp)

def ArmRecipe.centerPrefix {paths : (r : R) → Finset (P r)} {terminal target : R → V}
    {path : (r : R) → P r → G.Walk (terminal r) (target r)}
    {buying : V → ℝ} {τ : ℝ} {bought : Finset V} {r c : R}
    (recipe : ArmRecipe paths terminal target path buying τ bought r c) :
    G.Walk (terminal c) recipe.meeting :=
  match recipe with
  | .trivial _ => .nil
  | .marked _ _ q _ v _ _ hq => (path c q).takeUntil v (mem_of_mem_thresholdPrefix buying τ hq)

theorem ArmRecipe.walk_factorization {paths : (r : R) → Finset (P r)} {terminal target : R → V}
    {path : (r : R) → P r → G.Walk (terminal r) (target r)}
    {buying : V → ℝ} {τ : ℝ} {bought : Finset V} {r c : R}
    (recipe : ArmRecipe paths terminal target path buying τ bought r c) :
    recipe.walk = recipe.sourcePrefix.append recipe.centerPrefix.reverse := by
  cases recipe <;> rfl

/-- Viewed from the center, precisely its own witness prefix comes first. Removing
that part leaves a reversed prefix belonging to the assigned endpoint's input row. -/
theorem ArmRecipe.center_first {paths : (r : R) → Finset (P r)} {terminal target : R → V}
    {path : (r : R) → P r → G.Walk (terminal r) (target r)}
    {buying : V → ℝ} {τ : ℝ} {bought : Finset V} {r c : R}
    (recipe : ArmRecipe paths terminal target path buying τ bought r c) :
    recipe.walk.reverse = recipe.centerPrefix.append recipe.sourcePrefix.reverse := by
  rw [recipe.walk_factorization, SimpleGraph.Walk.reverse_append,
    SimpleGraph.Walk.reverse_reverse]

theorem exists_saved_recipe (paths : (r : R) → Finset (P r)) (terminal target : R → V)
    (path : (r : R) → P r → G.Walk (terminal r) (target r))
    (buying length opening : V → ℝ) (allowance : R → ℝ) (τ δ : ℝ)
    (hb : ∀ v, 0 ≤ buying v) (hl : ∀ v, 0 ≤ length v)
    (hpath : ∀ r p, p ∈ paths r → walkCost length (path r p) ≤ allowance r)
    (rows : List R) (sorted : rows.Pairwise (fun r s => allowance r ≤ allowance s))
    (bought : Finset V) {q : R × Finset V}
    (hq : q ∈ savedOverlaps (rowMarks paths terminal target path buying τ) opening δ rows ∅)
    (covered : ∃ v ∈ bought, v ∈ q.2) :
    ∃ c ∈ selectCenters (rowMarks paths terminal target path buying τ) opening δ rows ∅,
      allowance c ≤ allowance q.1 ∧
      ∃ recipe : ArmRecipe paths terminal target path buying τ bought q.1 c,
        walkCost (residualPrice buying bought) recipe.walk ≤ 2 * τ ∧
        walkCost length recipe.walk ≤ allowance q.1 + allowance c := by
  classical
  obtain ⟨v, hvb, hvq⟩ := covered
  have hvr := savedOverlap_subset_marks (rowMarks paths terminal target path buying τ)
    opening δ rows ∅ hq hvq
  obtain ⟨p, hp, hpm⟩ := (mem_rowMarks_iff paths terminal target path buying τ q.1 v).mp hvr
  obtain hvoid | ⟨c, hc, hvc, hac⟩ := savedOverlap_owner
    (rowMarks paths terminal target path buying τ) opening δ allowance rows sorted ∅ hq hvq
  · simp at hvoid
  · obtain ⟨p', hp', hcm⟩ := (mem_rowMarks_iff paths terminal target path buying τ c v).mp hvc
    refine ⟨c, hc, hac, .marked p hp p' hp' v hvb hpm hcm, ?_, ?_⟩
    · exact markedArm_buying_le buying (residualPrice buying bought) τ
        (residualPrice_le buying bought hb) (residualPrice_nonneg buying bought hb)
        (path q.1 p) (path c p') (residualPrice_of_bought buying hvb) hpm hcm
    · exact (markedArm_length_le buying length τ hl (path q.1 p) (path c p') hpm hcm).trans
        (add_le_add (hpath q.1 p hp) (hpath c p' hp'))

theorem exists_center_recipe (paths : (r : R) → Finset (P r)) (terminal target : R → V)
    (path : (r : R) → P r → G.Walk (terminal r) (target r))
    (buying length opening : V → ℝ) (allowance : R → ℝ) (τ δ : ℝ)
    (hb : ∀ v, 0 ≤ buying v) (hl : ∀ v, 0 ≤ length v)
    (hu : ∀ r, 0 ≤ allowance r) (hτ : 0 ≤ τ)
    (hfreeb : ∀ r, buying (terminal r) = 0) (hfreel : ∀ r, length (terminal r) = 0)
    (hpath : ∀ r p, p ∈ paths r → walkCost length (path r p) ≤ allowance r)
    (rows : List R) (sorted : rows.Pairwise (fun r s => allowance r ≤ allowance s))
    (bought : Finset V)
    (covered : ∀ q ∈ savedOverlaps (rowMarks paths terminal target path buying τ) opening δ rows ∅,
      ∃ v ∈ bought, v ∈ q.2)
    {r : R} (hr : r ∈ rows) :
    ∃ c ∈ selectCenters (rowMarks paths terminal target path buying τ) opening δ rows ∅,
      allowance c ≤ allowance r ∧
      ∃ recipe : ArmRecipe paths terminal target path buying τ bought r c,
        walkCost (residualPrice buying bought) recipe.walk ≤ 2 * τ ∧
        walkCost length recipe.walk ≤ allowance r + allowance c ∧
        walkCost length recipe.walk ≤ 2 * allowance r := by
  rcases row_center_or_saved (rowMarks paths terminal target path buying τ)
    opening δ rows ∅ hr with hc | ⟨A, hA⟩
  · refine ⟨r, hc, le_rfl, .trivial r, ?_, ?_, ?_⟩
    · change walkCost (residualPrice buying bought) (SimpleGraph.Walk.nil : G.Walk (terminal r) _) ≤ _
      rw [walkCost_nil]
      have hres := residualPrice_le buying bought hb (terminal r)
      rw [hfreeb r] at hres
      linarith
    · simp only [ArmRecipe.walk, walkCost_nil, hfreel r]
      linarith [hu r]
    · simp only [ArmRecipe.walk, walkCost_nil, hfreel r]
      linarith [hu r]
  · obtain ⟨c, hc, huc, recipe, hbarm, hlarm⟩ := exists_saved_recipe paths terminal target path
      buying length opening allowance τ δ hb hl hpath rows sorted bought hA (covered _ hA)
    refine ⟨c, hc, huc, recipe, hbarm, hlarm, ?_⟩
    change walkCost length recipe.walk ≤ allowance r + allowance c at hlarm
    change allowance c ≤ allowance r at huc
    linarith

end Generic

section Active

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : Nat} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i) (base : ℝ) (J : Nat)

structure AssignedRecipeArm (bought : Finset V) (j : Fin J) (r : ActiveRow lp ret base j.val) where
  centerIndex : Fin (levelCenters lp ret base j.val).length
  recipe : ArmRecipe (activePaths lp ret base) (activeSource lp ret base) (activeTarget lp ret base)
    (activeWalk lp ret base) lp.buying (buyingLevel base j.val) bought r
    ((levelCenters lp ret base j.val)[centerIndex])
  allowance_le : activeAllowance lp ret base ((levelCenters lp ret base j.val)[centerIndex]) ≤
    activeAllowance lp ret base r
  buying_le : walkCost (residualPrice lp.buying bought) recipe.walk ≤ 2 * buyingLevel base j.val
  length_le : walkCost lp.length recipe.walk ≤ activeAllowance lp ret base r +
    activeAllowance lp ret base ((levelCenters lp ret base j.val)[centerIndex])

def AssignedRecipeArm.toAssignedArm {bought : Finset V} {j : Fin J}
    {r : ActiveRow lp ret base j.val} (a : AssignedRecipeArm lp ret base J bought j r) :
    AssignedArm lp ret base J bought j r where
  center := ⟨j, a.centerIndex⟩
  same_level := rfl
  allowance_le := a.allowance_le
  walk := a.recipe.walk
  buying_le := a.buying_le
  length_le := a.length_le

theorem exists_assignedRecipeArm (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (j : Fin J) (r : ActiveRow lp ret base j.val) :
    Nonempty (AssignedRecipeArm lp ret base J bought j r) := by
  obtain ⟨c, hc, hallow, recipe, hbuy, hlen, _⟩ := exists_center_recipe
    (activePaths lp ret base) (activeSource lp ret base) (activeTarget lp ret base)
    (activeWalk lp ret base) lp.buying lp.length lp.opening (activeAllowance lp ret base)
    (buyingLevel base j.val) (ρ / 21) lp.buying_nonneg lp.length_nonneg
    (activeAllowance_nonneg lp ret base)
    (show 0 ≤ buyingLevel base j.val from mul_nonneg hbase (by positivity))
    (activeSource_buying lp ret base) (activeSource_length lp ret base)
    (activeWalk_length lp ret base) (sortedRows lp ret base j.val)
    (sortedRows_pairwise lp ret base j.val) bought (covered j) (mem_sortedRows lp ret base j.val r)
  obtain ⟨index, hindex⟩ := List.mem_iff_get.mp hc
  subst c
  exact ⟨⟨index, recipe, hallow, hbuy, hlen⟩⟩

noncomputable def chooseAssignedRecipeArm (bought : Finset V)
    (covered : CoversScans lp ret base J bought) (hbase : 0 ≤ base)
    (j : Fin J) (r : ActiveRow lp ret base j.val) : AssignedRecipeArm lp ret base J bought j r :=
  Classical.choice (exists_assignedRecipeArm lp ret base J bought covered hbase j r)

end Active

end BuyAtBulkTight.Execution.CenterPrefix
