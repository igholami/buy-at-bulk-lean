import BuyAtBulkTight.Execution.GeneratedPrefixFamily

/-!
# Realized links retaining their constant-size arm recipes

The same occurrence-by-occurrence proof used by `exists_occurrence_link` now returns
its actual recipe as data. Thus its selected walk retains which two center arms and
which optional request middle path it uses, together with the original buying and
length bounds. The reverse constructor records orientation explicitly. This is the
provenance needed to remove the two center prefixes before copying a middle path.
-/

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open SimpleGraph BuyAtBulkTight.Rounding BuyAtBulkTight.Spanner

variable {V C : Type} {G : SimpleGraph V}
    {representative : C → V} {price allowance : C → ℝ}
    {buying length : V → ℝ} {base : ℝ}
    (D : RequestCenterData G C representative price allowance buying length base)

inductive OccurrenceRecipe : CenterOccurrence D.top → CenterOccurrence D.top → Type
  | stay (x : CenterOccurrence D.top) : OccurrenceRecipe x x
  | source (j k : Fin (D.top + 1)) : OccurrenceRecipe (false, j) (false, k)
  | target (j k : Fin (D.top + 1)) : OccurrenceRecipe (true, j) (true, k)
  | across (j k : Fin (D.top + 1)) : OccurrenceRecipe (false, j) (true, k)
  | reverse {x y : CenterOccurrence D.top} (recipe : OccurrenceRecipe x y) :
      OccurrenceRecipe y x

def OccurrenceRecipe.walk {x y : CenterOccurrence D.top} : OccurrenceRecipe D x y →
    G.Walk (representative (D.center x)) (representative (D.center y))
  | .stay _ => .nil
  | .source j k => sameSideLink (D.sourceArm j) (D.sourceArm k)
  | .target j k => sameSideLink (D.targetArm j) (D.targetArm k)
  | .across j k => acrossLink (D.sourceArm j) D.middle (D.targetArm k)
  | .reverse recipe => recipe.walk.reverse

theorem exists_occurrence_recipe (hbase : 0 ≤ base)
    (hb : ∀ v, 0 ≤ buying v) (hl : ∀ v, 0 ≤ length v)
    (hu : ∀ c, 0 ≤ allowance c)
    (hfreeb : ∀ c, buying (representative c) = 0)
    (hfreel : ∀ c, length (representative c) = 0)
    (x y : CenterOccurrence D.top) :
    ∃ recipe : OccurrenceRecipe D x y,
      walkCost buying recipe.walk ≤ walkBottleneck (positionPrice base D.top) (D.occurrenceWalk x y) ∧
      walkCost length recipe.walk ≤ allowance (D.center x) +
        (if x.1 = y.1 then 2 else 3) * D.label + allowance (D.center y) := by
  rcases x with ⟨sx, j⟩
  rcases y with ⟨sy, j'⟩
  cases sx <;> cases sy <;> dsimp [RequestCenterData.center, occurrenceCenter]
  · rcases lt_trichotomy j.val j'.val with hlt | heq | hgt
    · refine ⟨.source j j', ?_, ?_⟩
      · exact (sameSideLink_level_price buying hb _ _ hbase hlt
          (D.sourceArm_buying j) (D.sourceArm_buying j')).trans
          (left_same_side_bottleneck hbase j j' hlt _)
      · exact sameSideLink_length length hl _ _ (D.sourceArm_length j) (D.sourceArm_length j')
    · have hjj' : j = j' := Fin.ext heq
      subst j'
      refine ⟨.stay _, ?_, ?_⟩
      · dsimp only [OccurrenceRecipe.walk, RequestCenterData.center, occurrenceCenter]
        rw [walkCost_nil, hfreeb]
        exact walkBottleneck_nonneg _ _
      · dsimp only [OccurrenceRecipe.walk, RequestCenterData.center, occurrenceCenter]
        rw [walkCost_nil, hfreel]
        linarith [hu (D.sourceCenter j), D.label_nonneg]
    · refine ⟨.reverse (.source j' j), ?_, ?_⟩
      · dsimp only [OccurrenceRecipe.walk, RequestCenterData.center, occurrenceCenter]
        rw [walkCost_reverse]
        exact (sameSideLink_level_price buying hb _ _ hbase hgt
          (D.sourceArm_buying j') (D.sourceArm_buying j)).trans
          (left_same_side_bottleneck_reverse hbase j' j hgt _)
      · dsimp only [OccurrenceRecipe.walk, RequestCenterData.center, occurrenceCenter]
        rw [walkCost_reverse]
        have h := sameSideLink_length length hl _ _ (D.sourceArm_length j') (D.sourceArm_length j)
        change walkCost length _ ≤ allowance (D.sourceCenter j) + 2 * D.label + allowance (D.sourceCenter j')
        linarith
  · refine ⟨.across j j', ?_, ?_⟩
    · exact (acrossLink_level_price buying hb _ _ _ hbase (by omega) (by omega)
        (D.sourceArm_buying j) D.middle_buying (D.targetArm_buying j')).trans
        (across_bottleneck j j' _)
    · exact acrossLink_length length hl _ _ _ (D.sourceArm_length j) D.middle_length (D.targetArm_length j')
  · refine ⟨.reverse (.across j' j), ?_, ?_⟩
    · dsimp only [OccurrenceRecipe.walk, RequestCenterData.center, occurrenceCenter]
      rw [walkCost_reverse]
      exact (acrossLink_level_price buying hb _ _ _ hbase (by omega) (by omega)
        (D.sourceArm_buying j') D.middle_buying (D.targetArm_buying j)).trans
        (across_bottleneck_reverse j' j _)
    · dsimp only [OccurrenceRecipe.walk, RequestCenterData.center, occurrenceCenter]
      rw [walkCost_reverse]
      have h := acrossLink_length length hl _ _ _ (D.sourceArm_length j') D.middle_length (D.targetArm_length j)
      change walkCost length _ ≤ allowance (D.targetCenter j) + 3 * D.label + allowance (D.sourceCenter j')
      linarith
  · rcases lt_trichotomy j.val j'.val with hlt | heq | hgt
    · refine ⟨.target j j', ?_, ?_⟩
      · exact (sameSideLink_level_price buying hb _ _ hbase hlt
          (D.targetArm_buying j) (D.targetArm_buying j')).trans
          (right_same_side_bottleneck hbase j j' hlt _)
      · exact sameSideLink_length length hl _ _ (D.targetArm_length j) (D.targetArm_length j')
    · have hjj' : j = j' := Fin.ext heq
      subst j'
      refine ⟨.stay _, ?_, ?_⟩
      · dsimp only [OccurrenceRecipe.walk, RequestCenterData.center, occurrenceCenter]
        rw [walkCost_nil, hfreeb]
        exact walkBottleneck_nonneg _ _
      · dsimp only [OccurrenceRecipe.walk, RequestCenterData.center, occurrenceCenter]
        rw [walkCost_nil, hfreel]
        linarith [hu (D.targetCenter j), D.label_nonneg]
    · refine ⟨.reverse (.target j' j), ?_, ?_⟩
      · dsimp only [OccurrenceRecipe.walk, RequestCenterData.center, occurrenceCenter]
        rw [walkCost_reverse]
        exact (sameSideLink_level_price buying hb _ _ hbase hgt
          (D.targetArm_buying j') (D.targetArm_buying j)).trans
          (right_same_side_bottleneck_reverse hbase j' j hgt _)
      · dsimp only [OccurrenceRecipe.walk, RequestCenterData.center, occurrenceCenter]
        rw [walkCost_reverse]
        have h := sameSideLink_length length hl _ _ (D.targetArm_length j') (D.targetArm_length j)
        change walkCost length _ ≤ allowance (D.targetCenter j) + 2 * D.label + allowance (D.targetCenter j')
        linarith

theorem exists_position_recipe (hbase : 0 ≤ base)
    (hb : ∀ v, 0 ≤ buying v) (hl : ∀ v, 0 ≤ length v)
    (hu : ∀ c, 0 ≤ allowance c)
    (hfreeb : ∀ c, buying (representative c) = 0)
    (hfreel : ∀ c, length (representative c) = 0)
    (x y : Fin (2 * D.top + 2)) :
    ∃ recipe : OccurrenceRecipe D (positionOccurrence x) (positionOccurrence y),
      walkCost buying recipe.walk ≤ walkBottleneck (price ∘ D.atPosition)
        (uniqueTreePath (centerPath_isTree D.top) x y) ∧
      walkCost length recipe.walk ≤ allowance (D.atPosition x) + 3 * D.label +
        allowance (D.atPosition y) ∧
      ((positionOccurrence x).1 = (positionOccurrence y).1 →
        walkCost length recipe.walk ≤ allowance (D.atPosition x) + 2 * D.label +
          allowance (D.atPosition y)) := by
  obtain ⟨recipe, hbuy, hlen⟩ := exists_occurrence_recipe D hbase hb hl hu hfreeb hfreel
    (positionOccurrence x) (positionOccurrence y)
  refine ⟨recipe, ?_, ?_, ?_⟩
  · have hprice : price ∘ D.atPosition = positionPrice base D.top := by
      funext v
      exact D.position_price v
    rw [hprice]
    have hx := positionOccurrence_right_inv D.top x
    have hy := positionOccurrence_right_inv D.top y
    unfold RequestCenterData.occurrenceWalk at hbuy
    rw [hx, hy] at hbuy
    exact hbuy
  · change walkCost length recipe.walk ≤ allowance (D.atPosition x) +
      (if (positionOccurrence x).1 = (positionOccurrence y).1 then 2 else 3) * D.label +
        allowance (D.atPosition y) at hlen
    split_ifs at hlen
    · linarith [D.label_nonneg]
    · exact hlen
  · intro hsame
    simpa only [RequestCenterData.atPosition, hsame, ite_eq_left] using hlen

end BuyAtBulkTight.Execution.CenterPrefix
