import BuyAtBulkTight.Execution.CenterLinkRecipes
import BuyAtBulkTight.Execution.SourcePrefixRequests

/-!
# The exact middle path after removing the two center prefixes

The factorization is an equality of graph walks. Its middle is built from the
assigned terminal's own prefixes and, for an opposite-side link, the retained
request path. The representation keeps at most three literal pieces; reversing a
link reverses their order and orientation. The concrete generated request family
inherits these statements from the actual saved-overlap arm recipes.
-/

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open SimpleGraph BuyAtBulkTight.Rounding BuyAtBulkTight.Spanner

variable {V C : Type} {G : SimpleGraph V}

structure ArmSplit {s c : V} (arm : G.Walk s c) where
  meeting : V
  nearTerminal : G.Walk s meeting
  nearCenter : G.Walk c meeting
  equation : arm = nearTerminal.append nearCenter.reverse

def ArmRecipe.toSplit {R : Type} {P : R → Type} [DecidableEq V]
    {paths : (r : R) → Finset (P r)} {terminal target : R → V}
    {path : (r : R) → P r → G.Walk (terminal r) (target r)}
    {buying : V → ℝ} {τ : ℝ} {bought : Finset V} {r c : R}
    (recipe : ArmRecipe paths terminal target path buying τ bought r c) : ArmSplit recipe.walk :=
  ⟨recipe.meeting, recipe.sourcePrefix, recipe.centerPrefix, recipe.walk_factorization⟩

variable {representative : C → V} {price allowance : C → ℝ}
    {buying length : V → ℝ} {base : ℝ}
    (D : RequestCenterData G C representative price allowance buying length base)

structure RequestArmSplits where
  source : ∀ j, ArmSplit (D.sourceArm j)
  target : ∀ j, ArmSplit (D.targetArm j)

variable {D}

def OccurrenceRecipe.meetings {x y : CenterOccurrence D.top}
    (recipe : OccurrenceRecipe D x y) (arms : RequestArmSplits D) : V × V :=
  match recipe with
  | .stay x => (representative (D.center x), representative (D.center x))
  | .source j k => ((arms.source j).meeting, (arms.source k).meeting)
  | .target j k => ((arms.target j).meeting, (arms.target k).meeting)
  | .across j k => ((arms.source j).meeting, (arms.target k).meeting)
  | .reverse recipe => (recipe.meetings arms).swap

def OccurrenceRecipe.centerPrefixes {x y : CenterOccurrence D.top}
    (recipe : OccurrenceRecipe D x y) (arms : RequestArmSplits D) :
    G.Walk (representative (D.center x)) (recipe.meetings arms).1 ×
      G.Walk (representative (D.center y)) (recipe.meetings arms).2 :=
  match recipe with
  | .stay _ => (.nil, .nil)
  | .source j k => ((arms.source j).nearCenter, (arms.source k).nearCenter)
  | .target j k => ((arms.target j).nearCenter, (arms.target k).nearCenter)
  | .across j k => ((arms.source j).nearCenter, (arms.target k).nearCenter)
  | .reverse recipe => (recipe.centerPrefixes arms).swap

def OccurrenceRecipe.middle {x y : CenterOccurrence D.top}
    (recipe : OccurrenceRecipe D x y) (arms : RequestArmSplits D) :
    G.Walk (recipe.meetings arms).1 (recipe.meetings arms).2 :=
  match recipe with
  | .stay _ => .nil
  | .source j k => (arms.source j).nearTerminal.reverse.append (arms.source k).nearTerminal
  | .target j k => (arms.target j).nearTerminal.reverse.append (arms.target k).nearTerminal
  | .across j k => (arms.source j).nearTerminal.reverse.append
      (D.middle.append (arms.target k).nearTerminal)
  | .reverse recipe => (recipe.middle arms).reverse

theorem OccurrenceRecipe.factorization {x y : CenterOccurrence D.top}
    (recipe : OccurrenceRecipe D x y) (arms : RequestArmSplits D) :
    recipe.walk = ((recipe.centerPrefixes arms).1.append (recipe.middle arms)).append
      (recipe.centerPrefixes arms).2.reverse := by
  induction recipe with
  | stay x => rfl
  | source j k =>
    dsimp only [walk, centerPrefixes, middle, meetings, RequestCenterData.center, occurrenceCenter]
    simp only [sameSideLink, (arms.source j).equation,
      (arms.source k).equation, Walk.reverse_append, Walk.reverse_reverse, Walk.append_assoc]
  | target j k =>
    dsimp only [walk, centerPrefixes, middle, meetings, RequestCenterData.center, occurrenceCenter]
    simp only [sameSideLink, (arms.target j).equation,
      (arms.target k).equation, Walk.reverse_append, Walk.reverse_reverse, Walk.append_assoc]
  | across j k =>
    dsimp only [walk, centerPrefixes, middle, meetings, RequestCenterData.center, occurrenceCenter]
    simp only [acrossLink, (arms.source j).equation,
      (arms.target k).equation, Walk.reverse_append, Walk.reverse_reverse, Walk.append_assoc]
  | reverse recipe ih =>
    dsimp only [walk, centerPrefixes, middle, meetings, Prod.swap]
    rw [ih]
    simp only [Walk.reverse_append, Walk.reverse_reverse, Walk.append_assoc]

def OccurrenceRecipe.middlePieces {x y : CenterOccurrence D.top}
    (recipe : OccurrenceRecipe D x y) (arms : RequestArmSplits D) : List (List V) :=
  match recipe with
  | .stay x => [[representative (D.center x)]]
  | .source j k => [(arms.source j).nearTerminal.support.reverse.dropLast,
      (arms.source k).nearTerminal.support]
  | .target j k => [(arms.target j).nearTerminal.support.reverse.dropLast,
      (arms.target k).nearTerminal.support]
  | .across j k => [(arms.source j).nearTerminal.support.reverse.dropLast,
      D.middle.support.dropLast, (arms.target k).nearTerminal.support]
  | .reverse recipe => (recipe.middlePieces arms).reverse.map List.reverse

private theorem flatten_reversed (pieces : List (List V)) :
    (pieces.reverse.map List.reverse).flatten = pieces.flatten.reverse := by
  induction pieces with
  | nil => rfl
  | cons piece pieces ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.reverse_append]
    rw [ih]

theorem OccurrenceRecipe.middlePieces_flatten {x y : CenterOccurrence D.top}
    (recipe : OccurrenceRecipe D x y) (arms : RequestArmSplits D) :
    (recipe.middlePieces arms).flatten = (recipe.middle arms).support := by
  induction recipe with
  | stay x => rfl
  | source j k =>
    dsimp only [middlePieces, middle, meetings]
    simp [Walk.support_append_eq_support_dropLast_append, Walk.support_reverse]
  | target j k =>
    dsimp only [middlePieces, middle, meetings]
    simp [Walk.support_append_eq_support_dropLast_append, Walk.support_reverse]
  | across j k =>
    dsimp only [middlePieces, middle, meetings]
    simp [Walk.support_append_eq_support_dropLast_append,
      Walk.support_reverse, List.append_assoc]
  | reverse recipe ih =>
    dsimp only [middlePieces, middle, meetings]
    simp only [flatten_reversed, Walk.support_reverse, ih]

theorem OccurrenceRecipe.middlePieces_count {x y : CenterOccurrence D.top}
    (recipe : OccurrenceRecipe D x y) (arms : RequestArmSplits D) :
    (recipe.middlePieces arms).length ≤ 3 := by
  induction recipe with
  | stay x => simp [middlePieces]
  | source j k => simp [middlePieces]
  | target j k => simp [middlePieces]
  | across j k => simp [middlePieces]
  | reverse recipe ih => simpa only [middlePieces, List.length_map, List.length_reverse] using ih

theorem OccurrenceRecipe.middle_support_le {x y : CenterOccurrence D.top}
    (recipe : OccurrenceRecipe D x y) (arms : RequestArmSplits D) (limit : Nat)
    (hpos : 0 < limit)
    (hsource : ∀ j, (arms.source j).nearTerminal.support.length ≤ limit)
    (htarget : ∀ j, (arms.target j).nearTerminal.support.length ≤ limit)
    (hcentral : D.middle.support.length ≤ limit) :
    (recipe.middle arms).support.length ≤ 3 * limit := by
  induction recipe with
  | stay x => change 1 ≤ 3 * limit; omega
  | source j k =>
    have hj := hsource j
    have hk := hsource k
    simp only [Walk.length_support] at hj hk
    dsimp only [middle, meetings]
    simp only [Walk.length_support, Walk.length_append, Walk.length_reverse]
    omega
  | target j k =>
    have hj := htarget j
    have hk := htarget k
    simp only [Walk.length_support] at hj hk
    dsimp only [middle, meetings]
    simp only [Walk.length_support, Walk.length_append, Walk.length_reverse]
    omega
  | across j k =>
    have hj := hsource j
    have hk := htarget k
    simp only [Walk.length_support] at hj hk hcentral
    dsimp only [middle, meetings]
    simp only [Walk.length_support, Walk.length_append, Walk.length_reverse]
    omega
  | reverse recipe ih =>
    change (recipe.middle arms).reverse.support.length ≤ 3 * limit
    rw [Walk.support_reverse, List.length_reverse]
    exact ih

section Generated

variable [Fintype V] [DecidableEq V]
    {h : Nat} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i) (base : ℝ) (J : Nat)

def generatedRequestArmSplits (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (i : Fin h) (k : Nat) (hk : k < J)
    (hactive : buyingLevel base k < lp.pathBuying i (ret i).chosen)
    (hupper : lp.pathBuying i (ret i).chosen ≤ 4 * buyingLevel base k) :
    RequestArmSplits (generatedPrefixRequestData lp ret base J bought covered hbase i k hk hactive hupper) where
  source j := (requestRecipeArm lp ret base J bought covered hbase i k hk hactive false j).recipe.toSplit
  target j := (requestRecipeArm lp ret base J bought covered hbase i k hk hactive true j).recipe.toSplit

theorem generated_middle_support_le
    (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (i : Fin h) (k : Nat) (hk : k < J)
    (hactive : buyingLevel base k < lp.pathBuying i (ret i).chosen)
    (hupper : lp.pathBuying i (ret i).chosen ≤ 4 * buyingLevel base k)
    {x y : CenterOccurrence k}
    (recipe : OccurrenceRecipe
      (generatedPrefixRequestData lp ret base J bought covered hbase i k hk hactive hupper) x y) :
    (recipe.middle (generatedRequestArmSplits lp ret base J bought covered hbase i k hk hactive hupper)).support.length ≤
      3 * requestInputSize lp ret i := by
  apply recipe.middle_support_le _ _ (requestInputSize_pos lp ret i)
  · intro j
    exact sourcePrefix_support_le lp ret base
      (requestRecipeArm lp ret base J bought covered hbase i k hk hactive false j).recipe
  · intro j
    exact sourcePrefix_support_le lp ret base
      (requestRecipeArm lp ret base J bought covered hbase i k hk hactive true j).recipe
  · exact path_support_le_requestInputSize lp ret i ⟨(ret i).chosen, (ret i).chosen_mem⟩

end Generated

end BuyAtBulkTight.Execution.CenterPrefix
