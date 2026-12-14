import BuyAtBulkTight.Execution.SourceInputIntervals
import BuyAtBulkTight.Execution.CenterMiddlePaths

/-!
# Three actual input intervals for every selected middle

The descriptor list is computed directly from the saved source-prefix witnesses.
The optional central descriptor names the retained request path. Endpoint removal
and reversal are descriptor operations, so this representation does not first
expand the represented walk. For a nonloop selected link, its expansion is exactly
the graph walk left after removing the two private center prefixes.
-/

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open SimpleGraph BuyAtBulkTight.Rounding BuyAtBulkTight.Spanner

variable {V C : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : Nat} {P : Fin h → Type} {ρ : ℝ}
    {lp : FinitePathLP G (Fin h) P} {ret : ∀ i, RetainedRequest lp ρ i}
    {representative : C → V} {price allowance : C → ℝ}
    {buying length : V → ℝ} {base : ℝ}
    {D : RequestCenterData G C representative price allowance buying length base}
    {i : Fin h}

def OccurrenceRecipe.inputIntervals {x y : CenterOccurrence D.top}
    (recipe : OccurrenceRecipe D x y)
    (sources targets : Fin (D.top + 1) → InputInterval lp ret i)
    (central : InputInterval lp ret i) : List (InputInterval lp ret i) :=
  match recipe with
  | .stay _ => []
  | .source j k => [(sources j).reverse.trimLast, sources k]
  | .target j k => [(targets j).reverse.trimLast, targets k]
  | .across j k => [(sources j).reverse.trimLast, central.trimLast, targets k]
  | .reverse recipe => (recipe.inputIntervals sources targets central).reverse.map InputInterval.reverse

theorem OccurrenceRecipe.inputIntervals_count {x y : CenterOccurrence D.top}
    (recipe : OccurrenceRecipe D x y)
    (sources targets : Fin (D.top + 1) → InputInterval lp ret i)
    (central : InputInterval lp ret i) :
    (recipe.inputIntervals sources targets central).length ≤ 3 := by
  induction recipe with
  | stay x => simp [inputIntervals]
  | source j k => simp [inputIntervals]
  | target j k => simp [inputIntervals]
  | across j k => simp [inputIntervals]
  | reverse recipe ih => simpa only [inputIntervals, List.length_map, List.length_reverse] using ih

theorem OccurrenceRecipe.inputIntervals_views {x y : CenterOccurrence D.top}
    (recipe : OccurrenceRecipe D x y) (arms : RequestArmSplits D)
    (sources targets : Fin (D.top + 1) → InputInterval lp ret i)
    (central : InputInterval lp ret i) (encode : V → Nat)
    (hsource : ∀ j, (sources j).view encode = (arms.source j).nearTerminal.support.map encode)
    (htarget : ∀ j, (targets j).view encode = (arms.target j).nearTerminal.support.map encode)
    (hcentral : central.view encode = D.middle.support.map encode)
    (hne : D.center x ≠ D.center y) :
    ((recipe.inputIntervals sources targets central).map (fun d => d.view encode)).flatten =
      (recipe.middle arms).support.map encode := by
  have hpieces :
      (recipe.inputIntervals sources targets central).map (fun d => d.view encode) =
        (recipe.middlePieces arms).map (List.map encode) := by
    induction recipe with
    | stay x => exact False.elim (hne rfl)
    | source j k =>
      dsimp only [inputIntervals, middlePieces]
      simp only [List.map_cons, List.map_nil]
      rw [InputInterval.view_trimLast, InputInterval.view_reverse, hsource j, hsource k]
      simp
    | target j k =>
      dsimp only [inputIntervals, middlePieces]
      simp only [List.map_cons, List.map_nil]
      rw [InputInterval.view_trimLast, InputInterval.view_reverse, htarget j, htarget k]
      simp
    | across j k =>
      dsimp only [inputIntervals, middlePieces]
      simp only [List.map_cons, List.map_nil]
      rw [InputInterval.view_trimLast, InputInterval.view_reverse, hsource j,
        InputInterval.view_trimLast, hcentral, htarget k]
      simp
    | @reverse x y recipe ih =>
      have hh := ih (Ne.symm hne)
      dsimp only [inputIntervals, middlePieces]
      simp only [List.map_map, List.map_reverse, Function.comp_def, InputInterval.view_reverse]
      simpa only [List.map_map, List.map_reverse, Function.comp_def, List.map_reverse] using
        congrArg (fun pieces : List (List Nat) => pieces.reverse.map List.reverse) hh
  rw [hpieces, ← List.map_flatten, recipe.middlePieces_flatten arms]

section Generated

variable (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i)
    (base : ℝ) (J : Nat) (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (i : Fin h) (k : Nat) (hk : k < J)
    (hactive : buyingLevel base k < lp.pathBuying i (ret i).chosen)
    (hupper : lp.pathBuying i (ret i).chosen ≤ 4 * buyingLevel base k)

def generatedSourceInterval (side : Bool) (j : Fin (k + 1)) : InputInterval lp ret i :=
  (requestRecipeArm lp ret base J bought covered hbase i k hk hactive side j).recipe.sourceInterval lp ret base

def generatedMiddleIntervals {x y : CenterOccurrence k}
    (recipe : OccurrenceRecipe
      (generatedPrefixRequestData lp ret base J bought covered hbase i k hk hactive hupper) x y) :
    List (InputInterval lp ret i) :=
  recipe.inputIntervals
    (generatedSourceInterval lp ret base J bought covered hbase i k hk hactive false)
    (generatedSourceInterval lp ret base J bought covered hbase i k hk hactive true)
    (InputInterval.whole ⟨(ret i).chosen, (ret i).chosen_mem⟩)

theorem generatedMiddleIntervals_count {x y : CenterOccurrence k}
    (recipe : OccurrenceRecipe
      (generatedPrefixRequestData lp ret base J bought covered hbase i k hk hactive hupper) x y) :
    (generatedMiddleIntervals lp ret base J bought covered hbase i k hk hactive hupper recipe).length ≤ 3 :=
  recipe.inputIntervals_count _ _ _

theorem generatedMiddleIntervals_views {x y : CenterOccurrence k}
    (recipe : OccurrenceRecipe
      (generatedPrefixRequestData lp ret base J bought covered hbase i k hk hactive hupper) x y)
    (encode : V → Nat)
    (hne : (generatedPrefixRequestData lp ret base J bought covered hbase i k hk hactive hupper).center x ≠
      (generatedPrefixRequestData lp ret base J bought covered hbase i k hk hactive hupper).center y) :
    ((generatedMiddleIntervals lp ret base J bought covered hbase i k hk hactive hupper recipe).map
      (fun d => d.view encode)).flatten =
      (recipe.middle (generatedRequestArmSplits lp ret base J bought covered hbase i k hk hactive hupper)).support.map encode := by
  apply recipe.inputIntervals_views _ _ _ _ encode _ _ _ hne
  · intro j
    exact (requestRecipeArm lp ret base J bought covered hbase i k hk hactive false j).recipe.sourceInterval_view lp ret base encode
  · intro j
    exact (requestRecipeArm lp ret base J bought covered hbase i k hk hactive true j).recipe.sourceInterval_view lp ret base encode
  · exact InputInterval.view_whole _ encode

end Generated

end BuyAtBulkTight.Execution.CenterPrefix
