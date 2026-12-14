import BuyAtBulkTight.Execution.ActualMiddleCopies
import BuyAtBulkTight.Execution.MiddleInputDescriptors
import BuyAtBulkTight.Execution.GlobalInputIntervals
import BuyAtBulkTight.Execution.MiddleCopyMachine

/-!
# The verified middle copier receives the actual selected path intervals

The input below has the original retained-path array as its source. Its descriptors
come from the selected link's saved arm recipe, shifted by the path offsets. The
copier therefore writes exactly that link's middle graph-walk support. The summed
bound concerns these already proved procedure costs; it does not include the still
separate caller which prepares descriptors and iterates over all selected links.
-/

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open BuyAtBulkTight.Rounding BuyAtBulkTight.Spanner
open BuyAtBulkTight.Execution.CompactIntervals BuyAtBulkTight.Execution.PhysicalForest
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : Nat} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i) (base : ℝ) (J : Nat)
    (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (htop : ∀ i, lp.pathBuying i (ret i).chosen ≤ buyingLevel base J)

def indexedMiddleIntervals (index : Fin (Fintype.card (IndirectRequest lp ret base)))
    {x y : CenterOccurrence (indexedPrefixRequestData lp ret base J bought covered hbase htop index).top}
    (recipe : OccurrenceRecipe (indexedPrefixRequestData lp ret base J bought covered hbase htop index) x y) :
    List (InputInterval lp ret (originalRequest lp ret base index)) := by
  let i := (Fintype.equivFin (IndirectRequest lp ret base)).symm index
  let k := chooseLastActive lp ret base J htop i
  exact generatedMiddleIntervals lp ret base J bought covered hbase i.val k.index
    k.below_top k.active k.next_reaches recipe

theorem indexedMiddleIntervals_count (index : Fin (Fintype.card (IndirectRequest lp ret base)))
    {x y : CenterOccurrence (indexedPrefixRequestData lp ret base J bought covered hbase htop index).top}
    (recipe : OccurrenceRecipe (indexedPrefixRequestData lp ret base J bought covered hbase htop index) x y) :
    (indexedMiddleIntervals lp ret base J bought covered hbase htop index recipe).length ≤ 3 := by
  let i := (Fintype.equivFin (IndirectRequest lp ret base)).symm index
  let k := chooseLastActive lp ret base J htop i
  exact generatedMiddleIntervals_count lp ret base J bought covered hbase i.val k.index
    k.below_top k.active k.next_reaches recipe

theorem indexedMiddleIntervals_views (index : Fin (Fintype.card (IndirectRequest lp ret base)))
    {x y : CenterOccurrence (indexedPrefixRequestData lp ret base J bought covered hbase htop index).top}
    (recipe : OccurrenceRecipe (indexedPrefixRequestData lp ret base J bought covered hbase htop index) x y)
    (encode : V → Nat)
    (hne : (indexedPrefixRequestData lp ret base J bought covered hbase htop index).center x ≠
      (indexedPrefixRequestData lp ret base J bought covered hbase htop index).center y) :
    ((indexedMiddleIntervals lp ret base J bought covered hbase htop index recipe).map
      (fun d => d.view encode)).flatten =
      (recipe.middle (indexedPrefixArmSplits lp ret base J bought covered hbase htop index)).support.map encode := by
  let i := (Fintype.equivFin (IndirectRequest lp ret base)).symm index
  let k := chooseLastActive lp ret base J htop i
  exact generatedMiddleIntervals_views lp ret base J bought covered hbase i.val k.index
    k.below_top k.active k.next_reaches recipe encode hne

def actualMiddleInput
    (e : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (recipe : PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (encode : V → Nat) (oldLabels oldParents : List Nat) : MiddleInput where
  source := (retainedSegments lp ret encode).flatten
  intervals := (indexedMiddleIntervals lp ret base J bought covered hbase htop e.1 recipe).map
    (fun d => d.global encode)
  oldLabels := oldLabels
  oldParents := oldParents

theorem actualMiddleInput_valid
    (e : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (recipe : PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (encode : V → Nat) (oldLabels oldParents : List Nat) :
    let input := actualMiddleInput lp ret base J bought covered hbase htop e recipe encode oldLabels oldParents
    ∀ d ∈ input.intervals, d.Valid input.source :=
  globalInputIntervals_valid _ encode

theorem actualMiddleInput_intervals_le
    (e : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (recipe : PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (encode : V → Nat) (oldLabels oldParents : List Nat) :
    (actualMiddleInput lp ret base J bought covered hbase htop e recipe encode oldLabels oldParents).intervals.length ≤ 3 := by
  simpa only [actualMiddleInput, List.length_map] using
    indexedMiddleIntervals_count lp ret base J bought covered hbase htop e.1 recipe

theorem actualMiddleInput_labels
    (e : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (recipe : PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (encode : V → Nat) (oldLabels oldParents : List Nat)
    (hne : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).source e ≠
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).target e) :
    (actualMiddleInput lp ret base J bought covered hbase htop e recipe encode oldLabels oldParents).labels =
      (recipe.middle (indexedPrefixArmSplits lp ret base J bought covered hbase htop e.1)).support.map encode := by
  dsimp only [actualMiddleInput, MiddleInput.labels]
  rw [expand_globalInputIntervals]
  exact indexedMiddleIntervals_views lp ret base J bought covered hbase htop e.1 recipe encode hne

theorem actualMiddleInput_count
    (e : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (recipe : PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (encode : V → Nat) (oldLabels oldParents : List Nat)
    (hne : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).source e ≠
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).target e) :
    (actualMiddleInput lp ret base J bought covered hbase htop e recipe encode oldLabels oldParents).count =
      (recipe.middle (indexedPrefixArmSplits lp ret base J bought covered hbase htop e.1)).support.length := by
  rw [← MiddleInput.labels_length, actualMiddleInput_labels lp ret base J bought covered hbase htop e recipe encode oldLabels oldParents hne,
    List.length_map]

theorem selected_middle_copy_cost_le_original
    (recipes : ∀ e, PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (hsimple : MergeForest.SelectedSimple
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).pointLinks selected)
    (encode : V → Nat) (oldLabels oldParents :
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link → List Nat) :
    (∑ e ∈ selected, middleCopyCost
      (actualMiddleInput lp ret base J bought covered hbase htop e (recipes e) encode (oldLabels e) (oldParents e))) ≤
        4800 * J ^ 2 * originalInputSize lp := by
  calc
    _ ≤ ∑ e ∈ selected, 400 *
        ((recipes e).middle (indexedPrefixArmSplits lp ret base J bought covered hbase htop e.1)).support.length := by
      apply Finset.sum_le_sum
      intro e he
      let input := actualMiddleInput lp ret base J bought covered hbase htop e (recipes e) encode (oldLabels e) (oldParents e)
      have hc := middleCopyCost_le_three input
        (actualMiddleInput_intervals_le lp ret base J bought covered hbase htop e (recipes e) encode (oldLabels e) (oldParents e))
      have hn := actualMiddleInput_count lp ret base J bought covered hbase htop e (recipes e) encode
        (oldLabels e) (oldParents e) (hsimple.nonloop e he)
      have hp : 1 ≤ ((recipes e).middle (indexedPrefixArmSplits lp ret base J bought covered hbase htop e.1)).support.length := by
        rw [SimpleGraph.Walk.length_support]
        omega
      change input.count = _ at hn
      rw [hn] at hc
      change middleCopyCost input ≤ 400 *
        ((recipes e).middle (indexedPrefixArmSplits lp ret base J bought covered hbase htop e.1)).support.length
      omega
    _ = 400 * ∑ e ∈ selected,
        ((recipes e).middle (indexedPrefixArmSplits lp ret base J bought covered hbase htop e.1)).support.length := by
      rw [Finset.mul_sum]
    _ ≤ 400 * (12 * J ^ 2 * originalInputSize lp) := Nat.mul_le_mul_left _
      (selected_middle_copies_le_original lp ret base J bought covered hbase htop recipes selected)
    _ = _ := by ring

end BuyAtBulkTight.Execution.CenterPrefix
