import BuyAtBulkTight.Execution.ActualMiddleInputs
import BuyAtBulkTight.Execution.MiddleForestMachine

/-!
# The global middle copier on the actual selected-link recipes

The input order is the selected-ID list. Every descriptor is an interval of the
original retained input array and comes from that exact link's saved arm recipe.
The cost theorem includes span calculation, all copying, both edge-end stores,
and the global caller. Producing these descriptor and endpoint input arrays from
the rounding computation is a separate producer contract.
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

def actualMiddlePlan
    (e : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (recipe : PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (encode : V → Nat) (left right : Nat) :
    MiddlePlan (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link where
  id := e
  intervals := (actualMiddleInput lp ret base J bought covered hbase htop e recipe encode [] []).intervals
  left := left
  right := right

def actualMiddlePlans
    (recipes : ∀ e, PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (encode : V → Nat)
    (left right : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link → Nat) :
    List (MiddlePlan (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link) :=
  selected.toList.map fun e => actualMiddlePlan lp ret base J bought covered hbase htop e (recipes e) encode (left e) (right e)

theorem actualMiddlePlans_ids
    (recipes : ∀ e, PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (encode : V → Nat)
    (left right : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link → Nat) :
    (actualMiddlePlans lp ret base J bought covered hbase htop recipes selected encode left right).map MiddlePlan.id =
      selected.toList := by
  simp [actualMiddlePlans, actualMiddlePlan, Function.comp_def]

theorem actualMiddlePlans_valid
    (recipes : ∀ e, PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (encode : V → Nat)
    (left right : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link → Nat) :
    ∀ d ∈ middleSlots (actualMiddlePlans lp ret base J bought covered hbase htop recipes selected encode left right),
      d.Valid (retainedSegments lp ret encode).flatten := by
  intro d hd
  obtain ⟨plan, hp, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact actualMiddleInput_valid lp ret base J bought covered hbase htop e (recipes e) encode [] [] d hd

theorem actualMiddlePlans_pieces
    (recipes : ∀ e, PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (encode : V → Nat)
    (left right : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link → Nat) :
    ∀ p ∈ actualMiddlePlans lp ret base J bought covered hbase htop recipes selected encode left right,
      p.intervals.length ≤ 3 := by
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact actualMiddleInput_intervals_le lp ret base J bought covered hbase htop e (recipes e) encode [] []

theorem actualMiddlePlans_vertices
    (recipes : ∀ e, PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (hsimple : MergeForest.SelectedSimple
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).pointLinks selected)
    (encode : V → Nat)
    (left right : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link → Nat) :
    middleVertexCount (actualMiddlePlans lp ret base J bought covered hbase htop recipes selected encode left right) =
      ∑ e ∈ selected,
        ((recipes e).middle (indexedPrefixArmSplits lp ret base J bought covered hbase htop e.1)).support.length := by
  rw [middleVertexCount_eq_sum]
  simp only [actualMiddlePlans, List.map_map, Function.comp_def, Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro e he
  exact actualMiddleInput_count lp ret base J bought covered hbase htop e (recipes e) encode [] [] (hsimple.nonloop e he)

theorem actualMiddlePlans_positive
    (recipes : ∀ e, PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (hsimple : MergeForest.SelectedSimple
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).pointLinks selected)
    (encode : V → Nat)
    (left right : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link → Nat) :
    ∀ p ∈ actualMiddlePlans lp ret base J bought covered hbase htop recipes selected encode left right,
      0 < total p.intervals := by
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  have hn := actualMiddleInput_count lp ret base J bought covered hbase htop e (recipes e) encode [] []
    (hsimple.nonloop e (by simpa using he))
  change 0 < (actualMiddleInput lp ret base J bought covered hbase htop e (recipes e) encode [] []).count
  rw [hn, SimpleGraph.Walk.length_support]
  omega

theorem actualMiddlePlans_vertices_le
    (recipes : ∀ e, PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (hsimple : MergeForest.SelectedSimple
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).pointLinks selected)
    (encode : V → Nat)
    (left right : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link → Nat) :
    middleVertexCount (actualMiddlePlans lp ret base J bought covered hbase htop recipes selected encode left right) ≤
      12 * J ^ 2 * originalInputSize lp := by
  rw [actualMiddlePlans_vertices lp ret base J bought covered hbase htop recipes selected hsimple]
  exact selected_middle_copies_le_original lp ret base J bought covered hbase htop recipes selected

theorem actualMiddlePlans_cost_le
    (recipes : ∀ e, PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (hsimple : MergeForest.SelectedSimple
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).pointLinks selected)
    (encode : V → Nat)
    (left right : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link → Nat) :
    middleForestCost (actualMiddlePlans lp ret base J bought covered hbase htop recipes selected encode left right) ≤
      9000 * J ^ 2 * originalInputSize lp + 100 := by
  have hc := middleForestCost_le_three _
    (actualMiddlePlans_pieces lp ret base J bought covered hbase htop recipes selected encode left right)
  have hl := middleVertexCount_ge_length _
    (actualMiddlePlans_positive lp ret base J bought covered hbase htop recipes selected hsimple encode left right)
  have hn := actualMiddlePlans_vertices_le lp ret base J bought covered hbase htop recipes selected hsimple encode left right
  nlinarith

end BuyAtBulkTight.Execution.CenterPrefix
