import BuyAtBulkTight.Execution.ActualPrivatePlans
import BuyAtBulkTight.Execution.ActualMiddlePlans
import BuyAtBulkTight.Execution.PhysicalAssemblyMachine

/-!
# Actual original-input size bounds for the composed physical constructor

The center paths and selected-middle intervals are the saved rounding recipes.
All complete retained tails are included in the physical size and operation
bounds. Endpoint arrays still have their explicit producer obligation; this is
the refinement and complete cost of the physical constructor on those arrays,
not a substitute for the parameter, center, and spanner producer.
-/

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open BuyAtBulkTight.Rounding BuyAtBulkTight.Spanner
open BuyAtBulkTight.Execution.CompactIntervals BuyAtBulkTight.Execution.PhysicalForest

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : Nat} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i) (base : ℝ) (J : Nat)
    (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (htop : ∀ i, lp.pathBuying i (ret i).chosen ≤ buyingLevel base J)

def actualAssemblyInput
    (recipes : ∀ e, PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (encode : V → Nat)
    (left right : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link → Nat)
    (buffers : AssemblyInput (ChosenCenter lp ret base J)
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link) :
    AssemblyInput (ChosenCenter lp ret base J)
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link :=
  { buffers with
    source := (retainedSegments lp ret encode).flatten
    centers := fullCenterPlans lp ret base J encode
    middles := actualMiddlePlans lp ret base J bought covered hbase htop recipes selected encode left right }

theorem actualAssemblyInput_vertices_le
    (recipes : ∀ e, PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (hsimple : MergeForest.SelectedSimple
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).pointLinks selected)
    (encode : V → Nat)
    (left right : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link → Nat)
    (buffers : AssemblyInput (ChosenCenter lp ret base J)
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link) :
    let input := actualAssemblyInput lp ret base J bought covered hbase htop recipes selected encode left right buffers
    privateVertexCount input.centers + middleVertexCount input.middles ≤
      4 * J * originalInputSize lp + 12 * J ^ 2 * originalInputSize lp := by
  have hp := fullCenterPlans_vertices_le lp ret base J encode
  have hm := actualMiddlePlans_vertices_le lp ret base J bought covered hbase htop recipes selected hsimple encode left right
  dsimp only [actualAssemblyInput]
  omega

theorem actualAssemblyInput_cost_le
    (recipes : ∀ e, PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (hsimple : MergeForest.SelectedSimple
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).pointLinks selected)
    (encode : V → Nat)
    (left right : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link → Nat)
    (buffers : AssemblyInput (ChosenCenter lp ret base J)
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link) :
    assemblyCost (actualAssemblyInput lp ret base J bought covered hbase htop recipes selected encode left right buffers) ≤
      2400 * J * originalInputSize lp + 9000 * J ^ 2 * originalInputSize lp + 400 := by
  have hp := actualPrivateInput_cost_le lp ret base J encode buffers.oldPrivateLabels buffers.oldPrivateParents
    buffers.oldStarts buffers.oldRoots
  have hm := actualMiddlePlans_cost_le lp ret base J bought covered hbase htop recipes selected hsimple encode left right
  dsimp only [assemblyCost, actualAssemblyInput, AssemblyInput.privateInput, actualPrivateInput] at hp ⊢
  omega

end BuyAtBulkTight.Execution.CenterPrefix
