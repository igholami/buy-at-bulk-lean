import BuyAtBulkTight.Execution.CenterPrefixProvenance
import BuyAtBulkTight.Rounding.GeneratedFamily

/-!
# Request families retaining the actual center-prefix recipes

This is the existing request-family construction with the stronger arm producer.
Its projection has all the original buying, allowance, and length guarantees, while
the selected input paths and bought meeting marks remain available for the shared
physical forest. It does not assert an equality with a choice made through the
older, weaker arm interface.
-/

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing BuyAtBulkTight.Spanner

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : Nat} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i) (base : ℝ) (J : Nat)

def requestRecipeArm (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (i : Fin h) (k : Nat) (hk : k < J)
    (hactive : buyingLevel base k < lp.pathBuying i (ret i).chosen)
    (side : Bool) (j : Fin (k + 1)) :
    AssignedRecipeArm lp ret base J bought ⟨j.val, by omega⟩
      (requestRow lp ret base hbase i k hactive j side) :=
  chooseAssignedRecipeArm lp ret base J bought covered hbase ⟨j.val, by omega⟩
    (requestRow lp ret base hbase i k hactive j side)

def generatedPrefixRequestData (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (i : Fin h) (k : Nat) (hk : k < J)
    (hactive : buyingLevel base k < lp.pathBuying i (ret i).chosen)
    (hupper : lp.pathBuying i (ret i).chosen ≤ 4 * buyingLevel base k) :
    RequestCenterData G (ChosenCenter lp ret base J)
      (centerRepresentative lp ret base J) (centerPrice lp ret base J)
      (centerAllowance lp ret base J) (residualPrice lp.buying bought) lp.length base := by
  let arm := fun (side : Bool) (j : Fin (k + 1)) =>
    (requestRecipeArm lp ret base J bought covered hbase i k hk hactive side j).toAssignedArm
      lp ret base J
  refine {
    source := lp.source i
    target := lp.target i
    top := k
    label := (ret i).cutoff
    label_nonneg := (ret i).cutoff_nonneg
    sourceCenter := fun j => (arm false j).center
    targetCenter := fun j => (arm true j).center
    source_price := ?_
    target_price := ?_
    source_allowance := fun j => (arm false j).allowance_le
    target_allowance := fun j => (arm true j).allowance_le
    sourceArm := fun j => (arm false j).walk
    targetArm := fun j => (arm true j).walk
    sourceArm_buying := fun j => (arm false j).buying_le
    targetArm_buying := fun j => (arm true j).buying_le
    sourceArm_length := fun j => (arm false j).length_le
    targetArm_length := fun j => (arm true j).length_le
    middle := (lp.path i (ret i).chosen).val
    middle_buying := ?_
    middle_length := (ret i).chosen_length_le }
  · intro j
    unfold centerPrice
    rw [(arm false j).same_level]
  · intro j
    unfold centerPrice
    rw [(arm true j).same_level]
  · exact (walkCost_mono (residualPrice lp.buying bought) lp.buying
      (residualPrice_le lp.buying bought lp.buying_nonneg) _).trans hupper

theorem sourceArm_recipe (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (i : Fin h) (k : Nat) (hk : k < J)
    (hactive : buyingLevel base k < lp.pathBuying i (ret i).chosen)
    (hupper : lp.pathBuying i (ret i).chosen ≤ 4 * buyingLevel base k) (j : Fin (k + 1)) :
    (generatedPrefixRequestData lp ret base J bought covered hbase i k hk hactive hupper).sourceArm j =
      (requestRecipeArm lp ret base J bought covered hbase i k hk hactive false j).recipe.walk := rfl

theorem targetArm_recipe (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (i : Fin h) (k : Nat) (hk : k < J)
    (hactive : buyingLevel base k < lp.pathBuying i (ret i).chosen)
    (hupper : lp.pathBuying i (ret i).chosen ≤ 4 * buyingLevel base k) (j : Fin (k + 1)) :
    (generatedPrefixRequestData lp ret base J bought covered hbase i k hk hactive hupper).targetArm j =
      (requestRecipeArm lp ret base J bought covered hbase i k hk hactive true j).recipe.walk := rfl

def indexedPrefixRequestData (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (htop : ∀ i, lp.pathBuying i (ret i).chosen ≤ buyingLevel base J) :
    Fin (Fintype.card (IndirectRequest lp ret base)) →
      RequestCenterData G (ChosenCenter lp ret base J)
        (centerRepresentative lp ret base J) (centerPrice lp ret base J)
        (centerAllowance lp ret base J) (residualPrice lp.buying bought) lp.length base := by
  intro index
  let i := (Fintype.equivFin (IndirectRequest lp ret base)).symm index
  let k := chooseLastActive lp ret base J htop i
  exact generatedPrefixRequestData lp ret base J bought covered hbase i.val k.index
    k.below_top k.active k.next_reaches

def generatedPrefixTreeFamily (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (htop : ∀ i, lp.pathBuying i (ret i).chosen ≤ buyingLevel base J) :
    TreeFamily (ChosenCenter lp ret base J) :=
  requestTreeFamily (indexedPrefixRequestData lp ret base J bought covered hbase htop)

theorem generatedPrefixTreeFamily_realizations (bought : Finset V)
    (covered : CoversScans lp ret base J bought) (hbase : 0 ≤ base)
    (htop : ∀ i, lp.pathBuying i (ret i).chosen ≤ buyingLevel base J)
    (e : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link) :
    let F := generatedPrefixTreeFamily lp ret base J bought covered hbase htop
    ∃ walk : G.Walk (centerRepresentative lp ret base J (F.source e))
        (centerRepresentative lp ret base J (F.target e)),
      walkCost (residualPrice lp.buying bought) walk ≤ F.bottleneck (centerPrice lp ret base J) e ∧
      walkCost lp.length walk ≤ centerAllowance lp ret base J (F.source e) +
        3 * F.label e.1 + centerAllowance lp ret base J (F.target e) := by
  apply requestTreeFamily_links (indexedPrefixRequestData lp ret base J bought covered hbase htop)
    hbase (residualPrice_nonneg lp.buying bought lp.buying_nonneg) lp.length_nonneg
    (centerAllowance_nonneg lp ret base J)
  · intro c
    exact le_antisymm ((residualPrice_le lp.buying bought lp.buying_nonneg _).trans
      (le_of_eq (centerRepresentative_buying lp ret base J c)))
      (residualPrice_nonneg lp.buying bought lp.buying_nonneg _)
  · exact centerRepresentative_length lp ret base J

end BuyAtBulkTight.Execution.CenterPrefix
