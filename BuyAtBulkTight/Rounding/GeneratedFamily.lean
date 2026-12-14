import BuyAtBulkTight.Rounding.CenterConstruction
import BuyAtBulkTight.Rounding.CenterPaths

/-!
# Request trees generated from the chosen center assignments

The inputs are the raw path LP, retained quantile choices derived from it,
and the common cover of the scans.  All arm and link data used by the
tree-family interface are constructed from those inputs.
-/

noncomputable section
namespace BuyAtBulkTight.Rounding

open BuyAtBulkTight.Packing BuyAtBulkTight.Spanner

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i) (base : ℝ) (J : ℕ)

def requestRow (hbase : 0 ≤ base) (i : Fin h) (k : ℕ)
    (hactive : buyingLevel base k < lp.pathBuying i (ret i).chosen)
    (j : Fin (k + 1)) (side : Bool) : ActiveRow lp ret base j.val :=
  (⟨i, (buyingLevel_mono hbase (Nat.le_of_lt_succ j.isLt)).trans_lt hactive⟩, side)

/-- Construct all centers, arms, labels, and middle paths of one request
whose last active buying level has already been found. -/
def generatedRequestData (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (i : Fin h) (k : ℕ) (hk : k < J)
    (hactive : buyingLevel base k < lp.pathBuying i (ret i).chosen)
    (hupper : lp.pathBuying i (ret i).chosen ≤ 4 * buyingLevel base k) :
    RequestCenterData G (ChosenCenter lp ret base J)
      (centerRepresentative lp ret base J) (centerPrice lp ret base J)
      (centerAllowance lp ret base J) (residualPrice lp.buying bought) lp.length base := by
  let level : Fin (k + 1) → Fin J := fun j => ⟨j.val, by omega⟩
  let row := requestRow lp ret base hbase i k hactive
  let arm := fun (side : Bool) (j : Fin (k + 1)) =>
    chooseAssignedArm lp ret base J bought covered hbase (level j) (row j side)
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
    source_allowance := ?_
    target_allowance := ?_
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
  · intro j; exact (arm false j).allowance_le
  · intro j; exact (arm true j).allowance_le
  · exact (walkCost_mono (residualPrice lp.buying bought) lp.buying
      (residualPrice_le lp.buying bought lp.buying_nonneg) _).trans hupper

abbrev IndirectRequest := {i : Fin h // base < lp.pathBuying i (ret i).chosen}

instance indirectRequestFintype : Fintype (IndirectRequest lp ret base) := by
  classical
  infer_instance

structure LastActiveLevel (i : IndirectRequest lp ret base) where
  index : ℕ
  below_top : index < J
  active : buyingLevel base index < lp.pathBuying i.val (ret i.val).chosen
  next_reaches : lp.pathBuying i.val (ret i.val).chosen ≤ 4 * buyingLevel base index

def chooseLastActive (htop : ∀ i, lp.pathBuying i (ret i).chosen ≤ buyingLevel base J)
    (i : IndirectRequest lp ret base) : LastActiveLevel lp ret base J i :=
  Classical.choice (by
    obtain ⟨k, hk, hactive, hupper, _⟩ := exists_last_buying_level base
      (lp.pathBuying i.val (ret i.val).chosen) J i.property (htop i.val)
    exact ⟨⟨k, hk, hactive, hupper⟩⟩)

def indexedRequestData (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (htop : ∀ i, lp.pathBuying i (ret i).chosen ≤ buyingLevel base J) :
    Fin (Fintype.card (IndirectRequest lp ret base)) →
      RequestCenterData G (ChosenCenter lp ret base J)
        (centerRepresentative lp ret base J) (centerPrice lp ret base J)
        (centerAllowance lp ret base J) (residualPrice lp.buying bought) lp.length base := by
  intro index
  let i := (Fintype.equivFin (IndirectRequest lp ret base)).symm index
  let k := chooseLastActive lp ret base J htop i
  exact generatedRequestData lp ret base J bought covered hbase i.val k.index
    k.below_top k.active k.next_reaches

/-- The complete occurrence-indexed family is generated from the scans
and the common cover, with no spanner conclusion assumed. -/
def generatedTreeFamily (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (htop : ∀ i, lp.pathBuying i (ret i).chosen ≤ buyingLevel base J) :
    TreeFamily (ChosenCenter lp ret base J) :=
  requestTreeFamily (indexedRequestData lp ret base J bought covered hbase htop)

theorem generatedTreeFamily_realizations (bought : Finset V)
    (covered : CoversScans lp ret base J bought) (hbase : 0 ≤ base)
    (htop : ∀ i, lp.pathBuying i (ret i).chosen ≤ buyingLevel base J)
    (e : (generatedTreeFamily lp ret base J bought covered hbase htop).Link) :
    ∃ w : G.Walk
        (centerRepresentative lp ret base J ((generatedTreeFamily lp ret base J bought covered hbase htop).source e))
        (centerRepresentative lp ret base J ((generatedTreeFamily lp ret base J bought covered hbase htop).target e)),
      walkCost (residualPrice lp.buying bought) w ≤
        (generatedTreeFamily lp ret base J bought covered hbase htop).bottleneck (centerPrice lp ret base J) e ∧
      walkCost lp.length w ≤
        centerAllowance lp ret base J ((generatedTreeFamily lp ret base J bought covered hbase htop).source e) +
        3 * (generatedTreeFamily lp ret base J bought covered hbase htop).label e.1 +
        centerAllowance lp ret base J ((generatedTreeFamily lp ret base J bought covered hbase htop).target e) := by
  apply requestTreeFamily_links (indexedRequestData lp ret base J bought covered hbase htop) hbase
    (residualPrice_nonneg lp.buying bought lp.buying_nonneg) lp.length_nonneg
    (centerAllowance_nonneg lp ret base J)
  · intro c
    exact le_antisymm ((residualPrice_le lp.buying bought lp.buying_nonneg _).trans
      (le_of_eq (centerRepresentative_buying lp ret base J c)))
      (residualPrice_nonneg lp.buying bought lp.buying_nonneg _)
  · exact centerRepresentative_length lp ret base J

end BuyAtBulkTight.Rounding
