import BuyAtBulkTight.Rounding.RetainedInstance
import BuyAtBulkTight.Rounding.BuyingLevels
import BuyAtBulkTight.Rounding.CenterArms
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Prod

/-!
# Generating and scanning the active endpoint rows

At level `j` there is one row for each endpoint of each request whose
cheapest retained path costs more than the threshold.  The rows are sorted
by their actual retained length cutoff before the center scan is executed.
-/

noncomputable section
namespace BuyAtBulkTight.Rounding

open BuyAtBulkTight.Packing
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : ℕ} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i) (base : ℝ)

abbrev ActiveRow (j : ℕ) :=
  {i : Fin h // buyingLevel base j < lp.pathBuying i (ret i).chosen} × Bool

instance activeRowFintype (j : ℕ) : Fintype (ActiveRow lp ret base j) := by
  classical
  infer_instance

def activeSource {j : ℕ} (r : ActiveRow lp ret base j) : V :=
  if r.2 then lp.target r.1.val else lp.source r.1.val

def activeTarget {j : ℕ} (r : ActiveRow lp ret base j) : V :=
  if r.2 then lp.source r.1.val else lp.target r.1.val

def activePaths {j : ℕ} (r : ActiveRow lp ret base j) : Finset (P r.1.val) := (ret r.1.val).paths

def activeFlow {j : ℕ} (r : ActiveRow lp ret base j) : P r.1.val → ℝ := lp.flow r.1.val

def activeWalk {j : ℕ} (r : ActiveRow lp ret base j) (p : P r.1.val) :
    G.Walk (activeSource lp ret base r) (activeTarget lp ret base r) := by
  rcases r with ⟨i, side⟩
  cases side
  · exact (lp.path i.val p).val
  · exact (lp.path i.val p).val.reverse

def activeAllowance {j : ℕ} (r : ActiveRow lp ret base j) : ℝ := (ret r.1.val).cutoff

def activeMarks (j : ℕ) : ActiveRow lp ret base j → Finset V :=
  rowMarks (activePaths lp ret base) (activeSource lp ret base) (activeTarget lp ret base)
    (activeWalk lp ret base) lp.buying (buyingLevel base j)

def sortedRows (j : ℕ) : List (ActiveRow lp ret base j) := by
  classical
  exact (Finset.univ : Finset (ActiveRow lp ret base j)).toList.mergeSort
    (fun r s => activeAllowance lp ret base r ≤ activeAllowance lp ret base s)

theorem sortedRows_pairwise (j : ℕ) :
    (sortedRows lp ret base j).Pairwise (fun r s =>
      activeAllowance lp ret base r ≤ activeAllowance lp ret base s) := by
  classical
  let rel : ActiveRow lp ret base j → ActiveRow lp ret base j → Prop :=
    fun r s => activeAllowance lp ret base r ≤ activeAllowance lp ret base s
  let : IsTrans (ActiveRow lp ret base j) rel := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
  let : Std.Total rel := ⟨fun _ _ => le_total _ _⟩
  exact List.pairwise_mergeSort' rel (Finset.univ : Finset (ActiveRow lp ret base j)).toList

theorem mem_sortedRows (j : ℕ) (r : ActiveRow lp ret base j) : r ∈ sortedRows lp ret base j := by
  classical
  simp [sortedRows]

theorem sortedRows_nodup (j : ℕ) : (sortedRows lp ret base j).Nodup := by
  classical
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem sortedRows_length_le (j : ℕ) : (sortedRows lp ret base j).length ≤ 2 * h := by
  classical
  have hcard : Fintype.card {i : Fin h // buyingLevel base j < lp.pathBuying i (ret i).chosen} ≤ h := by
    simpa using Fintype.card_subtype_le (fun i : Fin h => buyingLevel base j < lp.pathBuying i (ret i).chosen)
  simp only [sortedRows, List.length_mergeSort, Finset.length_toList, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool]
  omega

theorem activeAllowance_nonneg {j : ℕ} (r : ActiveRow lp ret base j) :
    0 ≤ activeAllowance lp ret base r := (ret r.1.val).cutoff_nonneg

theorem activeSource_buying {j : ℕ} (r : ActiveRow lp ret base j) :
    lp.buying (activeSource lp ret base r) = 0 := by
  rcases r with ⟨i, side⟩
  cases side
  · exact lp.source_buying i.val
  · exact lp.target_buying i.val

theorem activeSource_length {j : ℕ} (r : ActiveRow lp ret base j) :
    lp.length (activeSource lp ret base r) = 0 := by
  rcases r with ⟨i, side⟩
  cases side
  · exact lp.source_length i.val
  · exact lp.target_length i.val

theorem activeWalk_nodup {j : ℕ} (r : ActiveRow lp ret base j) (p : P r.1.val) :
    (activeWalk lp ret base r p).support.Nodup := by
  rcases r with ⟨i, side⟩
  cases side
  · exact (lp.path i.val p).property.support_nodup
  · exact (lp.path i.val p).property.reverse.support_nodup

theorem activeWalk_length {j : ℕ} (r : ActiveRow lp ret base j) (p : P r.1.val)
    (hp : p ∈ activePaths lp ret base r) :
    walkCost lp.length (activeWalk lp ret base r p) ≤ activeAllowance lp ret base r := by
  rcases r with ⟨i, side⟩
  cases side
  · exact (ret i.val).path_length_le hp
  · exact (ret i.val).reverse_length_le hp

theorem activeWalk_buying {j : ℕ} (r : ActiveRow lp ret base j) (p : P r.1.val)
    (hp : p ∈ activePaths lp ret base r) :
    buyingLevel base j ≤ walkCost lp.buying (activeWalk lp ret base r p) := by
  rcases r with ⟨i, side⟩
  cases side
  · exact (ret i.val).path_buying_ge i.property.le hp
  · exact (ret i.val).reverse_buying_ge i.property.le hp

theorem active_mass {j : ℕ} (r : ActiveRow lp ret base j) :
    ρ ≤ ∑ p ∈ activePaths lp ret base r, activeFlow lp ret base r p := (ret r.1.val).mass_ge

theorem active_capacity {j : ℕ} (r : ActiveRow lp ret base j) (v : V) :
    resourceLoad (activePaths lp ret base r) (activeFlow lp ret base r)
      (fun p => (activeWalk lp ret base r p).support.toFinset) v ≤ lp.opening v := by
  rcases r with ⟨i, side⟩
  cases side
  · exact (ret i.val).capacity v
  · exact (ret i.val).reverse_capacity v

def levelCenters (j : ℕ) : List (ActiveRow lp ret base j) :=
  selectCenters (activeMarks lp ret base j) lp.opening (ρ / 21) (sortedRows lp ret base j) ∅

/-- The packing bound is now attached to the scan actually generated
from the retained LP paths. -/
theorem levelCenters_packing (hρ : 0 < ρ) (hbase : 0 < base) (j : ℕ) :
    ((levelCenters lp ret base j).length : ℝ) * buyingLevel base j ≤
      (21 / (20 * ρ)) * ∑ v, min (lp.buying v) (buyingLevel base j) * lp.opening v := by
  exact center_packing (activePaths lp ret base) (fun r p => (activeWalk lp ret base r p).support)
    (activeFlow lp ret base) lp.buying lp.opening (buyingLevel base j) ρ
    (fun r p => lp.flow_nonneg r.1.val p) lp.buying_nonneg lp.opening_nonneg
    (buyingLevel_pos hbase j) hρ (fun r p _ => activeWalk_nodup lp ret base r p)
    (activeWalk_buying lp ret base) (active_mass lp ret base) (active_capacity lp ret base)
    (sortedRows lp ret base j)

end BuyAtBulkTight.Rounding
