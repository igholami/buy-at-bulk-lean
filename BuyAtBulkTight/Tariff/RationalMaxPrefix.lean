import BuyAtBulkTight.Tariff.RationalMaxStep
import BuyAtBulkTight.Tariff.LayerSelectionSort
import Mathlib.Data.List.TakeDrop

/-! Exact filtered-prefix semantics for the machine maximum scan. -/

set_option autoImplicit false
namespace BuyAtBulkTight.Tariff.RationalMachine.MaxScan

def available {h : ℕ} (used : Fin h → Bool) (processed : ℕ) : List (Fin h) :=
  ((List.finRange h).take processed).filter (fun i => !used i)

def selected {h : ℕ} (z : Fin h → ℚ) (used : Fin h → Bool) (processed : ℕ) : Option (Fin h) :=
  (available used processed).argmax z

theorem available_succ {h : ℕ} (used : Fin h → Bool) (j : Fin h) :
    available used (j.val+1) =
      if used j then available used j.val else available used j.val ++ [j] := by
  have head :=  List.take_concat_get' (List.finRange h) j.val
    (by simpa only [List.length_finRange] using j.isLt)
  have entry : (List.finRange h)[j.val]'(by simpa using j.isLt) = j := by simp
  rw [entry] at head
  unfold available
  rw [← head, List.filter_append]
  cases equation : used j <;> simp [equation]

theorem selected_zero {h : ℕ} (z : Fin h → ℚ) (used : Fin h → Bool) :
    selected z used 0 = none := by simp [selected, available]

theorem selected_succ {h : ℕ} (z : Fin h → ℚ) (used : Fin h → Bool) (j : Fin h) :
    selected z used (j.val+1) =
      if used j then selected z used j.val else choose z (selected z used j.val) j := by
  unfold selected
  rw [available_succ]
  cases used j <;> simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  rw [List.argmax_concat]
  cases (available used j.val).argmax z <;> rfl

theorem available_member {h : ℕ} (used : Fin h → Bool) (processed : ℕ) (i : Fin h)
    (member : i ∈ available used processed) : used i = false := by
  have flag := (List.mem_filter.mp member).2
  cases equation : used i <;> simp_all

theorem selected_unused {h : ℕ} (z : Fin h → ℚ) (used : Fin h → Bool) (processed : ℕ)
    (i : Fin h) (member : i ∈ selected z used processed) : used i = false :=
  available_member used processed i (List.argmax_mem member)

theorem selected_maximum {h : ℕ} (z : Fin h → ℚ) (used : Fin h → Bool)
    (best : Fin h) (chosen : best ∈ selected z used h) (i : Fin h) (unused : used i = false) :
    z i ≤ z best := by
  apply List.le_of_mem_argmax (l := available used h) (m := best) ?_ chosen
  have all : (List.finRange h).take h = List.finRange h :=
    List.take_of_length_le (by simp only [List.length_finRange]; rfl)
  simp [available, all, unused]

end BuyAtBulkTight.Tariff.RationalMachine.MaxScan
