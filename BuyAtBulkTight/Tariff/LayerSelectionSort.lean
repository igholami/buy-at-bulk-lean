import BuyAtBulkTight.Tariff.RationalLayerThreshold
import Mathlib.Data.List.MinMax

/-! Executable selection sorting for rational throughput values. The helper
selects an actual largest remaining entry and erases that one occurrence.
Its mathematical output agrees with the sorted layer values, including ties.
The machine scan and its instruction count are separate modules. -/

set_option autoImplicit false
namespace BuyAtBulkTight.Tariff.LayerSelection

variable {α : Type} [DecidableEq α]

def selectAux (z : α → ℚ) : ℕ → List α → List α
  | 0, _ => []
  | fuel+1, input =>
    match input.argmax z with
    | none => []
    | some best => best :: selectAux z fuel (input.erase best)

def select (z : α → ℚ) (input : List α) : List α := selectAux z input.length input

theorem selectAux_perm (z : α → ℚ) (fuel : ℕ) (input : List α)
    (enough : input.length ≤ fuel) : (selectAux z fuel input).Perm input := by
  induction fuel generalizing input with
  | zero =>
    have empty : input = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [empty, selectAux]
    exact List.Perm.refl _
  | succ fuel induction =>
    cases chosen : input.argmax z with
    | none =>
      have empty : input = [] := List.argmax_eq_none.mp chosen
      subst input
      simp only [selectAux, List.argmax_nil]
      exact List.Perm.refl _
    | some best =>
      have selected : best ∈ input.argmax z := by rw [chosen]; rfl
      have member : best ∈ input := List.argmax_mem selected
      have shorter : (input.erase best).length ≤ fuel := by
        have erased := List.length_erase_of_mem member
        omega
      have tail := induction (input.erase best) shorter
      simp only [selectAux, chosen]
      exact (List.Perm.cons best tail).trans (List.perm_cons_erase member).symm

theorem select_perm (z : α → ℚ) (input : List α) : (select z input).Perm input :=
  selectAux_perm z input.length input le_rfl

theorem selectAux_sorted (z : α → ℚ) (fuel : ℕ) (input : List α)
    (enough : input.length ≤ fuel) : (selectAux z fuel input).Pairwise (fun a b => z b ≤ z a) := by
  induction fuel generalizing input with
  | zero => exact List.Pairwise.nil
  | succ fuel induction =>
    cases chosen : input.argmax z with
    | none => simp only [selectAux, chosen]; exact List.Pairwise.nil
    | some best =>
      have selected : best ∈ input.argmax z := by rw [chosen]; rfl
      have member := List.argmax_mem selected
      have shorter : (input.erase best).length ≤ fuel := by
        have erased := List.length_erase_of_mem member
        omega
      simp only [selectAux, chosen, List.pairwise_cons]
      refine ⟨?_, induction (input.erase best) shorter⟩
      intro a occurs
      have remaining := (selectAux_perm z fuel (input.erase best) shorter).mem_iff.mp occurs
      exact List.le_of_mem_argmax (List.mem_of_mem_erase remaining) selected

theorem select_sorted (z : α → ℚ) (input : List α) :
    (select z input).Pairwise (fun a b => z b ≤ z a) :=
  selectAux_sorted z input.length input le_rfl

def orderedIndices {h : ℕ} (z : Fin h → ℚ) : List (Fin h) := select z (List.finRange h)
def orderedValues {h : ℕ} (z : Fin h → ℚ) : List ℚ := (orderedIndices z).map z

theorem orderedIndices_perm {h : ℕ} (z : Fin h → ℚ) :
    (orderedIndices z).Perm (List.finRange h) := select_perm z _

theorem orderedIndices_nodup {h : ℕ} (z : Fin h → ℚ) :
    (orderedIndices z).Nodup := (orderedIndices_perm z).nodup_iff.mpr (List.nodup_finRange h)

theorem orderedIndices_length {h : ℕ} (z : Fin h → ℚ) :
    (orderedIndices z).length = h := by
  rw [(orderedIndices_perm z).length_eq, List.length_finRange]

theorem orderedValues_eq {h : ℕ} (z : Fin h → ℚ) :
    orderedValues z = List.ofFn (fun j => z (rationalLayerOrder z j)) := by
  have permutation : (orderedValues z).Perm (List.ofFn z) := by
    have mapped := (orderedIndices_perm z).map z
    simpa only [orderedValues, ← List.ofFn_eq_map] using mapped
  have sorted := select_sorted z (List.finRange h)
  have valuesSorted : (orderedValues z).Pairwise (fun a b => b ≤ a) := by
    simpa only [orderedValues, orderedIndices, List.pairwise_map] using sorted
  have targetSorted : (List.ofFn (fun j => z (rationalLayerOrder z j))).Pairwise
      (fun a b => b ≤ a) := (RationalCopies.layerOrder_antitone z).sortedGE_ofFn.pairwise
  exact (permutation.trans ((rationalLayerOrder z).ofFn_comp_perm z).symm).eq_of_pairwise'
    valuesSorted targetSorted

theorem orderedValues_get {h : ℕ} (z : Fin h → ℚ) (j : Fin h) :
    (orderedValues z)[j.val]? = some (rationalAt z j.val) := by
  rw [orderedValues_eq]
  simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, RationalCopies.at_layer]

end BuyAtBulkTight.Tariff.LayerSelection

#print axioms BuyAtBulkTight.Tariff.LayerSelection.orderedValues_eq
