import BuyAtBulkTight.Tariff.CloneTransportProgram
import Mathlib.Data.List.OfFn

/-! Finite scalar and address tapes for the compact clone-transport program.
The scalar tape consists of three scratch zeros, the proportion matrix,
and the original transport tensor. The address tape has a fixed 64-word
header followed by one parent index per clone. -/

set_option autoImplicit false
namespace BuyAtBulkTight.Tariff.RationalMachine.CloneTransport
open OAI.Optimization.LinearProgramming
open RAM

def pairWords {m n : ℕ} (f : Fin m → Fin n → ℚ) : List ℚ :=
  List.ofFn fun k : Fin (m*n) => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem pairWords_length {m n : ℕ} (f : Fin m → Fin n → ℚ) :
    (pairWords f).length = m*n := by simp [pairWords]

theorem pairWords_read {m n : ℕ} (f : Fin m → Fin n → ℚ) (i : Fin m) (a : Fin n) :
    (pairWords f)[i.val*n+a.val]? = some (f i a) := by
  have bound := pair_lt i.isLt a.isLt
  have index : (⟨i.val*n+a.val, bound⟩ : Fin (m*n)) = finProdFinEquiv (i,a) := by
    apply Fin.ext
    change i.val*n+a.val = a.val+n*i.val
    ac_rfl
  simp only [pairWords, List.getElem?_ofFn, bound, ↓reduceDIte, index, Equiv.symm_apply_apply]

def Data.flowRow (D : Data) (r : Fin (D.commodities*D.vertices)) (b : Fin D.vertices) : ℚ :=
  D.flow (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 b

def Data.scalarWords (D : Data) : List ℚ :=
  ([0,0,0] ++ pairWords D.proportion) ++ pairWords D.flowRow

def Data.header (D : Data) (j : Fin 64) : ℕ :=
  if j.val = 9 then D.vertices else if j.val = 10 then D.clones else
  if j.val = 11 then 64 else if j.val = 12 then 3 else
  if j.val = 13 then D.flowStart else if j.val = 14 then D.outputStart else
  if j.val = 15 then D.commodities else 0

def Data.addressWords (D : Data) : List ℕ :=
  List.ofFn D.header ++ List.ofFn (fun a : Fin D.clones => (D.parent a).val)

theorem Data.scalarWords_length (D : Data) : D.scalarWords.length = D.outputStart := by
  simp only [Data.scalarWords, List.length_append, List.length_cons, List.length_nil,
    pairWords_length, Data.outputStart, Data.flowStart]

theorem Data.addressWords_length (D : Data) : D.addressWords.length = 64+D.clones := by
  simp only [Data.addressWords, List.length_append, List.length_ofFn]

theorem prefix_read {α : Type} (pre words : List α) (j : ℕ) :
    (pre ++ words)[pre.length+j]? = words[j]? := by
  rw [List.getElem?_append_right (by omega)]
  simp

theorem middle_read {α : Type} (pre words suffix : List α) (j : ℕ) (bound : j < words.length) :
    (pre ++ words ++ suffix)[pre.length+j]? = words[j]? := by
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega), prefix_read]

theorem Data.proportion_word (D : Data) (i : Fin D.commodities) (a : Fin D.clones) :
    D.scalarWords[D.proportionAddress i a]? = some (D.proportion i a) := by
  have bound : i.val*D.clones+a.val < (pairWords D.proportion).length := by
    rw [pairWords_length]
    exact pair_lt i.isLt a.isLt
  have read := middle_read ([0,0,0] : List ℚ) (pairWords D.proportion) (pairWords D.flowRow)
    (i.val*D.clones+a.val) bound
  rw [pairWords_read] at read
  simpa only [Data.scalarWords, Data.proportionAddress,
    show ([0,0,0] : List ℚ).length = 3 from rfl, Nat.add_assoc] using read

theorem Data.flow_word (D : Data) (i : Fin D.commodities) (a b : Fin D.vertices) :
    D.scalarWords[D.flowAddress i a b]? = some (D.flow i a b) := by
  let row := finProdFinEquiv (i,a)
  have row_index : row.val = i.val*D.vertices+a.val := by
    change a.val+D.vertices*i.val = i.val*D.vertices+a.val
    ac_rfl
  have word := pairWords_read D.flowRow row b
  simp only [Data.flowRow, row, Equiv.symm_apply_apply] at word
  have read := prefix_read (([0,0,0] : List ℚ) ++ pairWords D.proportion) (pairWords D.flowRow)
    (row.val*D.vertices+b.val)
  rw [word] at read
  simpa only [Data.scalarWords, Data.flowAddress, Data.flowStart, List.length_append,
    show ([0,0,0] : List ℚ).length = 3 from rfl,
    pairWords_length, row_index, Nat.add_assoc] using read

theorem Data.parent_word (D : Data) (a : Fin D.clones) :
    D.addressWords[64+a.val]? = some (D.parent a).val := by
  have read := prefix_read (List.ofFn D.header)
    (List.ofFn (fun a : Fin D.clones => (D.parent a).val)) a.val
  simpa only [Data.addressWords, List.length_ofFn, List.getElem?_ofFn, a.isLt, ↓reduceDIte] using read

theorem Data.header_word (D : Data) (j : Fin 64) :
    D.addressWords[j.val]? = some (D.header j) := by
  unfold Data.addressWords
  rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using j.isLt)]
  simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte]

theorem Data.address_bound (D : Data) (word : ℕ) (member : word ∈ D.addressWords) :
    word ≤ D.addressBound := by
  simp only [Data.addressWords, List.mem_append, List.mem_ofFn] at member
  rcases member with ⟨j, rfl⟩ | ⟨a, rfl⟩
  · unfold Data.header
    split_ifs <;> dsimp [Data.addressBound, Data.outputStart, Data.flowStart] <;> omega
  · exact (D.parent a).isLt.le.trans D.size_bounds.2.1

theorem Data.scalar_bound (D : Data) (B : ℕ)
    (proportions : ∀ i a, ratBits (D.proportion i a) ≤ B)
    (flows : ∀ i a b, ratBits (D.flow i a b) ≤ B)
    (word : ℚ) (member : word ∈ D.scalarWords) : ratBits word ≤ 3+10*B := by
  simp only [Data.scalarWords, List.mem_append] at member
  rcases member with (zero | proportion) | flow
  · have equal : word = 0 := by simpa using zero
    rw [equal, show ratBits (0 : ℚ) = 3 by decide]
    omega
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp proportion
    exact (proportions _ _).trans (by omega)
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp flow
    exact (flows _ _ _).trans (by omega)

end BuyAtBulkTight.Tariff.RationalMachine.CloneTransport
