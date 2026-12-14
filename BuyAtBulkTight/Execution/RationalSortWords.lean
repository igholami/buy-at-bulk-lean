import BuyAtBulkTight.Execution.RationalSortKeys
import Mathlib.Data.Nat.Log

/-!
# Polynomial encoded-input bit bounds for denominator-cleared sort keys

Every input integer is charged its binary width. The product of denominators and
all packed keys fit a word whose width is linear in this encoded input length.
This deliberately uses the wider-word arithmetic model of Section 10. It does not
claim that these keys fit Section 13's logarithmic machine words.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open BuyAtBulkTight.Execution.OccurrenceKeys

def binaryWidth (n : Nat) : Nat := Nat.log 2 n + 1

theorem binaryWidth_pos (n : Nat) : 0 < binaryWidth n := by unfold binaryWidth; omega

theorem lt_binaryWidth (n : Nat) : n < 2 ^ binaryWidth n :=
  Nat.lt_pow_succ_log_self (by decide) n

def listBits (xs : List Nat) : Nat := (xs.map binaryWidth).sum

def inputBits (qs : List Fraction) : Nat := listBits (numerators qs) + listBits (denominators qs)

def rationalSortWordSize (qs : List Fraction) : Nat := inputBits qs + qs.length + 8

theorem member_le_sum {xs : List Nat} {x : Nat} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have hh := ih hx
      simp only [List.sum_cons]
      omega

theorem listBits_ge_length (xs : List Nat) : xs.length ≤ listBits xs := by
  induction xs with
  | nil => simp [listBits]
  | cons x xs ih =>
    have hx := binaryWidth_pos x
    simp only [listBits, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem member_lt_bits {xs : List Nat} {x : Nat} (hx : x ∈ xs) : x < 2 ^ listBits xs := by
  have hw : binaryWidth x ≤ listBits xs := member_le_sum (List.mem_map.mpr ⟨x, hx, rfl⟩)
  exact (lt_binaryWidth x).trans_le (Nat.pow_le_pow_right (by decide) hw)

theorem product_le_bits (xs : List Nat) : xs.prod ≤ 2 ^ listBits xs := by
  induction xs with
  | nil => simp [listBits]
  | cons x xs ih =>
    simp only [List.prod_cons, listBits, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (lt_binaryWidth x).le ih

theorem commonDenominator_le_bits (qs : List Fraction) :
    commonDenominator qs ≤ 2 ^ listBits (denominators qs) := product_le_bits _

theorem scaled_lt_bits {qs : List Fraction} {q : Fraction} (hq : q ∈ qs) :
    scaled qs q < 2 ^ inputBits qs := by
  have hn := member_lt_bits (List.mem_map.mpr ⟨q, hq, rfl⟩ : q.numerator ∈ numerators qs)
  have hd := commonDenominator_le_bits qs
  calc
    scaled qs q ≤ q.numerator * commonDenominator qs :=
      Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    _ ≤ q.numerator * 2 ^ listBits (denominators qs) := Nat.mul_le_mul_left _ hd
    _ < 2 ^ listBits (numerators qs) * 2 ^ listBits (denominators qs) :=
      Nat.mul_lt_mul_of_pos_right hn (by positivity)
    _ = _ := by rw [← pow_add]; rfl

theorem scaled_mem_lt_bits {qs : List Fraction} {x : Nat} (hx : x ∈ scaledList qs) :
    x < 2 ^ inputBits qs := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  exact scaled_lt_bits hq

theorem rational_key_capacity (qs : List Fraction) :
    (2 ^ inputBits qs + 1) * (qs.length + 1) < 2 ^ rationalSortWordSize qs := by
  have hleft : 2 ^ inputBits qs + 1 ≤ 2 ^ (inputBits qs + 1) := by
    rw [pow_succ]
    have hp : 0 < 2 ^ inputBits qs := by positivity
    omega
  have hright : qs.length + 1 < 2 ^ (qs.length + 1) := Nat.lt_two_pow_self
  have hh := Nat.mul_lt_mul_of_pos_left hright (show 0 < 2 ^ (inputBits qs + 1) by positivity)
  have hm := Nat.mul_le_mul_right (qs.length + 1) hleft
  have he : 2 ^ (inputBits qs + 1) * 2 ^ (qs.length + 1) ≤ 2 ^ rationalSortWordSize qs := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold rationalSortWordSize; omega)
  exact (hm.trans_lt hh).trans_le he

theorem rational_records_fit (qs : List Fraction) :
    commonDenominator qs < 2 ^ rationalSortWordSize qs ∧
      (∀ q ∈ qs, scaled qs q < 2 ^ rationalSortWordSize qs) ∧
      (∀ k ∈ recordKeys qs, k < 2 ^ rationalSortWordSize qs) := by
  have hc := rational_key_capacity qs
  have hp : 0 < 2 ^ inputBits qs := by positivity
  have hd := commonDenominator_le_bits qs
  have hdi : 2 ^ listBits (denominators qs) ≤ 2 ^ inputBits qs :=
    Nat.pow_le_pow_right (by decide) (by unfold inputBits; omega)
  have hb : 2 ^ inputBits qs < (2 ^ inputBits qs + 1) * (qs.length + 1) := by nlinarith
  refine ⟨(hd.trans hdi).trans_lt (hb.trans hc), ?_, ?_⟩
  · intro q hq
    exact (scaled_lt_bits hq).trans (hb.trans hc)
  · intro k hk
    have hh := sorted_keys_bound (xs := scaledList qs) (maximum := 2 ^ inputBits qs)
      (fun x hx => (scaled_mem_lt_bits hx).le) k hk
    simp only [scaledList_length] at hh
    exact hh.trans hc

theorem rational_address_capacity (qs : List Fraction) :
    64 * (qs.length + 1) < 2 ^ rationalSortWordSize qs := by
  have hh : qs.length + 1 < 2 ^ (qs.length + 1) := Nat.lt_two_pow_self
  have hm := Nat.mul_lt_mul_of_pos_left hh (by decide : 0 < (64 : Nat))
  have he : 64 * 2 ^ (qs.length + 1) ≤ 2 ^ rationalSortWordSize qs := by
    rw [show (64 : Nat) = 2 ^ 6 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold rationalSortWordSize; omega)
  exact hm.trans_le he

theorem rationalSortWordSize_le_inputBits (qs : List Fraction) :
    rationalSortWordSize qs ≤ 2 * inputBits qs + 8 := by
  have hn := listBits_ge_length (numerators qs)
  have hlen : (numerators qs).length = qs.length := by simp [numerators]
  rw [hlen] at hn
  unfold rationalSortWordSize inputBits
  omega

end BuyAtBulkTight.Execution.ExactRational
