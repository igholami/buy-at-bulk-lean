import BuyAtBulkTight.Execution.OccurrenceKeys
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Exact nonnegative rational record order by integer keys

The common denominator is the product of the supplied positive denominators.
Scaling is exact, including unreduced fractions. The low part of each packed key
is its original record index, so sorting retains all records and resolves equal
values by their original order. This is intended for Section 10's arithmetic model
with polynomial-size words, not the logarithmic-word claim of Section 13.
-/

namespace BuyAtBulkTight.Execution.ExactRational

open BuyAtBulkTight.Execution.OccurrenceKeys

structure Fraction where
  numerator : Nat
  denominator : Nat
  positive : 0 < denominator

instance : Inhabited Fraction := ⟨⟨0, 1, by decide⟩⟩

def Fraction.value (q : Fraction) : ℚ := q.numerator / q.denominator

theorem Fraction.value_nonneg (q : Fraction) : 0 ≤ q.value := by
  unfold Fraction.value
  positivity

def numerators (qs : List Fraction) : List Nat := qs.map Fraction.numerator
def denominators (qs : List Fraction) : List Nat := qs.map Fraction.denominator
def commonDenominator (qs : List Fraction) : Nat := (denominators qs).prod

theorem positive_product {ds : List Nat} (hpos : ∀ d ∈ ds, 0 < d) : 0 < ds.prod := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simpa only [List.prod_cons] using Nat.mul_pos (hpos d (by simp)) (ih (fun e he => hpos e (by simp [he])))

theorem member_dvd_product {ds : List Nat} {d : Nat} (hd : d ∈ ds) : d ∣ ds.prod := by
  induction ds with
  | nil => simp at hd
  | cons e ds ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hd) _

theorem product_take_le {ds : List Nat} (hpos : ∀ d ∈ ds, 0 < d) (i : Nat) :
    (ds.take i).prod ≤ ds.prod := by
  have ht := positive_product (ds := ds.drop i) (fun d hd => hpos d (List.mem_of_mem_drop hd))
  calc
    (ds.take i).prod ≤ (ds.take i).prod * (ds.drop i).prod := Nat.le_mul_of_pos_right _ ht
    _ = ds.prod := by rw [← List.prod_append, List.take_append_drop]

theorem commonDenominator_pos (qs : List Fraction) : 0 < commonDenominator qs := by
  apply positive_product
  intro d hd
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
  exact q.positive

theorem denominator_dvd {qs : List Fraction} {q : Fraction} (hq : q ∈ qs) :
    q.denominator ∣ commonDenominator qs :=
  member_dvd_product (List.mem_map.mpr ⟨q, hq, rfl⟩)

def scaled (qs : List Fraction) (q : Fraction) : Nat :=
  q.numerator * (commonDenominator qs / q.denominator)

theorem scaled_cast {qs : List Fraction} {q : Fraction} (hq : q ∈ qs) :
    (scaled qs q : ℚ) = commonDenominator qs * q.value := by
  unfold scaled Fraction.value
  rw [Nat.cast_mul, Nat.cast_div_charZero (denominator_dvd hq)]
  ring

theorem scaled_order {qs : List Fraction} {q r : Fraction} (hq : q ∈ qs) (hr : r ∈ qs) :
    scaled qs q ≤ scaled qs r ↔ q.value ≤ r.value := by
  have hpos : (0 : ℚ) < commonDenominator qs := by exact_mod_cast commonDenominator_pos qs
  rw [← Nat.cast_le (α := ℚ), scaled_cast hq, scaled_cast hr]
  exact mul_le_mul_iff_right₀ hpos

def scaledList (qs : List Fraction) : List Nat := qs.map (scaled qs)

@[simp] theorem scaledList_length (qs : List Fraction) : (scaledList qs).length = qs.length := by simp [scaledList]

def recordKeys (qs : List Fraction) : List Nat := sorted (scaledList qs)

def recordOrder (qs : List Fraction) : List Nat := recordKeys qs |>.map (fun k => k % (qs.length + 1))

theorem raw_indices (qs : List Fraction) :
    (raw (scaledList qs)).map (fun k => k % (qs.length + 1)) = List.range qs.length := by
  simp only [raw, scaledList_length, List.map_map, Function.comp_def]
  conv_rhs => rw [← List.map_id (List.range qs.length)]
  apply List.map_congr_left
  intro i hi
  exact key_mod (by simpa using (List.mem_range.mp hi).le)

theorem recordOrder_perm (qs : List Fraction) : (recordOrder qs).Perm (List.range qs.length) := by
  have hp := (List.mergeSort_perm (raw (scaledList qs)) (fun a b => decide (a ≤ b))).map
    (fun k => k % (qs.length + 1))
  simpa only [recordOrder, recordKeys, sorted, raw_indices] using hp

theorem recordOrder_nodup (qs : List Fraction) : (recordOrder qs).Nodup :=
  (recordOrder_perm qs).nodup_iff.mpr List.nodup_range

theorem recordOrder_mem {qs : List Fraction} {i : Nat} : i ∈ recordOrder qs ↔ i < qs.length := by
  rw [(recordOrder_perm qs).mem_iff, List.mem_range]

theorem packed_record_value {qs : List Fraction} {k : Nat} (hk : k ∈ recordKeys qs) :
    ((k / (qs.length + 1) : Nat) : ℚ) =
      commonDenominator qs * (qs.getD (k % (qs.length + 1)) default).value := by
  obtain ⟨i, hi, he⟩ := sorted_mem.mp hk
  have hiq : i < qs.length := by simpa using hi
  rw [← he]
  rw [scaledList_length, key_div hiq.le, key_mod hiq.le,
    List.getD_eq_getElem (scaledList qs) 0 hi, List.getD_eq_getElem qs default hiq]
  simp only [scaledList, List.getElem_map]
  exact scaled_cast (List.getElem_mem hiq)

theorem recordOrder_sorted (qs : List Fraction) :
    (recordOrder qs).Pairwise (fun i j => (qs.getD i default).value ≤ (qs.getD j default).value) := by
  apply List.pairwise_map.mpr
  apply (sorted_pairwise (scaledList qs)).imp_of_mem
  intro a b ha hb hab
  have hd : a / (qs.length + 1) ≤ b / (qs.length + 1) := Nat.div_le_div_right hab
  have hcast : ((a / (qs.length + 1) : Nat) : ℚ) ≤ ((b / (qs.length + 1) : Nat) : ℚ) := by exact_mod_cast hd
  rw [packed_record_value ha, packed_record_value hb] at hcast
  have hpos : (0 : ℚ) < commonDenominator qs := by exact_mod_cast commonDenominator_pos qs
  exact (mul_le_mul_iff_right₀ hpos).mp hcast

end BuyAtBulkTight.Execution.ExactRational
