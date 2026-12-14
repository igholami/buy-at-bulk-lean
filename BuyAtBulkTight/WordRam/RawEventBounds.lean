import BuyAtBulkTight.WordRam.RawRentalLabels
import BuyAtBulkTight.WordRam.PeriodicEventArithmetic

/-! Event arithmetic for the actual once-rounded input and the literal
Section 13 parameters.  The path-label bound follows from the deletion test on
the selected path resources.  No relation between the number of requests and
the graph size is imposed. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open BuyAtBulk
open scoped BigOperators

def rawSelectedNumerators (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ)
    (selected : Fin I.requestCount → Fin I.pathCount) : Fin I.requestCount → ℕ :=
  fun i => RawLabels.pathNumerator I data Q Z i (selected i)

def rawSelectedDemands (I : Instance) (data : RawInstanceInput I) : Fin I.requestCount → Dyadic :=
  fun i => (data.demand i).rounded

theorem rawSelectedDemand_pos (I : Instance) (data : RawInstanceInput I) (i : Fin I.requestCount) :
    0 < (rawSelectedDemands I data i).value := (roundRawInstance I data).demand_pos i

theorem rawSelectedNumerator_le (I : Instance) (data : RawInstanceInput I) (A Q : ℕ) (Z : ℚ)
    (positive : 0 < Z) (selected : Fin I.requestCount → Fin I.pathCount)
    (retained : ∀ i a, a ∈ I.uses (selected i) →
      (roundRawInstance I data).demand i * (roundRawInstance I data).length a ≤ (A : ℚ) * Z)
    (i : Fin I.requestCount) :
    rawSelectedNumerators I data Q Z selected i ≤ I.resourceCount * (A * Q) :=
  RawLabels.pathNumerator_le I data Q A Z positive i (selected i) (retained i)

theorem rawSelectedMass_le (I : Instance) (data : RawInstanceInput I) (A Q : ℕ) (Z : ℚ)
    (positive : 0 < Z) (selected : Fin I.requestCount → Fin I.pathCount)
    (retained : ∀ i a, a ∈ I.uses (selected i) →
      (roundRawInstance I data).demand i * (roundRawInstance I data).length a ≤ (A : ℚ) * Z)
    (shift : ℚ) (lower : 1 ≤ shift) (upper : shift < 8192) :
    periodicTotalNumerator (rawSelectedDemands I data) (rawSelectedNumerators I data Q Z selected) shift ≤
      7 * I.requestCount * (I.resourceCount * (A * Q)) * 2 ^ 42 := by
  simpa only [Fintype.card_fin] using periodicTotalNumerator_le
    (rawSelectedDemands I data) (rawSelectedNumerators I data Q Z selected)
    (fun i => (data.demand i).rounded_bits) (rawSelectedDemand_pos I data)
    (I.resourceCount * (A * Q)) (rawSelectedNumerator_le I data A Q Z positive selected retained)
    shift lower upper

theorem rawSelectedObjective_eq (I : Instance) (data : RawInstanceInput I) (Q : ℕ) (Z : ℚ)
    (selected : Fin I.requestCount → Fin I.pathCount)
    (shift : ℚ) (lower : 1 ≤ shift) (upper : shift < 8192) :
    (∑ i, (roundRawInstance I data).demand i *
      periodicRound (RawLabels.pathLabel I data Q Z i (selected i)) shift) =
      shift * (periodicTotalNumerator (rawSelectedDemands I data)
        (rawSelectedNumerators I data Q Z selected) shift : ℚ) / 2 ^ 42 :=
  periodic_weighted_sum_eq (rawSelectedDemands I data) (rawSelectedNumerators I data Q Z selected)
    (fun i => (data.demand i).rounded_bits) (rawSelectedDemand_pos I data) shift lower upper

/-- `r*A*Q` with `A=4*r*h`, `Q=2*r*h*K`, and the fixed `K=10000`. -/
def paperLabelBound (r h : ℕ) : ℕ := r * ((4 * r * h) * (2 * r * h * 10000))

def paperEventWordBits (inputBits r h : ℕ) : ℕ := 10 * wordLength inputBits (r * h) + 184

theorem paperLabelBound_lt (inputBits r h : ℕ) :
    paperLabelBound r h < 2 ^ (3 * wordLength inputBits (r * h) + 17) := by
  have words := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2 + inputBits + r * h)
  change 2 + inputBits + r * h ≤ 2 ^ wordLength inputBits (r * h) at words
  have product : r * h ≤ 2 ^ wordLength inputBits (r * h) := by omega
  have demandPower : h ^ 2 ≤ h ^ 3 := by
    rcases Nat.eq_zero_or_pos h with rfl | positive
    · simp
    · calc
        h ^ 2 = h ^ 2 * 1 := by simp
        _ ≤ h ^ 2 * h := Nat.mul_le_mul_left _ (by omega)
        _ = h ^ 3 := by ring
  calc
    _ = 80000 * r ^ 3 * h ^ 2 := by unfold paperLabelBound; ring
    _ ≤ 80000 * r ^ 3 * h ^ 3 := Nat.mul_le_mul_left _ demandPower
    _ = 80000 * (r * h) ^ 3 := by ring
    _ ≤ 80000 * (2 ^ wordLength inputBits (r * h)) ^ 3 := by gcongr
    _ < 131072 * (2 ^ wordLength inputBits (r * h)) ^ 3 := by gcongr; norm_num
    _ = _ := by
      rw [← pow_mul, show 3 * wordLength inputBits (r * h) + 17 =
        wordLength inputBits (r * h) * 3 + 17 by omega, pow_add]
      norm_num
      ring

theorem requestCount_lt_word (inputBits r h : ℕ) (resources : 0 < r) :
    h < 2 ^ wordLength inputBits (r * h) := by
  have words := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2 + inputBits + r * h)
  change 2 + inputBits + r * h ≤ 2 ^ wordLength inputBits (r * h) at words
  have requests : h ≤ r * h := Nat.le_mul_of_pos_left h resources
  omega

theorem paperEventWordBits_linear (inputBits r h : ℕ) :
    paperEventWordBits inputBits r h ≤ 194 * wordLength inputBits (r * h) := by
  have words := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2 + inputBits + r * h)
  change 2 + inputBits + r * h ≤ 2 ^ wordLength inputBits (r * h) at words
  have positive : 0 < wordLength inputBits (r * h) := by
    by_contra zero
    have equal : wordLength inputBits (r * h) = 0 := by omega
    simp only [equal, pow_zero] at words
    omega
  unfold paperEventWordBits
  omega

theorem paperEventProduct_word (inputBits r h p total q : ℕ) (resources : 0 < r)
    (numerator : p ≤ paperLabelBound r h * 2 ^ 42)
    (mass : total ≤ 7 * h * paperLabelBound r h * 2 ^ 42)
    (denominator : q ≤ 7 * paperLabelBound r h * 2 ^ 42) :
    p * total * q < 2 ^ paperEventWordBits inputBits r h := by
  have bound := event_cost_product_lt_word h (paperLabelBound r h) p total q
    (wordLength inputBits (r * h)) (3 * wordLength inputBits (r * h) + 17)
    (requestCount_lt_word inputBits r h resources) (paperLabelBound_lt inputBits r h)
    numerator mass denominator
  apply bound.trans_le
  apply Nat.pow_le_pow_right (by decide)
  unfold paperEventWordBits
  omega

theorem paperEventKeyProduct_word (inputBits r h C p : ℕ)
    (numerator : p ≤ paperLabelBound r h * 2 ^ 42)
    (cap : C ≤ 7 * paperLabelBound r h * 2 ^ 42) :
    p * C ^ 2 < 2 ^ paperEventWordBits inputBits r h := by
  have words := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2 + inputBits + r * h)
  change 2 + inputBits + r * h ≤ 2 ^ wordLength inputBits (r * h) at words
  have bound := event_cost_product_lt_word 1 (paperLabelBound r h) p C C
    (wordLength inputBits (r * h)) (3 * wordLength inputBits (r * h) + 17)
    (by omega) (paperLabelBound_lt inputBits r h) numerator (by simpa using cap) cap
  rw [mul_assoc, ← pow_two] at bound
  apply bound.trans_le
  apply Nat.pow_le_pow_right (by decide)
  unfold paperEventWordBits
  omega

theorem paperEventKey_operands (inputBits r h C p : ℕ) (positive : 0 < p)
    (numerator : p ≤ paperLabelBound r h * 2 ^ 42)
    (cap : C ≤ 7 * paperLabelBound r h * 2 ^ 42) :
    C ^ 2 < 2 ^ paperEventWordBits inputBits r h ∧
      p * C ^ 2 < 2 ^ paperEventWordBits inputBits r h := by
  have bound := paperEventKeyProduct_word inputBits r h C p numerator cap
  exact ⟨(Nat.le_mul_of_pos_left (C ^ 2) positive).trans_lt bound, bound⟩

#print axioms rawSelectedMass_le
#print axioms rawSelectedObjective_eq
#print axioms paperEventProduct_word
#print axioms paperEventWordBits_linear

end BuyAtBulkTight.WordRam
