import BuyAtBulkTight.WordRam.EventKeySorting
import BuyAtBulkTight.WordRam.RawEventBounds

/-! Working-word bounds for the complete generated event records, including
zero-label dummy records and the packed sort positions.  The literal paper
parameters imply these bounds without relating the request count to the
resource count by a polynomial. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam
open scoped BigOperators

def generatedEventCap (B : ℕ) : ℕ := 1 + B * 2 ^ 42
def generatedEventKeyMaximum (B : ℕ) : ℕ := 8192 * (generatedEventCap B) ^ 2
def generatedEventTotalBound (h B : ℕ) : ℕ := 7 * h * B * 2 ^ 42

theorem generatedEvent_bounds {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (bits : ∀ i, (d i).mantissa.size ≤ 18) (positive : ∀ i, 0 < (d i).value)
    (B : ℕ) (labels : ∀ i, n i ≤ B) (event : ShiftEvent) (member : event ∈ periodicEvents d n) :
    event.numerator ≤ generatedEventCap B ∧ 0 < event.denominator ∧
      event.denominator ≤ generatedEventCap B ∧ 1 ≤ event.shift ∧ event.shift < 8192 := by
  obtain ⟨i, s, rfl⟩ := periodicEvents_origin d n event member
  have bounds := requestEvent_bounds (d i) (bits i) (positive i) (n i) s
  have cap : max 1 (n i * 2 ^ 42) ≤ generatedEventCap B := by
    have scaled := Nat.mul_le_mul_right (2 ^ 42) (labels i)
    unfold generatedEventCap
    omega
  exact ⟨bounds.1.trans cap, bounds.2.1, bounds.2.2.1.trans cap, bounds.2.2.2⟩

theorem generatedEvent_initial_bound {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (bits : ∀ i, (d i).mantissa.size ≤ 18) (positive : ∀ i, 0 < (d i).value)
    (B : ℕ) (labels : ∀ i, n i ≤ B) :
    periodicBaseMass d n + eventDropSum (periodicEvents d n) ≤ generatedEventTotalBound h B := by
  have sumBound : ∑ i, n i ≤ h * B := by
    calc
      _ ≤ ∑ _ : Fin h, B := Finset.sum_le_sum (fun i _ => labels i)
      _ = _ := by simp
  exact (periodicEvents_initial_le d n bits positive).trans (by
    unfold generatedEventTotalBound
    nlinarith only [sumBound])

theorem generatedEvent_key_bound {h : ℕ} (d : Fin h → Dyadic) (n : Fin h → ℕ)
    (bits : ∀ i, (d i).mantissa.size ≤ 18) (positive : ∀ i, 0 < (d i).value)
    (B : ℕ) (labels : ∀ i, n i ≤ B) (key : ℕ)
    (member : key ∈ eventKeys (generatedEventCap B) (periodicEvents d n)) :
    key ≤ generatedEventKeyMaximum B := by
  change key ∈ (periodicEvents d n).map
    (fun event => fractionKey (generatedEventCap B) event.numerator event.denominator) at member
  obtain ⟨event, belongs, rfl⟩ := List.mem_map.mp member
  have bounds := generatedEvent_bounds d n bits positive B labels event belongs
  exact (fractionKey_range _ _ _ bounds.2.1 bounds.2.2.1 bounds.2.2.2.2).le

theorem paperGeneratedEventCap_le (inputBits r h : ℕ) :
    generatedEventCap (paperLabelBound r h) ≤ 2 ^ (3 * wordLength inputBits (r * h) + 59) := by
  have bound := Nat.mul_lt_mul_of_pos_right (paperLabelBound_lt inputBits r h) (Nat.two_pow_pos 42)
  rw [← pow_add] at bound
  unfold generatedEventCap
  convert Nat.succ_le_of_lt bound using 1 <;> congr 1 <;> omega

theorem paperGeneratedEventPowers_le (inputBits r h : ℕ) :
    let k := wordLength inputBits (r * h)
    (generatedEventCap (paperLabelBound r h)) ^ 2 ≤ 2 ^ (6 * k + 118) ∧
      (generatedEventCap (paperLabelBound r h)) ^ 3 ≤ 2 ^ (9 * k + 177) := by
  have cap := paperGeneratedEventCap_le inputBits r h
  constructor
  · calc
      _ ≤ (2 ^ (3 * wordLength inputBits (r * h) + 59)) ^ 2 := by gcongr
      _ = _ := by rw [← pow_mul]; congr 1; omega
  · calc
      _ ≤ (2 ^ (3 * wordLength inputBits (r * h) + 59)) ^ 3 := by gcongr
      _ = _ := by rw [← pow_mul]; congr 1; omega

theorem paperGeneratedEventLength_lt (inputBits r h : ℕ) (resources : 0 < r) :
    5 * h + 1 < 2 ^ (wordLength inputBits (r * h) + 3) := by
  have requests := requestCount_lt_word inputBits r h resources
  rw [pow_add]
  norm_num
  omega

theorem paperGeneratedEventKeyMaximum_lt (inputBits r h : ℕ) :
    generatedEventKeyMaximum (paperLabelBound r h) + 1 <
      2 ^ (6 * wordLength inputBits (r * h) + 132) := by
  let k := wordLength inputBits (r * h)
  have square := (paperGeneratedEventPowers_le inputBits r h).1
  have weak : generatedEventKeyMaximum (paperLabelBound r h) ≤ 2 ^ (6 * k + 131) := by
    unfold generatedEventKeyMaximum
    calc
      _ ≤ 8192 * 2 ^ (6 * k + 118) := Nat.mul_le_mul_left _ square
      _ = _ := by norm_num [show 6 * k + 131 = 13 + (6 * k + 118) by omega, pow_add]
  have power : 1 < 2 ^ (6 * k + 131) := Nat.one_lt_pow (by omega) (by decide)
  change _ < 2 ^ (6 * k + 132)
  rw [show 6 * k + 132 = (6 * k + 131) + 1 by omega, pow_add]
  norm_num
  omega

theorem paperGeneratedEventTotal_lt (inputBits r h : ℕ) (resources : 0 < r) :
    generatedEventTotalBound h (paperLabelBound r h) <
      2 ^ (4 * wordLength inputBits (r * h) + 62) := by
  let k := wordLength inputBits (r * h)
  have requests := requestCount_lt_word inputBits r h resources
  have labels := paperLabelBound_lt inputBits r h
  have weak : generatedEventTotalBound h (paperLabelBound r h) ≤
      7 * 2 ^ k * 2 ^ (3 * k + 17) * 2 ^ 42 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 7 requests.le) labels.le)
  have strict : 7 * 2 ^ k * 2 ^ (3 * k + 17) * 2 ^ 42 <
      8 * 2 ^ k * 2 ^ (3 * k + 17) * 2 ^ 42 := by
    apply Nat.mul_lt_mul_of_pos_right _ (Nat.two_pow_pos 42)
    apply Nat.mul_lt_mul_of_pos_right _ (Nat.two_pow_pos _)
    exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos k)
  apply weak.trans_lt strict |>.trans_eq
  change 8 * 2 ^ k * 2 ^ (3 * k + 17) * 2 ^ 42 = 2 ^ (4 * k + 62)
  rw [show 4 * k + 62 = 3 + k + (3 * k + 17) + 42 by omega]
  simp only [pow_add]
  norm_num

theorem paperGeneratedEventProduct_lt (inputBits r h : ℕ) (resources : 0 < r) :
    generatedEventCap (paperLabelBound r h) * generatedEventTotalBound h (paperLabelBound r h) *
      generatedEventCap (paperLabelBound r h) <
        2 ^ (10 * wordLength inputBits (r * h) + 180) := by
  let k := wordLength inputBits (r * h)
  have cap := paperGeneratedEventCap_le inputBits r h
  have total := paperGeneratedEventTotal_lt inputBits r h resources
  calc
    _ ≤ 2 ^ (3 * k + 59) * generatedEventTotalBound h (paperLabelBound r h) * 2 ^ (3 * k + 59) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ cap) cap
    _ < 2 ^ (3 * k + 59) * 2 ^ (4 * k + 62) * 2 ^ (3 * k + 59) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left total (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega

theorem paperGeneratedEvent_parameters (inputBits r h : ℕ) (resources : 0 < r) :
    let C := generatedEventCap (paperLabelBound r h)
    let T := generatedEventTotalBound h (paperLabelBound r h)
    let maximum := generatedEventKeyMaximum (paperLabelBound r h)
    let W := paperEventWordBits inputBits r h
    C ^ 2 < 2 ^ W ∧ C ^ 3 < 2 ^ W ∧
      (maximum + 1) * (5 * h + 1) < 2 ^ W ∧
      5 * h + 1 < 2 ^ W ∧ 2 < 2 ^ W ∧ C * T * C < 2 ^ W := by
  dsimp only
  let k := wordLength inputBits (r * h)
  have powers := paperGeneratedEventPowers_le inputBits r h
  have maximum := paperGeneratedEventKeyMaximum_lt inputBits r h
  have length := paperGeneratedEventLength_lt inputBits r h resources
  have product := paperGeneratedEventProduct_lt inputBits r h resources
  have packed : (generatedEventKeyMaximum (paperLabelBound r h) + 1) * (5 * h + 1) <
      2 ^ (7 * k + 135) := by
    calc
      _ < 2 ^ (6 * k + 132) * 2 ^ (k + 3) :=
        Nat.mul_lt_mul_of_lt_of_le maximum length.le (Nat.two_pow_pos _)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have lift (a : ℕ) (small : a < 10 * k + 184) : 2 ^ a < 2 ^ paperEventWordBits inputBits r h :=
    Nat.pow_lt_pow_right (by decide) small
  exact ⟨powers.1.trans_lt (lift _ (by omega)), powers.2.trans_lt (lift _ (by omega)),
    packed.trans (lift _ (by omega)), length.trans (lift _ (by omega)),
    by exact (by norm_num : 2 < (2 : ℕ) ^ 2).trans (lift 2 (by omega)),
    product.trans (lift _ (by omega))⟩

#print axioms generatedEvent_initial_bound
#print axioms paperGeneratedEvent_parameters

end BuyAtBulkTight.WordRam
