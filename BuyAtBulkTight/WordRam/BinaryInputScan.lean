import BuyAtBulkTight.WordRam.InputEncoding

/-!
# One-pass extraction of significant bits

The scanner reads most-significant-bit-first digits.  Its state consists of
the first eighteen significant bits, the significant length, and one sticky
bit for the discarded suffix.  Each step uses only these bounded fields and
the next input bit.  The complete integer is used only in the correctness
specification, never reconstructed by the scanner.
-/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam

structure PrefixScan where
  mantissa : ℕ
  length : ℕ
  sticky : ℕ
deriving DecidableEq, Repr

def appendBit (n b : ℕ) : ℕ := 2 * n + b

def scanStep (s : PrefixScan) (b : ℕ) : PrefixScan :=
  if s.length = 0 ∧ b = 0 then s else
    if s.length < 18 then ⟨2 * s.mantissa + b, s.length + 1, s.sticky⟩ else
      ⟨s.mantissa, s.length + 1, if b = 0 then s.sticky else 1⟩

def scanReference (n : ℕ) : PrefixScan :=
  ⟨leadingDown 18 n, n.size, if n % 2 ^ discardedBits 18 n = 0 then 0 else 1⟩

def scanBits (bits : List ℕ) : PrefixScan := bits.foldl scanStep ⟨0, 0, 0⟩

def binaryValue (bits : List ℕ) : ℕ := bits.foldl appendBit 0

def BinaryDigits (bits : List ℕ) : Prop := ∀ b ∈ bits, b ≤ 1

theorem appendBit_size (n b : ℕ) (digit : b ≤ 1) (positive : 0 < n ∨ b = 1) :
    (appendBit n b).size = n.size + 1 := by
  have nz : appendBit n b ≠ 0 := by unfold appendBit; omega
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simpa only [Nat.bit_val, Bool.toNat_false, Nat.add_zero, appendBit, Nat.succ_eq_add_one]
      using Nat.size_bit (b := false) (n := n) (by simpa [Nat.bit_val, appendBit] using nz)
  · simpa only [Nat.bit_val, Bool.toNat_true, appendBit, Nat.succ_eq_add_one]
      using Nat.size_bit (b := true) (n := n) (by simp [Nat.bit_val])

theorem appendBit_size_le (n b : ℕ) (digit : b ≤ 1) :
    (appendBit n b).size ≤ n.size + 1 := by
  by_cases zero : n = 0 ∧ b = 0
  · simp [appendBit, zero.1, zero.2]
  · exact (appendBit_size n b digit (by omega)).le

theorem appendBit_div (n b k : ℕ) (digit : b ≤ 1) :
    appendBit n b / 2 ^ (k + 1) = n / 2 ^ k := by
  rw [appendBit, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_comm,
    Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.div_eq_of_lt (by omega : b < 2), zero_add]

theorem appendBit_mod (n b k : ℕ) (digit : b ≤ 1) :
    appendBit n b % 2 ^ (k + 1) = 2 * (n % 2 ^ k) + b := by
  have remainder := Nat.mod_lt n (Nat.two_pow_pos k)
  have bound : 2 * (n % 2 ^ k) + b < 2 * 2 ^ k := by omega
  have decomposition : appendBit n b =
      (2 * (n % 2 ^ k) + b) + (2 * 2 ^ k) * (n / 2 ^ k) := by
    have divided := Nat.mod_add_div n (2 ^ k)
    unfold appendBit
    nlinarith
  rw [decomposition, pow_succ', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]

/-- The loop state after one bit agrees exactly with the mathematical leading
bits, significant length, and nonzero-remainder test. -/
theorem scanStep_reference (n b : ℕ) (digit : b ≤ 1) :
    scanStep (scanReference n) b = scanReference (appendBit n b) := by
  by_cases empty : n = 0 ∧ b = 0
  · simp [empty.1, empty.2, scanStep, scanReference, appendBit, discardedBits, Nat.mod_one]
  · have size := appendBit_size n b digit (by omega)
    have condition : ¬(n.size = 0 ∧ b = 0) := by
      simpa only [Nat.size_eq_zero] using empty
    by_cases short : n.size < 18
    · have first : discardedBits 18 n = 0 := by unfold discardedBits; omega
      have second : discardedBits 18 (appendBit n b) = 0 := by unfold discardedBits; omega
      simp only [scanStep, scanReference, condition, ite_false, short, ite_true,
        leadingDown, first, second, pow_zero, Nat.div_one, Nat.mod_one, size]
      rfl
    · have discard : discardedBits 18 (appendBit n b) = discardedBits 18 n + 1 := by
        unfold discardedBits
        omega
      have quotient := appendBit_div n b (discardedBits 18 n) digit
      have remainder := appendBit_mod n b (discardedBits 18 n) digit
      simp only [scanStep, scanReference, condition, ite_false, short, leadingDown,
        discard, size, quotient, remainder]
      by_cases zero : b = 0
      · simp only [zero, ite_true, Nat.add_zero, Nat.mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
      · simp [zero]

theorem scan_foldl_reference (bits : List ℕ) (digits : BinaryDigits bits) (n : ℕ) :
    bits.foldl scanStep (scanReference n) = scanReference (bits.foldl appendBit n) := by
  induction bits generalizing n with
  | nil => rfl
  | cons b bits ih =>
    have first : b ≤ 1 := digits b (by simp)
    have rest : BinaryDigits bits := fun x hx => digits x (by simp [hx])
    simp only [List.foldl_cons, scanStep_reference n b first]
    exact ih rest _

theorem scanBits_correct (bits : List ℕ) (digits : BinaryDigits bits) :
    scanBits bits = scanReference (binaryValue bits) := by
  have initial : scanReference 0 = ⟨0, 0, 0⟩ := by simp [scanReference, discardedBits, Nat.mod_one]
  rw [scanBits, ← initial]
  exact scan_foldl_reference bits digits 0

theorem binaryValue_size_le (bits : List ℕ) (digits : BinaryDigits bits) :
    (binaryValue bits).size ≤ bits.length := by
  have general : ∀ (xs : List ℕ), BinaryDigits xs → ∀ n,
      (xs.foldl appendBit n).size ≤ n.size + xs.length := by
    intro xs
    induction xs with
    | nil => intro _ n; simp
    | cons b xs ih =>
      intro valid n
      have hb := valid b (by simp)
      have rest : BinaryDigits xs := fun x hx => valid x (by simp [hx])
      have bound := ih rest (appendBit n b)
      have step := appendBit_size_le n b hb
      simpa only [List.foldl_cons, List.length_cons] using (by omega :
        (xs.foldl appendBit (appendBit n b)).size ≤ n.size + (xs.length + 1))
  simpa only [binaryValue, Nat.size_zero, zero_add] using general bits digits 0

theorem scanBits_bounds (bits : List ℕ) (digits : BinaryDigits bits) :
    (scanBits bits).mantissa < 2 ^ 18 ∧ (scanBits bits).length ≤ bits.length ∧
      (scanBits bits).sticky ≤ 1 := by
  rw [scanBits_correct bits digits]
  refine ⟨leadingDown_lt 18 _, binaryValue_size_le bits digits, ?_⟩
  simp only [scanReference]
  split_ifs <;> omega

theorem scanBits_upward (bits : List ℕ) (digits : BinaryDigits bits) :
    (scanBits bits).mantissa + (scanBits bits).sticky = leadingUp 18 (binaryValue bits) := by
  rw [scanBits_correct bits digits]
  rfl

theorem BinaryDigits.take {bits : List ℕ} (digits : BinaryDigits bits) (i : ℕ) :
    BinaryDigits (bits.take i) := by
  intro b member
  exact digits b (List.mem_of_mem_take member)

theorem scanBits_take_succ (bits : List ℕ) (i : ℕ) (within : i < bits.length) :
    scanBits (bits.take (i + 1)) = scanStep (scanBits (bits.take i)) bits[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem within]
  simp only [scanBits, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The rounded ratio is built from the two short scanned mantissas, with the
discarded lengths retained as exponents. -/
def roundScanned (numerator denominator : PrefixScan) : Dyadic :=
  if numerator.length = 0 then Dyadic.zero else
    (roundQuotient 18 (numerator.mantissa + numerator.sticky) denominator.mantissa).shift
      (((numerator.length - 18 : ℕ) : ℤ) - ((denominator.length - 18 : ℕ) : ℤ))

theorem roundScanned_correct (numerator denominator : List ℕ)
    (numeratorDigits : BinaryDigits numerator) (denominatorDigits : BinaryDigits denominator) :
    roundScanned (scanBits numerator) (scanBits denominator) =
      roundInput (binaryValue numerator) (binaryValue denominator) := by
  rw [scanBits_correct numerator numeratorDigits, scanBits_correct denominator denominatorDigits]
  simp only [roundScanned, scanReference, Nat.size_eq_zero, roundInput, inputPrecision,
    roundRatio, leadingUp, inputExponent, discardedBits]
  rfl

#print axioms scanBits_correct
#print axioms scanBits_bounds
#print axioms roundScanned_correct

end BuyAtBulkTight.WordRam
