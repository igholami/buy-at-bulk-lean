import BuyAtBulkTight.WordRam.RawCoefficientConstruction
import BuyAtBulkTight.Execution.BoundedDyadicMachine

/-! The verified guarded-ceiling program, specialized to the actual rounded
input fields.  These contracts account for evaluating the signed dyadic
coefficient and identify its returned word with the integer label or the
deletion sentinel.  Forming and storing a whole graph of coefficients is a
separate loop-composition obligation. -/

set_option autoImplicit false

namespace BuyAtBulkTight.WordRam.RawLabels
open BuyAtBulk
open _root_.WordRAM _root_.WordRAM.Sep
open BuyAtBulkTight.Execution

def exponentNegative : ℤ → Bool
  | .ofNat _ => false
  | .negSucc _ => true

def exponentArgument : ℤ → ℕ
  | .ofNat e => e
  | .negSucc e => e

theorem exponent_rebuild (e : ℤ) :
    (if exponentNegative e then Int.negSucc (exponentArgument e)
      else Int.ofNat (exponentArgument e)) = e := by
  cases e <;> rfl

def dyadicCoefficientSpec (w b cap : ℕ) (d : Dyadic) : Spec Unit where
  pre := fun _ args =>
    ⌜args = [cap, d.mantissa, exponentArgument d.exponent] ∧
      cap < 2 ^ b ∧ d.mantissa < 2 ^ b ∧ exponentArgument d.exponent + 1 < 2 ^ w ∧
      2 ^ (2 * b + 2) < 2 ^ w⌝
  post := fun _ args v =>
    ⌜args = [cap, d.mantissa, exponentArgument d.exponent] ∧
      v = BoundedDyadicMachine.readout cap d.mantissa d.exponent⌝

theorem dyadicCoefficient_meets (w b cap : ℕ) (d : Dyadic) :
    Meets w BoundedDyadicMachine.ceilingProgram
      (if exponentNegative d.exponent then 1 else 0)
      ((dyadicCoefficientSpec w b cap d).withCost fun _ _ => 12 * b + 150) := by
  obtain ⟨body, placed, correct⟩ :=
    BoundedDyadicMachine.ceilingProgram_meets (exponentNegative d.exponent) w b
  refine ⟨body, placed, ?_⟩
  intro _ args
  simpa only [Spec.withCost, dyadicCoefficientSpec, BoundedDyadicMachine.ceilingSpec,
    exponent_rebuild] using
    correct (cap, d.mantissa, exponentArgument d.exponent) args

theorem buying_readout (I : Instance) (data : RawInstanceInput I) (A Q : ℕ) (z : ℤ)
    (positive : 0 < Q) (a : Fin I.resourceCount) :
    BoundedDyadicMachine.readout (A * Q) (scaledBuying I data Q z a).mantissa
      (scaledBuying I data Q z a).exponent =
        if (roundRawInstance I data).buying a ≤ (A : ℚ) * 2 ^ z
        then integerBuying I data Q ((2 : ℚ) ^ z) a else A * Q + 1 := by
  change (boundedBuyingCode I data A Q z a).getD (A * Q + 1) = _
  rw [boundedBuyingCode_spec I data A Q z positive a]
  split_ifs <;> rfl

theorem rental_readout (I : Instance) (data : RawInstanceInput I) (A Q : ℕ) (z : ℤ)
    (positive : 0 < Q) (i : Fin I.requestCount) (a : Fin I.resourceCount) :
    BoundedDyadicMachine.readout (A * Q) (scaledRental I data Q z i a).mantissa
      (scaledRental I data Q z i a).exponent =
        if (roundRawInstance I data).demand i * (roundRawInstance I data).length a ≤ (A : ℚ) * 2 ^ z
        then integerRental I data Q ((2 : ℚ) ^ z) i a else A * Q + 1 := by
  change (boundedRentalCode I data A Q z i a).getD (A * Q + 1) = _
  rw [boundedRentalCode_spec I data A Q z positive i a]
  split_ifs <;> rfl

def buyingCoefficientSpec (w b : ℕ) (I : Instance) (data : RawInstanceInput I)
    (A Q : ℕ) (z : ℤ) (a : Fin I.resourceCount) : Spec Unit where
  pre := (dyadicCoefficientSpec w b (A * Q) (scaledBuying I data Q z a)).pre
  post := fun _ args v =>
    ⌜args = [A * Q, (scaledBuying I data Q z a).mantissa,
        exponentArgument (scaledBuying I data Q z a).exponent] ∧
      v = if (roundRawInstance I data).buying a ≤ (A : ℚ) * 2 ^ z
        then integerBuying I data Q ((2 : ℚ) ^ z) a else A * Q + 1⌝

def rentalCoefficientSpec (w b : ℕ) (I : Instance) (data : RawInstanceInput I)
    (A Q : ℕ) (z : ℤ) (i : Fin I.requestCount) (a : Fin I.resourceCount) : Spec Unit where
  pre := (dyadicCoefficientSpec w b (A * Q) (scaledRental I data Q z i a)).pre
  post := fun _ args v =>
    ⌜args = [A * Q, (scaledRental I data Q z i a).mantissa,
        exponentArgument (scaledRental I data Q z i a).exponent] ∧
      v = if (roundRawInstance I data).demand i * (roundRawInstance I data).length a ≤ (A : ℚ) * 2 ^ z
        then integerRental I data Q ((2 : ℚ) ^ z) i a else A * Q + 1⌝

theorem buyingCoefficient_meets (w b : ℕ) (I : Instance) (data : RawInstanceInput I)
    (A Q : ℕ) (z : ℤ) (positive : 0 < Q) (a : Fin I.resourceCount) :
    Meets w BoundedDyadicMachine.ceilingProgram
      (if exponentNegative (scaledBuying I data Q z a).exponent then 1 else 0)
      ((buyingCoefficientSpec w b I data A Q z a).withCost fun _ _ => 12 * b + 150) := by
  obtain ⟨body, placed, correct⟩ := dyadicCoefficient_meets w b (A * Q) (scaledBuying I data Q z a)
  refine ⟨body, placed, ?_⟩
  intro state args
  simpa only [Spec.withCost, buyingCoefficientSpec, dyadicCoefficientSpec,
    buying_readout I data A Q z positive a] using correct state args

theorem rentalCoefficient_meets (w b : ℕ) (I : Instance) (data : RawInstanceInput I)
    (A Q : ℕ) (z : ℤ) (positive : 0 < Q) (i : Fin I.requestCount) (a : Fin I.resourceCount) :
    Meets w BoundedDyadicMachine.ceilingProgram
      (if exponentNegative (scaledRental I data Q z i a).exponent then 1 else 0)
      ((rentalCoefficientSpec w b I data A Q z i a).withCost fun _ _ => 12 * b + 150) := by
  obtain ⟨body, placed, correct⟩ := dyadicCoefficient_meets w b (A * Q) (scaledRental I data Q z i a)
  refine ⟨body, placed, ?_⟩
  intro state args
  simpa only [Spec.withCost, rentalCoefficientSpec, dyadicCoefficientSpec,
    rental_readout I data A Q z positive i a] using correct state args

theorem buyingCoefficient_meetsO (w b : ℕ) (I : Instance) (data : RawInstanceInput I)
    (A Q : ℕ) (z : ℤ) (positive : 0 < Q) (a : Fin I.resourceCount) :
    MeetsO w BoundedDyadicMachine.ceilingProgram
      (if exponentNegative (scaledBuying I data Q z a).exponent then 1 else 0)
      (buyingCoefficientSpec w b I data A Q z a) (fun _ _ => b + 1) :=
  MeetsO.of_meets (buyingCoefficient_meets w b I data A Q z positive a) (by wram_dominated)

theorem rentalCoefficient_meetsO (w b : ℕ) (I : Instance) (data : RawInstanceInput I)
    (A Q : ℕ) (z : ℤ) (positive : 0 < Q) (i : Fin I.requestCount) (a : Fin I.resourceCount) :
    MeetsO w BoundedDyadicMachine.ceilingProgram
      (if exponentNegative (scaledRental I data Q z i a).exponent then 1 else 0)
      (rentalCoefficientSpec w b I data A Q z i a) (fun _ _ => b + 1) :=
  MeetsO.of_meets (rentalCoefficient_meets w b I data A Q z positive i a) (by wram_dominated)

#print axioms buyingCoefficient_meets
#print axioms rentalCoefficient_meets
#print axioms rentalCoefficient_meetsO

end BuyAtBulkTight.WordRam.RawLabels
