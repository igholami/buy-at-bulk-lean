import BuyAtBulkTight.Tariff.CompactMenuInputBounds
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PrimalDual.Bits

/-! Polynomial coefficient-encoding bounds for the actual dense compact
menu input. The estimates allow arbitrary rational demands and prices;
they do not impose a numerical magnitude bound on the input. -/

set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff
open BuyAtBulk OAI.Optimization.LinearProgramming
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace RationalBits

theorem sum_le {I : Type} [Fintype I] (f : I → ℚ) (B : ℕ)
    (bits : ∀ i, RAM.ratBits (f i) ≤ B) :
    RAM.ratBits (∑ i, f i) ≤ 3 + 2 * Fintype.card I * (B + 4) := by
  have estimate := PrimalDual.ratBits_partial_dot_le Finset.univ f (fun _ => 1)
  simp only [mul_one] at estimate
  have one : RAM.ratBits (1 : ℚ) = 3 := by decide
  simp only [one] at estimate
  calc
    _ ≤ 3 + 2 * ∑ i, (RAM.ratBits (f i) + 3 + 1) := estimate
    _ ≤ 3 + 2 * ∑ _i : I, (B + 4) := by
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_left
      exact Finset.sum_le_sum (fun i _ => by have := bits i; omega)
    _ = _ := by simp [Nat.mul_assoc]

theorem add_le (q r : ℚ) :
    RAM.ratBits (q + r) ≤ 3 + 2 * (RAM.ratBits q + RAM.ratBits r) := by
  have estimate := PrimalDual.ratBits_sub_le q (-r)
  simpa only [sub_neg_eq_add, PrimalDual.ratBits_neg] using estimate

theorem indicator_bits (p : Prop) : RAM.ratBits (if p then (1 : ℚ) else 0) = 3 := by
  by_cases h : p <;> simp only [h, ↓reduceIte] <;> decide

end RationalBits

namespace CompactMenu
variable {V : Type} [Fintype V] {h : ℕ} {G : SimpleGraph V}
variable (D : Data G h) {A : V → Type} [∀ v, Fintype (A v)]
variable (buying rental : (v : V) → A v → ℚ)

def optionObjectiveBits (h B : ℕ) : ℕ :=
  3 + 2 * ((1 + 2 * (B + 3)) + (1 + 2 * (B + (3 + 2 * h * (B + 4)))))

def objectiveBits (h S B : ℕ) : ℕ := 3 + 2 * S * (optionObjectiveBits h B + 4)

private theorem opening_basis_bits (c : VariableIndex h A) (v : V) (a : A v) :
    RAM.ratBits (openingMap h A v a (basis c)) = 3 := by
  simp only [openingMap, LinearMap.proj_apply, basis, Pi.single_apply]
  exact RationalBits.indicator_bits _

private theorem usage_basis_bits (c : VariableIndex h A) (i : Fin h) (v : V) (a : A v) :
    RAM.ratBits (usageMap h A i v a (basis c)) = 3 := by
  simp only [usageMap, LinearMap.proj_apply, basis, Pi.single_apply]
  exact RationalBits.indicator_bits _

private theorem rental_basis_bits (c : VariableIndex h A) (v : V) (a : A v) (B : ℕ)
    (demand_bits : ∀ i, RAM.ratBits (D.demand i) ≤ B) :
    RAM.ratBits (∑ i, D.demand i * usageMap h A i v a (basis c)) ≤ 3 + 2 * h * (B + 4) := by
  have estimate := PrimalDual.ratBits_partial_dot_le Finset.univ D.demand
    (fun i => usageMap h A i v a (basis c))
  simp only [usage_basis_bits] at estimate
  calc
    _ ≤ 3 + 2 * ∑ i, (RAM.ratBits (D.demand i) + 3 + 1) := estimate
    _ ≤ 3 + 2 * ∑ _i : Fin h, (B + 4) := by
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_left
      exact Finset.sum_le_sum (fun i _ => by have := demand_bits i; omega)
    _ = _ := by simp [Nat.mul_assoc]

private theorem option_basis_bits (c : VariableIndex h A) (v : V) (a : A v) (B : ℕ)
    (buying_bits : RAM.ratBits (buying v a) ≤ B)
    (rental_bits : RAM.ratBits (rental v a) ≤ B)
    (demand_bits : ∀ i, RAM.ratBits (D.demand i) ≤ B) :
    RAM.ratBits (buying v a * openingMap h A v a (basis c) +
      rental v a * ∑ i, D.demand i * usageMap h A i v a (basis c)) ≤ optionObjectiveBits h B := by
  have first := PrimalDual.ratBits_mul_le (buying v a) (openingMap h A v a (basis c))
  rw [opening_basis_bits] at first
  have second := PrimalDual.ratBits_mul_le (rental v a)
    (∑ i, D.demand i * usageMap h A i v a (basis c))
  have inner := rental_basis_bits D c v a B demand_bits
  have sum := RationalBits.add_le (buying v a * openingMap h A v a (basis c))
    (rental v a * ∑ i, D.demand i * usageMap h A i v a (basis c))
  unfold optionObjectiveBits
  omega

/-- Every objective coefficient has a polynomial encoding in the counts
and in the bit lengths of the actual input coefficients. -/
theorem objective_basis_bits (c : VariableIndex h A) (B : ℕ)
    (buying_bits : ∀ v a, RAM.ratBits (buying v a) ≤ B)
    (rental_bits : ∀ v a, RAM.ratBits (rental v a) ≤ B)
    (demand_bits : ∀ i, RAM.ratBits (D.demand i) ≤ B) :
    RAM.ratBits ((linearProblem D A buying rental).objective (basis c)) ≤
      objectiveBits h (∑ v, Fintype.card (A v)) B := by
  let term (p : OptionIndex A) := buying p.1 p.2 * openingMap h A p.1 p.2 (basis c) +
    rental p.1 p.2 * ∑ i, D.demand i * usageMap h A i p.1 p.2 (basis c)
  have identity : (linearProblem D A buying rental).objective (basis c) = ∑ p : OptionIndex A, term p := by
    simp [linearProblem, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, term, OptionIndex, Fintype.sum_sigma]
  rw [identity]
  have estimate := RationalBits.sum_le term (optionObjectiveBits h B)
    (fun p => option_basis_bits D buying rental c p.1 p.2 B (buying_bits p.1 p.2)
      (rental_bits p.1 p.2) demand_bits)
  simpa only [objectiveBits, OptionIndex, Fintype.card_sigma] using estimate

end CompactMenu

namespace GraphCompactMenu
open BuyAtBulk.NodeReduction
variable (D : GraphData) {A : Fin D.resourceCount → Type} [∀ a, Fintype (A a)]
variable (default : (a : Fin D.resourceCount) → A a)
variable (buying rental : (a : Fin D.resourceCount) → A a → ℚ)

theorem nodePrice_bits (cost : (a : Fin D.resourceCount) → A a → ℚ) (B : ℕ)
    (three : 3 ≤ B) (bits : ∀ a option, RAM.ratBits (cost a option) ≤ B)
    (v : NodeReduction.Vertex D) (option : Options D A v) :
    RAM.ratBits (nodePrice D default cost v option) ≤ B := by
  by_cases assigned : ∃ a, resourceVertex D a = v
  · obtain ⟨a, rfl⟩ := assigned
    rw [nodePrice, MenuOptionExtension.price_at _ (resourceVertex_injective D)]
    exact bits a _
  · rw [nodePrice, MenuOptionExtension.price_free _ _ _ _ assigned]
    exact (show RAM.ratBits (0 : ℚ) = 3 by decide).le.trans three

def graphObjectiveBits (B : ℕ) : ℕ := CompactMenu.objectiveBits D.requestCount
  (Fintype.card (NodeReduction.Vertex D) * (1 + ∑ a, Fintype.card (A a))) B

variable {m d : ℕ}
variable (rows : Fin m ≃ CompactMenu.ConstraintIndex D.requestCount (Options D A))
variable (columns : Fin d ≃ CompactMenu.VariableIndex D.requestCount (Options D A))

theorem optimizer_objective_bits (B : ℕ) (three : 3 ≤ B)
    (buying_bits : ∀ a option, RAM.ratBits (buying a option) ≤ B)
    (rental_bits : ∀ a option, RAM.ratBits (rental a option) ≤ B)
    (demand_bits : ∀ i, RAM.ratBits (D.demand i) ≤ B) (j : Fin d) :
    RAM.ratBits (RationalLPEncoding.objective (programProblem D default buying rental) columns j) ≤
      graphObjectiveBits (A := A) D B := by
  have estimate := CompactMenu.objective_basis_bits (data D)
    (nodePrice D default buying) (nodePrice D default rental) (columns j) B
    (nodePrice_bits D default buying B three buying_bits)
    (nodePrice_bits D default rental B three rental_bits) demand_bits
  simpa [RationalLPEncoding.objective, programProblem, CompactMenu.basis,
    PrimalDual.ratBits_neg, graphObjectiveBits, Options, MenuOptionExtension.sharedOption_count] using estimate

/-- The entire actual optimizer tape has polynomial bit length in the
graph/menu dimensions and the original rational coefficient bit bound. -/
theorem optimizerInput_polynomial_bits (B : ℕ) (three : 3 ≤ B)
    (buying_bits : ∀ a option, RAM.ratBits (buying a option) ≤ B)
    (rental_bits : ∀ a option, RAM.ratBits (rental a option) ≤ B)
    (demand_bits : ∀ i, RAM.ratBits (D.demand i) ≤ B) :
    RAM.totalBits (optimizerInput D default buying rental rows columns) ≤
      3 * (m * d + m) + d * graphObjectiveBits (A := A) D B := by
  rw [optimizerInput_bits]
  apply Nat.add_le_add_left
  simp only [RAM.totalBits, List.map_ofFn, List.sum_ofFn]
  calc
    _ ≤ ∑ _j : Fin d, graphObjectiveBits (A := A) D B :=
      Finset.sum_le_sum (fun j _ => optimizer_objective_bits D default buying rental columns B three
        buying_bits rental_bits demand_bits j)
    _ = _ := by simp

end GraphCompactMenu
end BuyAtBulkTight.Tariff

#print axioms BuyAtBulkTight.Tariff.CompactMenu.objective_basis_bits
#print axioms BuyAtBulkTight.Tariff.GraphCompactMenu.optimizerInput_polynomial_bits
