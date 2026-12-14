import BuyAtBulkTight.Tariff.CompactMenuMachineOutput
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.PrimalDual.Layout

/-! Physical input-cell identities and exact size of the compact LP tape.
Every matrix and right-hand-side entry uses three rational-encoding bits;
only the objective tape depends on demands and menu coefficients. -/

set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Tariff.GraphCompactMenu
open BuyAtBulk OAI.Optimization.LinearProgramming
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable (D : GraphData) {A : Fin D.resourceCount → Type} [∀ a, Fintype (A a)]
variable (default : (a : Fin D.resourceCount) → A a)
variable (buying rental : (a : Fin D.resourceCount) → A a → ℚ)
variable {m d : ℕ}
variable (rows : Fin m ≃ CompactMenu.ConstraintIndex D.requestCount (Options D A))
variable (columns : Fin d ≃ CompactMenu.VariableIndex D.requestCount (Options D A))

theorem optimizerInput_length : (optimizerInput D default buying rental rows columns).length =
    m * d + m + d := by
  simp [optimizerInput, RationalLPEncoding.input, PrimalDual.lpInput_length]

theorem optimizerInput_matrix (i : Fin m) (j : Fin d) :
    (RAM.start [m, d] (optimizerInput D default buying rental rows columns)).data (i.val * d + j.val) =
      (programProblem D default buying rental).row (rows i) (Pi.single (columns j) 1) := by
  exact PrimalDual.optInputWord_matrix _ _ _ i j

theorem optimizerInput_bound (i : Fin m) :
    (RAM.start [m, d] (optimizerInput D default buying rental rows columns)).data (m * d + i.val) =
      (programProblem D default buying rental).bound (rows i) := by
  exact PrimalDual.optInputWord_rhs _ _ _ i

theorem optimizerInput_objective (j : Fin d) :
    (RAM.start [m, d] (optimizerInput D default buying rental rows columns)).data
        (m * d + m + j.val) =
      -(programProblem D default buying rental).objective (Pi.single (columns j) 1) := by
  exact PrimalDual.optInputWord_obj _ _ _ j

private theorem small_bits (q : ℚ) (small : CompactMenu.SmallCoefficient q) : RAM.ratBits q = 3 := by
  rcases small with rfl | rfl | rfl <;> decide

theorem optimizer_matrix_bits (i : Fin m) (j : Fin d) :
    RAM.ratBits (RationalLPEncoding.matrix (programProblem D default buying rental) rows columns i j) = 3 :=
  small_bits _ (CompactMenu.matrix_small (data D) _ _ (rows i) (columns j))

theorem optimizer_bound_bits (i : Fin m) :
    RAM.ratBits (RationalLPEncoding.bound (programProblem D default buying rental) rows i) = 3 :=
  small_bits _ (CompactMenu.bound_small (data D) _ _ (rows i))

private theorem totalBits_const (xs : List ℚ) (n : ℕ)
    (bits : ∀ q ∈ xs, RAM.ratBits q = n) : RAM.totalBits xs = xs.length * n := by
  induction xs with
  | nil => simp [RAM.totalBits]
  | cons q rest ih =>
    have first := bits q (by simp)
    have remaining := ih (fun z hz => bits z (List.mem_cons_of_mem _ hz))
    change RAM.ratBits q + RAM.totalBits rest = (rest.length + 1) * n
    rw [first, remaining]
    simp [Nat.add_mul, Nat.add_comm]

/-- Exact bit count of the constraint part, independent of all menu prices
and demands. The objective's actual encoded size is retained separately. -/
theorem optimizerInput_bits :
    RAM.totalBits (optimizerInput D default buying rental rows columns) =
      3 * (m * d + m) + RAM.totalBits
        (List.ofFn (RationalLPEncoding.objective (programProblem D default buying rental) columns)) := by
  unfold optimizerInput RationalLPEncoding.input
  rw [show ∀ xs ys : List ℚ, RAM.totalBits (xs ++ ys) = RAM.totalBits xs + RAM.totalBits ys by
    intro xs ys; simp [RAM.totalBits]]
  congr 1
  rw [totalBits_const _ 3, PrimalDual.lpInput_length, Nat.mul_comm]
  intro q hq
  simp only [lpInput, List.mem_append, List.mem_flatten, List.mem_ofFn] at hq
  rcases hq with ⟨_, ⟨i, rfl⟩, entry⟩ | ⟨i, rfl⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp entry
    exact optimizer_matrix_bits D default buying rental rows columns i j
  · exact optimizer_bound_bits D default buying rental rows i

end BuyAtBulkTight.Tariff.GraphCompactMenu

#print axioms BuyAtBulkTight.Tariff.GraphCompactMenu.optimizerInput_bits
