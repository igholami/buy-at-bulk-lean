import BuyAtBulkTight.Solver.ExecutableFlowDecoder
import BuyAtBulkTight.Solver.ExecutableMinCostFlow
import BuyAtBulkTight.Solver.ExecutableNetworkBounds

set_option autoImplicit false

/-!
# The actual MCF output decoded into its numbered arc array

The output relation uses `FiniteNetwork.arcEquiv` explicitly. No identity
between that chosen numbering and a native `Fin` index is assumed. For
zero-lower-capacity networks, feasibility proves every returned coordinate
is nonnegative and bounded by its input capacity. The fixed decoder then
writes exactly those values, with linear instruction cost in their encoded
length. Reindexing this array for another representation remains explicit.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableOutputFlow

open WordRAM MinCostFlow ExecutableFlowDecoder ExecutableMinCostFlow
open ExecutableNetworkBounds

variable {V A : Type} [Fintype V] [Fintype A] (N : FiniteNetwork V A)

def flowValues (flow : A → ℤ) : List ℕ :=
  List.ofFn (fun e : Fin N.toInstance.m => (N.encodeFlow flow e).toNat)

theorem result_nonnegative (result : N.IntegralFlowResult) (zeroLower : ∀ a, N.lower a = 0) :
    ∀ a, 0 ≤ result.flow a := by
  intro a
  have bound := (result.optimal.1.2 a).1
  rw [zeroLower a, Int.cast_zero] at bound
  change (0 : ℝ) ≤ (result.flow a : ℝ) at bound
  exact_mod_cast bound

theorem result_toNat_le (result : N.IntegralFlowResult) (capacity : ℕ)
    (upperBound : ∀ a, (N.upper a).natAbs ≤ capacity) :
    ∀ a, (result.flow a).toNat ≤ capacity := by
  intro a
  have realBound := (result.optimal.1.2 a).2
  change (result.flow a : ℝ) ≤ (N.upper a : ℝ) at realBound
  have bound : result.flow a ≤ N.upper a := by exact_mod_cast realBound
  have magnitude := upperBound a
  omega

theorem output_eq_valuesWords (flow : A → ℤ) (nonnegative : ∀ a, 0 ≤ flow a) :
    1 :: (List.finRange N.toInstance.m).flatMap
      (fun e => encodeInt N.toInstance.limbWidth (N.encodeFlow flow e)) =
      1 :: valuesWords N.toInstance.limbWidth (flowValues N flow) := by
  simp only [valuesWords, flowValues, List.ofFn_eq_map, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro e _
  rw [natWords_eq_encodeInt]
  change encodeInt N.toInstance.limbWidth (flow (N.arcEquiv.symm e)) =
    encodeInt N.toInstance.limbWidth ((flow (N.arcEquiv.symm e)).toNat : ℤ)
  rw [Int.toNat_of_nonneg (nonnegative (N.arcEquiv.symm e))]

theorem flowValues_length (flow : A → ℤ) : (flowValues N flow).length = N.toInstance.m := by
  simp only [flowValues, List.length_ofFn]

/-- Reading the numbered arc array and applying the explicit inverse
representation gives back the same integral result. -/
theorem read_flowValues {flow : A → ℤ} (nonnegative : ∀ a, 0 ≤ flow a)
    {mem : ℕ → ℕ} {address : ℕ} (stored : ListAt mem address (flowValues N flow)) :
    N.decodeFlow (fun e => (mem (address + e.val) : ℤ)) = flow := by
  funext a
  have entry := stored (N.arcEquiv a).val (by
    rw [flowValues_length]
    exact (N.arcEquiv a).isLt)
  simp only [flowValues, List.getElem_ofFn, N.encodeFlow_arcEquiv] at entry
  change (mem (address + (N.arcEquiv a).val) : ℤ) = flow a
  rw [entry, Int.toNat_of_nonneg (nonnegative a)]

theorem method_output_eq_valuesWords (solver : ExecutableMinCostFlow.Solver)
    (coins : ℕ → Bool) (feasible : ∃ f : A → ℝ, N.Feasible f)
    (zeroLower : ∀ a, N.lower a = 0) :
    (solver.execution N coins).output =
      1 :: valuesWords N.toInstance.limbWidth
        (flowValues N (solver.integralMethod coins N feasible).flow) :=
  (solver.integralMethod_output N coins feasible).trans
    (output_eq_valuesWords N _ (result_nonnegative N _ zeroLower))

private theorem flatMap_length_le {α : Type*} (xs : List α) (f : α → List ℕ) (B : ℕ)
    (bounded : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs induction =>
      have head := bounded x List.mem_cons_self
      have tail := induction (fun y hy => bounded y (List.mem_cons_of_mem x hy))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega

theorem method_output_length_le (solver : ExecutableMinCostFlow.Solver)
    (coins : ℕ → Bool) (feasible : ∃ f : A → ℝ, N.Feasible f)
    (zeroLower : ∀ a, N.lower a = 0) (capacity : ℕ)
    (upperBound : ∀ a, (N.upper a).natAbs ≤ capacity) :
    (solver.execution N coins).output.length ≤ 1 + N.toInstance.m * integerWords capacity := by
  let result := solver.integralMethod coins N feasible
  have nonnegative := result_nonnegative N result zeroLower
  have bounded := result_toNat_le N result capacity upperBound
  rw [solver.integralMethod_output N coins feasible]
  have lengths := flatMap_length_le (List.finRange N.toInstance.m)
    (fun e => encodeInt N.toInstance.limbWidth (N.encodeFlow result.flow e))
    (integerWords capacity) (by
      intro e _
      apply encodeInt_length_le _ (Nat.succ_pos _) _ capacity
      rw [show (N.encodeFlow result.flow e).natAbs =
        (result.flow (N.arcEquiv.symm e)).toNat by
          have nonneg := nonnegative (N.arcEquiv.symm e)
          change (result.flow (N.arcEquiv.symm e)).natAbs = _
          omega]
      exact bounded _)
  dsimp only [result] at lengths
  simp only [List.length_cons, List.length_finRange] at *
  omega

/-- Starting at the words immediately after the success tag, the fixed
decoder writes the actual selected flow and preserves all other addresses. -/
theorem method_output_decodes (solver : ExecutableMinCostFlow.Solver)
    (coins : ℕ → Bool) (feasible : ∃ f : A → ℝ, N.Feasible f)
    (zeroLower : ∀ a, N.lower a = 0) (capacity : ℕ)
    (upperBound : ∀ a, (N.upper a).natAbs ≤ capacity)
    {w b : ℕ} {program : Program}
    (installed : program.HasAt b (decodeModule b))
    (smallWords : 2 < 2 ^ w) (baseWord : MinCostFlow.Num.base N.toInstance.limbWidth < 2 ^ w)
    (capacityWord : capacity < 2 ^ w)
    (mem : ℕ → ℕ) (input output pos : ℕ) (hostCoins : ℕ → Bool)
    (inputAt : ListAt mem input (solver.execution N coins).output)
    (before : input + (solver.execution N coins).output.length ≤ output)
    (space : output + N.toInstance.m < 2 ^ w) :
    ∃ outcome finalState cost,
      Runs w program hostCoins (decodeBody b (b + 1))
        (startState [input + 1, N.toInstance.m, MinCostFlow.Num.base N.toInstance.limbWidth, output]
          mem pos) outcome finalState cost ∧
      ListAt finalState.mem output (flowValues N (solver.integralMethod coins N feasible).flow) ∧
      (∀ address, address < output ∨ output + N.toInstance.m ≤ address →
        finalState.mem address = mem address) ∧
      cost ≤ 80 * (solver.execution N coins).output.length + 20 * N.toInstance.m + 10 := by
  let result := solver.integralMethod coins N feasible
  let values := flowValues N result.flow
  have output_eq := method_output_eq_valuesWords N solver coins feasible zeroLower
  have length_eq : (solver.execution N coins).output.length =
      (valuesWords N.toInstance.limbWidth values).length + 1 := by rw [output_eq]; rfl
  have values_length : values.length = N.toInstance.m := flowValues_length N _
  have inputValues : ListAt mem (input + 1) (valuesWords N.toInstance.limbWidth values) := by
    rw [output_eq] at inputAt
    exact (listAt_cons.mp inputAt).2
  have values_fit : ∀ value ∈ values, value < 2 ^ w := by
    intro value member
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp member
    exact (result_toNat_le N result capacity upperBound _).trans_lt capacityWord
  have contract := decode_meetsContract (w := w) (h := N.toInstance.limbWidth)
    smallWords (Nat.one_lt_two_pow (Nat.succ_ne_zero _)) installed values
  obtain ⟨body, bodyAt, outcome, finalState, cost, execution, post, bound⟩ :=
    contract [input + 1, N.toInstance.m, MinCostFlow.Num.base N.toInstance.limbWidth, output]
      mem pos hostCoins (by wram_words)
      ⟨input + 1, output, by rw [values_length], inputValues, by omega,
        by rw [values_length]; exact space, values_fit⟩
  have body_eq : body = decodeBody b (b + 1) := by
    rw [installed.head] at bodyAt
    exact Option.some.inj bodyAt.symm
  subst body
  refine ⟨outcome, finalState, cost, execution, post.2.1, ?_, ?_⟩
  · simpa only [List.getD_cons_zero, List.getD_cons_succ, values_length] using post.2.2
  · change cost ≤ 80 * (valuesWords N.toInstance.limbWidth values).length + 20 * values.length + 10 at bound
    omega

end BuyAtBulkTight.Solver.ExecutableOutputFlow

#print axioms BuyAtBulkTight.Solver.ExecutableOutputFlow.method_output_decodes
