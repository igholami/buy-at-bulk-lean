import BuyAtBulkTight.Solver.ExecutableEncodedArrayCall
import BuyAtBulkTight.Solver.ExecutableFinMinCostFlow

set_option autoImplicit false

/-!
# The native-index MCF call returns its actual contiguous flow array

The same fixed runner/decoder program is instantiated with the direct Fin
encoding. Its final vector is `List.ofFn` of the actual returned flow in
native order. There is no permutation table or uncosted reindexing step.
The auxiliary recovery network can therefore pass this array directly to
the proved label traversal once its graph layout has been constructed.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableFinMinCostFlow

open WordRAM MinCostFlow ExecutableMinCostFlow ExecutableFinNetworkEncoding
open ExecutableFlowDecoder ExecutableOutputFlow ExecutableNetworkBounds

variable (solver : ExecutableMinCostFlow.Solver) {n m : ℕ}
  (N : FiniteNetwork (Fin n) (Fin m)) (coins : ℕ → Bool)
  (feasible : ∃ flow, N.Feasible flow)

def nativeValues : List ℕ := List.ofFn (fun e => ((result solver N coins feasible).flow e).toNat)

theorem encodedFlow_list {K : Type*} (flow : Fin m → K) :
    List.ofFn (encodeFlow N flow) = List.ofFn flow := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, toInstance_m]
  · intro i left right
    simp only [List.getElem_ofFn, encodeFlow]
    congr 1

theorem native_output_eq (zeroLower : ∀ a, N.lower a = 0) :
    (answer solver N coins).output =
      1 :: valuesWords (toInstance N).limbWidth (nativeValues solver N coins feasible) := by
  rw [result_output solver N coins feasible]
  have encoded : (List.finRange (toInstance N).m).flatMap
      (fun e => encodeInt (toInstance N).limbWidth
        (encodeFlow N (result solver N coins feasible).flow e)) =
      (List.ofFn (encodeFlow N (result solver N coins feasible).flow)).flatMap
        (encodeInt (toInstance N).limbWidth) := by
    rw [List.ofFn_eq_map, List.flatMap_map]
  rw [encoded, encodedFlow_list]
  simp only [valuesWords, nativeValues, List.ofFn_eq_map, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro e _
  rw [natWords_eq_encodeInt,
    Int.toNat_of_nonneg (result_nonnegative N (result solver N coins feasible) zeroLower e)]

/-- The execution used by the fixed generic host procedure. Its fields are
the actual direct input, actual parsed native flow, and actual counted run. -/
def arrayExecution (zeroLower : ∀ a, N.lower a = 0) :
    ExecutableEncodedArrayCall.Execution solver coins where
  input := (toInstance N).encode
  limbWidth := (toInstance N).limbWidth
  values := nativeValues solver N coins feasible
  cost := (answer solver N coins).cost
  run := by
    have execution := (answer solver N coins).execution
    rw [native_output_eq solver N coins feasible zeroLower] at execution
    exact execution

theorem arrayExecution_values (zeroLower : ∀ a, N.lower a = 0) :
    (arrayExecution solver N coins feasible zeroLower).values =
      List.ofFn (fun e => ((result solver N coins feasible).flow e).toNat) := rfl

private theorem flatMap_length_le {α : Type*} (xs : List α) (f : α → List ℕ) (B : ℕ)
    (bounded : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs induction =>
      have head := bounded x List.mem_cons_self
      have tail := induction (fun y hy => bounded y (List.mem_cons_of_mem x hy))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega

theorem native_output_length_le (zeroLower : ∀ a, N.lower a = 0) (capacity : ℕ)
    (upperBound : ∀ a, (N.upper a).natAbs ≤ capacity) :
    (arrayExecution solver N coins feasible zeroLower).output.length ≤
      1 + m * integerWords capacity := by
  have nonnegative := result_nonnegative N (result solver N coins feasible) zeroLower
  have bounded := result_toNat_le N (result solver N coins feasible) capacity upperBound
  have lengths := flatMap_length_le (List.finRange m)
    (fun e => natWords (toInstance N).limbWidth ((result solver N coins feasible).flow e).toNat)
    (integerWords capacity) (by
      intro e _
      rw [natWords_eq_encodeInt]
      apply encodeInt_length_le _ (Nat.succ_pos _) _ capacity
      simp only [Int.natAbs_natCast]
      exact bounded e)
  simpa only [ExecutableEncodedArrayCall.Execution.output, arrayExecution, valuesWords,
    nativeValues, List.ofFn_eq_map, List.flatMap_map, List.length_cons,
    List.length_finRange, Nat.add_comm] using Nat.add_le_add_left lengths 1

/-- A counted fixed-program call yielding the native flow array, without
executing a chosen finite-type permutation. -/
theorem array_meetsContract (zeroLower : ∀ a, N.lower a = 0) (capacity : ℕ)
    (upperBound : ∀ a, (N.upper a).natAbs ≤ capacity)
    {w b : ℕ} {host : Program}
    (installed : host.HasAt b (ExecutableMinCostFlowArray.module solver b)) :
    MeetsContract w host b (ExecutableEncodedArrayCall.contract
      (arrayExecution solver N coins feasible zeroLower) w (1 + m * integerWords capacity)) :=
  ExecutableEncodedArrayCall.meetsContract _ installed
    (Nat.one_lt_two_pow (Nat.succ_ne_zero _)) _
    (native_output_length_le solver N coins feasible zeroLower capacity upperBound)

/-- The remaining vector-word premise follows from the network capacities,
so the caller supplies only a numerical host word budget. -/
theorem array_values_fit (zeroLower : ∀ a, N.lower a = 0) (capacity : ℕ)
    (upperBound : ∀ a, (N.upper a).natAbs ≤ capacity) {w : ℕ} (fits : capacity < 2 ^ w) :
    ∀ value ∈ (arrayExecution solver N coins feasible zeroLower).values, value < 2 ^ w := by
  intro value member
  obtain ⟨e, rfl⟩ := List.mem_ofFn.mp member
  exact (result_toNat_le N (result solver N coins feasible) capacity upperBound e).trans_lt fits

end BuyAtBulkTight.Solver.ExecutableFinMinCostFlow

#print axioms BuyAtBulkTight.Solver.ExecutableFinMinCostFlow.array_meetsContract
