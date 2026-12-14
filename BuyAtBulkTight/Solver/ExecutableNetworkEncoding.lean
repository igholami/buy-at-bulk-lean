import BuyAtBulkTight.Solver.OneRequestExecutionMethod
import BuyAtBulkTight.External.WordRAM.Contract

set_option autoImplicit false

/-!
# Decoding the designated MCF program's output

`FiniteNetwork.toInstance` already preserves every capacity, demand, arc
identity, feasible flow, and real objective. This module adds an ordinary
recursive parser for the upstream variable-length signed-integer output.
For a correct answer on a feasible input, the parsed vector is integral and
optimal in the original finite network. The result's data are the parsed
words, rather than an optimum chosen independently from a theorem.

The execution adapter is parametric in an actual `RunsTo` certificate and
its proved answer correctness. Instantiating those certificates with the
fixed upstream program is a separate composition step. No running-time
bound for this parser or for input construction is asserted here.
-/

namespace BuyAtBulkTight.Solver.ExecutableNetworkEncoding

open MinCostFlow WordRAM

/-- Read one sign, limb count, and little-endian limb block. -/
def readInteger (width : ℕ) : List ℕ → Option (ℤ × List ℕ)
  | sign :: count :: words =>
      if (words.take count).length = count then
        let magnitude : ℕ := Nat.ofDigits (2 ^ width) (words.take count)
        some ((if sign = 0 then (magnitude : ℤ) else -(magnitude : ℤ)), words.drop count)
      else none
  | _ => none

theorem readInteger_encoded (width : ℕ) (value : ℤ) (tail : List ℕ) :
    readInteger width (encodeInt width value ++ tail) = some (value, tail) := by
  simp only [encodeInt, List.cons_append, readInteger,
    List.take_left, List.drop_left, Nat.ofDigits_digits, ite_true]
  by_cases negative : value < 0
  · simp only [ite_eq_left negative, Nat.one_ne_zero, ite_false]
    rw [Int.natCast_natAbs, abs_of_neg negative, neg_neg]
  · simp only [ite_eq_right negative, ite_true]
    rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]

/-- Read exactly `count` integer values, retaining the unconsumed suffix. -/
def readIntegers (width : ℕ) : ℕ → List ℕ → Option (List ℤ × List ℕ)
  | 0, words => some ([], words)
  | count + 1, words =>
      match readInteger width words with
      | none => none
      | some (value, rest) =>
          match readIntegers width count rest with
          | none => none
          | some (values, tail) => some (value :: values, tail)

theorem readIntegers_encoded (width : ℕ) (values : List ℤ) (tail : List ℕ) :
    readIntegers width values.length
      (values.flatMap (encodeInt width) ++ tail) = some (values, tail) := by
  induction values with
  | nil => rfl
  | cons value values induction =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc,
        readIntegers, readInteger_encoded, induction]

/-- Parse the success tag and exactly the encoded number of arc values. -/
def decodeAnswer (I : Instance) : List ℕ → Option (Fin I.m → ℤ)
  | 1 :: words =>
      match readIntegers I.limbWidth I.m words with
      | none => none
      | some (values, tail) =>
          if values.length = I.m ∧ tail = [] then
            some (fun e => values.getD e.val 0)
          else none
  | _ => none

theorem decodeAnswer_encoded (I : Instance) (flow : Fin I.m → ℤ) :
    decodeAnswer I (1 :: (List.finRange I.m).flatMap
      (fun e => encodeInt I.limbWidth (flow e))) = some flow := by
  have encoded : (List.finRange I.m).flatMap
      (fun e => encodeInt I.limbWidth (flow e)) =
      (List.ofFn flow).flatMap (encodeInt I.limbWidth) := by
    rw [List.ofFn_eq_map, List.flatMap_map]
  rw [encoded]
  have parsed := readIntegers_encoded I.limbWidth (List.ofFn flow) []
  simp only [List.length_ofFn, List.append_nil] at parsed
  simp only [decodeAnswer, parsed, List.length_ofFn,
    and_self, ite_true, Option.some.injEq]
  funext e
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using e.isLt)]
  simp only [List.getElem_ofFn]

noncomputable section

variable {V A : Type} [Fintype V] [Fintype A] (N : FiniteNetwork V A)

/-- The original result vector is obtained by parsing and applying the fixed
arc numbering. The default is unreachable for a correct feasible answer. -/
def decodedFlow (output : List ℕ) : A → ℤ :=
  N.decodeFlow ((decodeAnswer N.toInstance output).getD (fun _ => 0))

/-- The decoder never uses its fallback on a correct answer to a feasible
instance. -/
theorem decodeAnswer_success (feasible : ∃ f : A → ℝ, N.Feasible f)
    (output : List ℕ) (correct : N.toInstance.IsCorrectAnswer output) :
    ∃ flow, decodeAnswer N.toInstance output = some flow := by
  rcases correct with ⟨_, impossible⟩ | ⟨flow, _, rfl⟩
  · obtain ⟨f, feasible⟩ := feasible
    exact (impossible (N.encodeFlow f) ((N.encoded_feasible_iff f).mpr feasible)).elim
  · exact ⟨flow, decodeAnswer_encoded _ flow⟩

/-- Re-encoding the decoded vector gives the same complete output words. -/
theorem decodedFlow_encoding (feasible : ∃ f : A → ℝ, N.Feasible f)
    (output : List ℕ) (correct : N.toInstance.IsCorrectAnswer output) :
    output = 1 :: (List.finRange N.toInstance.m).flatMap
      (fun e => encodeInt N.toInstance.limbWidth (N.encodeFlow (decodedFlow N output) e)) := by
  rcases correct with ⟨_, impossible⟩ | ⟨flow, _, rfl⟩
  · obtain ⟨f, feasible⟩ := feasible
    exact (impossible (N.encodeFlow f) ((N.encoded_feasible_iff f).mpr feasible)).elim
  · simp only [decodedFlow, decodeAnswer_encoded, Option.getD_some, N.encode_decode]

/-- A feasible instance cannot take the infeasible-answer branch, so its
actual parsed output is optimal against all real feasible competitors. -/
theorem decodedFlow_optimal (feasible : ∃ f : A → ℝ, N.Feasible f)
    (output : List ℕ) (correct : N.toInstance.IsCorrectAnswer output) :
    N.Optimal (fun a => (decodedFlow N output a : ℝ)) := by
  rcases correct with ⟨_, impossible⟩ | ⟨flow, optimal, rfl⟩
  · obtain ⟨f, feasible⟩ := feasible
    exact (impossible (N.encodeFlow f) ((N.encoded_feasible_iff f).mpr feasible)).elim
  · apply (N.encoded_optimal_iff _).mp
    simp only [decodedFlow, decodeAnswer_encoded, Option.getD_some]
    change N.toInstance.IsMinCostFlow
      (fun j => (flow (N.arcEquiv (N.arcEquiv.symm j)) : ℝ))
    simpa only [Equiv.apply_symm_apply] using optimal

/-- An identified program execution, including its original input words. -/
structure ExecutedAnswer (program : Program) (wordConstant : ℕ) (coins : ℕ → Bool) where
  output : List ℕ
  cost : ℕ
  execution : RunsTo (wordSize wordConstant N.toInstance.encode)
    program N.toInstance.encode coins output cost
  correct : N.toInstance.IsCorrectAnswer output

/-- The certified result contains the parsed vector of this execution. -/
def resultOfExecution {program : Program} {wordConstant : ℕ} {coins : ℕ → Bool}
    (feasible : ∃ f : A → ℝ, N.Feasible f)
    (execution : ExecutedAnswer N program wordConstant coins) : N.IntegralFlowResult :=
  ⟨decodedFlow N execution.output,
    decodedFlow_optimal N feasible execution.output execution.correct⟩

@[simp] theorem resultOfExecution_flow {program : Program} {wordConstant : ℕ}
    {coins : ℕ → Bool} (feasible : ∃ f : A → ℝ, N.Feasible f)
    (execution : ExecutedAnswer N program wordConstant coins) :
    (resultOfExecution N feasible execution).flow =
      N.decodeFlow ((decodeAnswer N.toInstance execution.output).getD (fun _ => 0)) := rfl

/-- A result-producing interface obtained from the designated executions.
This intermediate adapter does not postulate their existence. -/
def integralMethodOfExecutions (program : Program) (wordConstant : ℕ) (coins : ℕ → Bool)
    (execute : ∀ {V A : Type} [Fintype V] [Fintype A] (N : FiniteNetwork V A),
      (∃ f : A → ℝ, N.Feasible f) → ExecutedAnswer N program wordConstant coins) :
    Sequential.OneRequestExecution.IntegralMethod :=
  fun N feasible => resultOfExecution N feasible (execute N feasible)

end

end BuyAtBulkTight.Solver.ExecutableNetworkEncoding

#print axioms BuyAtBulkTight.Solver.ExecutableNetworkEncoding.readInteger_encoded
#print axioms BuyAtBulkTight.Solver.ExecutableNetworkEncoding.decodedFlow_optimal
