import BuyAtBulkTight.Solver.ExecutableNetworkBounds

set_option autoImplicit false

/-!
# Encoded-input and instruction bounds for a network call

The time envelope keeps the upstream exponent at the actual arc count.
Only its base is enlarged to the proved arc bound. Absolute value handles
the upstream statement's unrestricted real time constant. Thus no
monotonicity or sign assumption absent from that statement is introduced.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableNetworkBounds

open MinCostFlow WordRAM

/-- Bounds on the actual upstream instance and its actual encoded words. -/
structure EncodingBounds (I : Instance) (n m capacity cost demand : ℕ) : Prop where
  vertices : I.n ≤ n
  arcs : I.m ≤ m
  capacities : I.maxCapacity ≤ max capacity demand
  costs : I.maxCost ≤ cost
  bit_length : I.bitLength ≤ bitBound n m capacity cost demand
  encoded_length : I.encode.length ≤ lengthBound n m capacity cost demand
  encoded_values : ∀ value ∈ I.encode, value ≤ valueBound n m capacity cost demand
  word_size : ∀ constant,
    wordSize constant I.encode ≤ wordBound constant n m capacity cost demand

theorem encodingBounds_of_data (I : Instance) (valid : I.IsValid)
    (n m capacity cost demand : ℕ) (vertices : I.n ≤ n) (arcs : I.m ≤ m)
    (bounded : DataBounds I capacity cost demand) :
    EncodingBounds I n m capacity cost demand :=
  ⟨vertices, arcs, (maxima_le I capacity cost demand bounded).1,
    (maxima_le I capacity cost demand bounded).2,
    bitLength_le I valid n m capacity cost demand vertices arcs bounded,
    encoding_length_le I valid n m capacity cost demand vertices arcs bounded,
    fun _ member => encoding_member_le I valid n m capacity cost demand vertices arcs bounded member,
    fun constant => encoding_wordSize_le I valid constant n m capacity cost demand vertices arcs bounded⟩

theorem finiteNetwork_dataBounds {V A : Type*} [Fintype V] [Fintype A]
    (N : FiniteNetwork V A) (capacity cost demand : ℕ)
    (inputs : Sequential.SparseRestricted.NetworkInputBounds N capacity cost demand) :
    DataBounds N.toInstance capacity cost demand := by
  constructor
  · intro e member
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
    have bounds := inputs.1 ((Fintype.equivFin A).symm j)
    change (N.lower _).natAbs ≤ capacity ∧ (N.upper _).natAbs ≤ capacity ∧ (N.cost _).natAbs ≤ cost
    rw [bounds.1, Int.natAbs_zero]
    exact ⟨Nat.zero_le _, bounds.2.2.1, bounds.2.2.2⟩
  · intro z member
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
    exact inputs.2 ((Fintype.equivFin V).symm j)

theorem finiteNetwork_encodingBounds {V A : Type*} [Fintype V] [Fintype A]
    (N : FiniteNetwork V A) (n m capacity cost demand : ℕ)
    (vertices : N.toInstance.n ≤ n) (arcs : N.toInstance.m ≤ m)
    (inputs : Sequential.SparseRestricted.NetworkInputBounds N capacity cost demand) :
    EncodingBounds N.toInstance n m capacity cost demand :=
  encodingBounds_of_data N.toInstance N.toInstance_valid n m capacity cost demand vertices arcs
    (finiteNetwork_dataBounds N capacity cost demand inputs)

/-- A numeric envelope for one actual upstream instruction count. The
actual arc count is retained in the exponent's argument. -/
def timeEnvelope (constant : ℝ) (exponent : ℕ → ℝ) (actualArcs n m capacity cost demand : ℕ) : ℝ :=
  |constant| * n + ((m : ℝ) + 2) ^ (1 + max (exponent actualArcs) 0) *
    Real.log ((max capacity demand : ℕ) + (2 : ℝ)) * Real.log ((cost : ℝ) + 2)

theorem timeBound_le (I : Instance) (constant : ℝ) (exponent : ℕ → ℝ)
    (n m capacity cost demand : ℕ) (bounds : EncodingBounds I n m capacity cost demand) :
    timeBound constant exponent I ≤ timeEnvelope constant exponent I.m n m capacity cost demand := by
  have vertexPart : constant * (I.n : ℝ) ≤ |constant| * (n : ℝ) :=
    mul_le_mul (le_abs_self constant) (by exact_mod_cast bounds.vertices)
      (Nat.cast_nonneg _) (abs_nonneg _)
  have base : 1 ≤ (I.m : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) I.m; linarith
  have exponentPart : 1 + exponent I.m ≤ 1 + max (exponent I.m) 0 := by
    linarith [le_max_left (exponent I.m) 0]
  have nonnegExponent : 0 ≤ 1 + max (exponent I.m) 0 := by
    have := le_max_right (exponent I.m) 0
    linarith
  have power : ((I.m : ℝ) + 2) ^ (1 + exponent I.m) ≤
      ((m : ℝ) + 2) ^ (1 + max (exponent I.m) 0) :=
    (Real.rpow_le_rpow_of_exponent_le base exponentPart).trans
      (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.add_le_add_right bounds.arcs 2) nonnegExponent)
  have capacityLog : Real.log ((I.maxCapacity : ℝ) + 2) ≤
      Real.log ((max capacity demand : ℕ) + (2 : ℝ)) :=
    Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.add_le_add_right bounds.capacities 2)
  have costLog : Real.log ((I.maxCost : ℝ) + 2) ≤ Real.log ((cost : ℝ) + 2) :=
    Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.add_le_add_right bounds.costs 2)
  have capNonneg : 0 ≤ Real.log ((I.maxCapacity : ℝ) + 2) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) I.maxCapacity; linarith)
  have costNonneg : 0 ≤ Real.log ((I.maxCost : ℝ) + 2) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) I.maxCost; linarith)
  have capUpperNonneg : 0 ≤ Real.log ((max capacity demand : ℕ) + (2 : ℝ)) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (max capacity demand); linarith)
  have powerNonneg : 0 ≤ ((m : ℝ) + 2) ^ (1 + max (exponent I.m) 0) :=
    Real.rpow_nonneg (by positivity) _
  exact add_le_add vertexPart (mul_le_mul
    (mul_le_mul power capacityLog capNonneg powerNonneg) costLog costNonneg
    (mul_nonneg powerNonneg capUpperNonneg))

end BuyAtBulkTight.Solver.ExecutableNetworkBounds

namespace BuyAtBulkTight.Solver.ExecutableMinCostFlow.Solver

open ExecutableNetworkBounds

theorem execution_resource_bound (solver : Solver) {V A : Type} [Fintype V] [Fintype A]
    (N : FiniteNetwork V A) (coins : ℕ → Bool) (n m capacity cost demand : ℕ)
    (bounds : EncodingBounds N.toInstance n m capacity cost demand) :
    ((solver.execution N coins).cost : ℝ) ≤
      timeEnvelope solver.timeConstant solver.exponent N.toInstance.m n m capacity cost demand ∧
    WordRAM.wordSize solver.wordConstant N.toInstance.encode ≤
      wordBound solver.wordConstant n m capacity cost demand :=
  ⟨(solver.execution_time_bound N coins).trans
      (timeBound_le N.toInstance solver.timeConstant solver.exponent n m capacity cost demand bounds),
    bounds.word_size solver.wordConstant⟩

end BuyAtBulkTight.Solver.ExecutableMinCostFlow.Solver

#print axioms BuyAtBulkTight.Solver.ExecutableNetworkBounds.finiteNetwork_encodingBounds
#print axioms BuyAtBulkTight.Solver.ExecutableMinCostFlow.Solver.execution_resource_bound
