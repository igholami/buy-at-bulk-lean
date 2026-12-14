import BuyAtBulkTight.Solver.SequentialCarrierSize
import BuyAtBulkTight.Solver.SparseOriginalRational
import BuyAtBulkTight.Solver.SequentialPositiveCoordinateBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-!
# Magnitudes of the original-graph solver's actual parameters

Write `n = |V|`, `h = requestCount`, and `K = accuracyReciprocal eps`.
The existing run uses the full subdivision carrier
`n + (n+1).choose 2 + 2*h`, not the sparse carrier of an individual
flow subproblem.  We retain these exact choices and bound them uniformly
in both `n` and `h`:

* the carrier has size at most `(n+h+1)^2`;
* `M ≤ (n+h+1)^2*h^2*K^2 ≤ (n+h+K+1)^6`;
* `Q ≤ 2*(n+h+1)^2*h*K ≤ 2*(n+h+K+1)^4`;
* the positive branch's chosen horizon satisfies
  `T ≤ 9*K^2*log(n+h+K+1)`.

The binary-length bounds use `Nat.size` and `Nat.log`.  None of these
statements assumes that the request count is bounded by the graph size.
They are magnitude and horizon theorems, not execution-time theorems.
-/

set_option autoImplicit false

noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.OriginalParameterBounds
open BuyAtBulk

/-- Elementary bound on the exact full subdivision carrier. -/
theorem carrier_polynomial (n h : ℕ) :
    n + (n+1).choose 2 + 2*h ≤ (n+h+1)^2 := by
  have hc : (n+1).choose 2 ≤ (n+1)*n := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_le_self _ _
  nlinarith [Nat.zero_le (n*h), Nat.zero_le (h^2)]

theorem carrier_card_le (D : GraphData) :
    Fintype.card (NodeReduction.Vertex D) ≤
      (Fintype.card D.Vertex + D.requestCount + 1)^2 := by
  rw [GraphBridge.carrier_card]
  exact carrier_polynomial _ _

theorem denominator_le_polynomial (D : GraphData) (K : ℕ) :
    denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K ≤
      (Fintype.card D.Vertex + D.requestCount + 1)^2 * D.requestCount^2 * K^2 := by
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (carrier_card_le D))

theorem denominator_le_joint_power (D : GraphData) (K : ℕ) :
    denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K ≤
      (Fintype.card D.Vertex + D.requestCount + K + 1)^6 := by
  let B := Fintype.card D.Vertex + D.requestCount + K + 1
  have hS : Fintype.card D.Vertex + D.requestCount + 1 ≤ B := by dsimp [B]; omega
  have hh : D.requestCount ≤ B := by dsimp [B]; omega
  have hK : K ≤ B := by dsimp [B]; omega
  calc
    _ ≤ (Fintype.card D.Vertex + D.requestCount + 1)^2 * D.requestCount^2 * K^2 :=
      denominator_le_polynomial D K
    _ ≤ B^2 * B^2 * B^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hS 2)
        (Nat.pow_le_pow_left hh 2)) (Nat.pow_le_pow_left hK 2)
    _ = B^6 := by ring

theorem costScale_eq (D : GraphData) (K : ℕ) :
    costScale (Fintype.card (NodeReduction.Vertex D)) D.requestCount K =
      2*(Fintype.card D.Vertex + (Fintype.card D.Vertex+1).choose 2 +
        2*D.requestCount)*D.requestCount*K := by
  rw [costScale, GraphBridge.carrier_card]

theorem costScale_le_polynomial (D : GraphData) (K : ℕ) :
    costScale (Fintype.card (NodeReduction.Vertex D)) D.requestCount K ≤
      2*(Fintype.card D.Vertex + D.requestCount + 1)^2*D.requestCount*K := by
  exact Nat.mul_le_mul_right K
    (Nat.mul_le_mul_right D.requestCount (Nat.mul_le_mul_left 2 (carrier_card_le D)))

theorem costScale_le_joint_power (D : GraphData) (K : ℕ) :
    costScale (Fintype.card (NodeReduction.Vertex D)) D.requestCount K ≤
      2*(Fintype.card D.Vertex + D.requestCount + K + 1)^4 := by
  let B := Fintype.card D.Vertex + D.requestCount + K + 1
  have hS : Fintype.card D.Vertex + D.requestCount + 1 ≤ B := by dsimp [B]; omega
  have hh : D.requestCount ≤ B := by dsimp [B]; omega
  have hK : K ≤ B := by dsimp [B]; omega
  calc
    _ ≤ 2*(Fintype.card D.Vertex + D.requestCount + 1)^2*D.requestCount*K :=
      costScale_le_polynomial D K
    _ ≤ 2*B^2*B*B :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hS 2)) hh) hK
    _ = 2*B^4 := by ring

/-- The existing bounded-cost preprocessing uses the coefficient bound `h*Q`. -/
theorem coefficientBound_le_joint_power (D : GraphData) (K : ℕ) :
    D.requestCount * costScale (Fintype.card (NodeReduction.Vertex D)) D.requestCount K ≤
      2*(Fintype.card D.Vertex + D.requestCount + K + 1)^5 := by
  let B := Fintype.card D.Vertex + D.requestCount + K + 1
  have hh : D.requestCount ≤ B := by dsimp [B]; omega
  calc
    _ ≤ B*(2*B^4) := Nat.mul_le_mul hh (costScale_le_joint_power D K)
    _ = 2*B^5 := by ring

/-- Polynomial magnitudes imply a binary exponent bound with an explicit degree. -/
theorem lt_two_pow_of_le_power {x B d : ℕ} (hd : 0 < d) (bound : x ≤ B^d) :
    x < 2^(d*(Nat.log 2 B+1)) := by
  have hb : B < 2^(Nat.log 2 B+1) := Nat.lt_pow_succ_log_self (by decide) B
  calc
    x ≤ B^d := bound
    _ < (2^(Nat.log 2 B+1))^d := Nat.pow_lt_pow_left hb (Nat.ne_of_gt hd)
    _ = 2^(d*(Nat.log 2 B+1)) := by rw [← pow_mul, Nat.mul_comm]

theorem size_le_of_le_power {x B d : ℕ} (hd : 0 < d) (bound : x ≤ B^d) :
    x.size ≤ d*(Nat.log 2 B+1) :=
  Nat.size_le.mpr (lt_two_pow_of_le_power hd bound)

theorem log_le_of_le_power {x B d : ℕ} (hd : 0 < d) (bound : x ≤ B^d) :
    Nat.log 2 x + 1 ≤ d*(Nat.log 2 B+1) := by
  have hp : d*(Nat.log 2 B+1) ≠ 0 := by positivity
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow' hp (lt_two_pow_of_le_power hd bound))

theorem size_le_of_le_twice_power {x B d : ℕ} (hd : 0 < d) (bound : x ≤ 2*B^d) :
    x.size ≤ d*(Nat.log 2 B+1)+1 := by
  apply Nat.size_le.mpr
  have hb : B < 2^(Nat.log 2 B+1) := Nat.lt_pow_succ_log_self (by decide) B
  have hp : (2^(Nat.log 2 B+1))^d = 2^(d*(Nat.log 2 B+1)) := by
    rw [← pow_mul, Nat.mul_comm]
  calc
    x ≤ 2*B^d := bound
    _ < 2*(2^(Nat.log 2 B+1))^d :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hb (Nat.ne_of_gt hd)) (by decide)
    _ = 2^(d*(Nat.log 2 B+1)+1) := by rw [hp, pow_succ, Nat.mul_comm]

theorem denominator_bits (D : GraphData) (K : ℕ) :
    (denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K).size ≤
      6*(Nat.log 2 (Fintype.card D.Vertex + D.requestCount + K + 1)+1) :=
  size_le_of_le_power (by decide) (denominator_le_joint_power D K)

theorem denominator_log2 (D : GraphData) (K : ℕ) :
    Nat.log 2 (denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K)+1 ≤
      6*(Nat.log 2 (Fintype.card D.Vertex + D.requestCount + K + 1)+1) :=
  log_le_of_le_power (by decide) (denominator_le_joint_power D K)

theorem costScale_bits (D : GraphData) (K : ℕ) :
    (costScale (Fintype.card (NodeReduction.Vertex D)) D.requestCount K).size ≤
      4*(Nat.log 2 (Fintype.card D.Vertex + D.requestCount + K + 1)+1)+1 :=
  size_le_of_le_twice_power (by decide) (costScale_le_joint_power D K)

theorem coefficientBound_bits (D : GraphData) (K : ℕ) :
    (D.requestCount * costScale (Fintype.card (NodeReduction.Vertex D)) D.requestCount K).size ≤
      5*(Nat.log 2 (Fintype.card D.Vertex + D.requestCount + K + 1)+1)+1 :=
  size_le_of_le_twice_power (by decide) (coefficientBound_le_joint_power D K)

theorem twice_denominator_le_joint_power (D : GraphData) (K : ℕ)
    (hh : 0 < D.requestCount) :
    2*denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K ≤
      (Fintype.card D.Vertex + D.requestCount + K + 1)^7 := by
  let B := Fintype.card D.Vertex + D.requestCount + K + 1
  have hb : 2 ≤ B := by dsimp [B]; omega
  calc
    _ ≤ 2*B^6 := Nat.mul_le_mul_left 2 (denominator_le_joint_power D K)
    _ ≤ B*B^6 := Nat.mul_le_mul_right _ hb
    _ = B^7 := by ring

theorem denominator_log_bound (D : GraphData) (K : ℕ)
    (hh : 0 < D.requestCount) (hK : 0 < K) :
    Real.log (2*(denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K : ℝ)) ≤
      7*Real.log (Fintype.card D.Vertex + D.requestCount + K + 1 : ℕ) := by
  have hm : 0 < denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K :=
    denominator_pos (GraphBridge.carrier_positive D hh) hh hK
  have hmR : (0 : ℝ) < denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K :=
    by exact_mod_cast hm
  have bound : 2*(denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K : ℝ) ≤
      (Fintype.card D.Vertex + D.requestCount + K + 1 : ℝ)^7 := by
    exact_mod_cast twice_denominator_le_joint_power D K hh
  have result := Real.log_le_log (by positivity :
    0 < 2*(denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K : ℝ)) bound
  simpa only [Real.log_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using result

/-- The exact natural-valued sweep count is bounded logarithmically. -/
theorem sweepCount_le_nat (D : GraphData) (K : ℕ)
    (hh : 0 < D.requestCount) (hK : 0 < K) :
    sweepCount (denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K) K ≤
      7*K^2*⌈Real.log (Fintype.card D.Vertex + D.requestCount + K + 1 : ℕ)⌉₊ := by
  have bound := denominator_log_bound D K hh hK
  have rounded :
      ⌈Real.log (2*(denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K : ℝ))⌉₊ ≤
        7*⌈Real.log (Fintype.card D.Vertex + D.requestCount + K + 1 : ℕ)⌉₊ := by
    apply Nat.ceil_le.mpr
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    linarith [Nat.le_ceil (Real.log (Fintype.card D.Vertex + D.requestCount + K + 1 : ℕ))]
  simpa only [sweepCount, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    Nat.mul_le_mul_left (K^2) rounded

/-- Explicit real inequality witnessing `T = O(K² log(n+h+K+1))`. -/
theorem sweepCount_le_log (D : GraphData) (K : ℕ)
    (hh : 0 < D.requestCount) (hK : 0 < K) :
    (sweepCount (denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K) K : ℝ) ≤
      9*(K : ℝ)^2*Real.log (Fintype.card D.Vertex + D.requestCount + K + 1 : ℕ) := by
  let M := denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K
  let B := Fintype.card D.Vertex + D.requestCount + K + 1
  have hm : 0 < M := denominator_pos (GraphBridge.carrier_positive D hh) hh hK
  have hmR : (1 : ℝ) ≤ M := by exact_mod_cast hm
  have hnonneg : 0 ≤ Real.log (2*(M : ℝ)) := Real.log_nonneg (by linarith)
  have hceil : (⌈Real.log (2*(M : ℝ))⌉₊ : ℝ) ≤ Real.log (2*(M : ℝ))+1 :=
    (Nat.ceil_lt_add_one hnonneg).le
  have hb : (2 : ℝ) ≤ B := by exact_mod_cast (show 2 ≤ B by dsimp [B]; omega)
  have hhalf : (1/2 : ℝ) ≤ Real.log (2 : ℝ) := by
    have lower := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at lower
    exact lower
  have hlogB : (1/2 : ℝ) ≤ Real.log (B : ℝ) :=
    hhalf.trans (Real.log_le_log (by norm_num) hb)
  have hlogM : Real.log (2*(M : ℝ)) ≤ 7*Real.log (B : ℝ) :=
    denominator_log_bound D K hh hK
  change ((K^2*⌈Real.log (2*(M : ℝ))⌉₊ : ℕ) : ℝ) ≤ _
  push_cast
  calc
    _ ≤ (K : ℝ)^2*(Real.log (2*(M : ℝ))+1) :=
      mul_le_mul_of_nonneg_left hceil (sq_nonneg _)
    _ ≤ (K : ℝ)^2*(9*Real.log (B : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = 9*(K : ℝ)^2*Real.log (B : ℝ) := by ring
    _ = 9*(K : ℝ)^2*Real.log
        ((Fintype.card D.Vertex : ℝ) + D.requestCount + K + 1) := by
      simp only [B, Nat.cast_add, Nat.cast_one]

/-- This applies, in particular, to every maintained opening numerator for
which the existing grid invariant gives `a ≤ 2*M`. -/
theorem gridNumerator_bits (D : GraphData) (K : ℕ) (hh : 0 < D.requestCount)
    {a : ℕ} (ha : a ≤ 2*denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K) :
    a.size ≤ 7*(Nat.log 2 (Fintype.card D.Vertex + D.requestCount + K + 1)+1) :=
  size_le_of_le_power (by decide) (ha.trans (twice_denominator_le_joint_power D K hh))

/-- The chosen integer accuracy parameter is itself bounded by the requested
reciprocal accuracy. -/
theorem accuracyReciprocal_le {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1) :
    (accuracyReciprocal eps : ℝ) ≤ 10/eps := by
  have hc := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 9/eps)).le
  have hi : (1 : ℝ) ≤ 1/eps := (le_div_iff₀ heps).mpr (by simpa using heps1)
  change (⌈(9 : ℝ)/eps⌉₊ : ℝ) ≤ _
  calc
    _ ≤ 9/eps+1 := hc
    _ ≤ 9/eps+1/eps := add_le_add le_rfl hi
    _ = 10/eps := by ring

local instance originalSizeDecEq (D : GraphData) : DecidableEq D.Vertex := Classical.decEq _
local instance originalSizeDecRel (D : GraphData) : DecidableRel D.graph.Adj := Classical.decRel _

/-- The original paper's graph-size quantity `r = |V| + |E|`, with no
request-count restriction. It differs from `D.resourceCount` when some
vertices or edges have no listed paid resource. -/
def graphSize (D : GraphData) : ℕ := Fintype.card D.Vertex + D.graph.edgeFinset.card

theorem vertex_card_le_graphSize (D : GraphData) : Fintype.card D.Vertex ≤ graphSize D :=
  Nat.le_add_right _ _

/-- Every listed resource occupies a distinct original vertex or an actual
original edge, so the resource inventory has at most `|V|+|E|` entries. -/
theorem resourceCount_le_graphSize (D : GraphData) : D.resourceCount ≤ graphSize D := by
  classical
  let label : Fin D.resourceCount → D.Vertex ⊕ D.graph.edgeFinset := fun a =>
    match location : D.location a with
    | .inl v => .inl v
    | .inr e => .inr ⟨e, SimpleGraph.mem_edgeFinset.mpr (by
        have valid := D.location_valid a
        simpa only [location] using valid)⟩
  let forget : D.Vertex ⊕ D.graph.edgeFinset → D.Vertex ⊕ Sym2 D.Vertex :=
    Sum.map id Subtype.val
  have recover (a : Fin D.resourceCount) : forget (label a) = D.location a := by
    dsimp only [label, forget]
    split <;> simp_all
  have injective : Function.Injective label := by
    intro a b equal
    apply D.location_injective
    exact (recover a).symm.trans ((congrArg forget equal).trans (recover b))
  have bound := Fintype.card_le_of_injective label injective
  simpa only [Fintype.card_fin, Fintype.card_sum, Fintype.card_coe, graphSize] using bound

theorem system_positiveResource_card_le_graphSize (D : GraphData) :
    Fintype.card (GraphBridge.system D).PositiveResource ≤ graphSize D :=
  (GraphBridge.system_positiveResource_card_le D).trans (resourceCount_le_graphSize D)

/-- The actual restricted and rounded compressed opening state has at most
`r = |V|+|E|` positive-coordinate entries, independently of request count. -/
theorem rounded_restricted_system_positiveResource_card_le_graphSize
    (D : GraphData) (B : ℝ) (Q : ℕ) (L : ℝ) :
    Fintype.card (((GraphBridge.system D).restrictedSystem B).rounded Q L).PositiveResource ≤
      graphSize D :=
  (GraphBridge.rounded_restricted_system_positiveResource_card_le D B Q L).trans
    (resourceCount_le_graphSize D)

theorem denominator_le_graphSize (D : GraphData) (K : ℕ) :
    denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K ≤
      (graphSize D + D.requestCount + 1)^2*D.requestCount^2*K^2 := by
  apply (denominator_le_polynomial D K).trans
  have hs : Fintype.card D.Vertex + D.requestCount + 1 ≤ graphSize D + D.requestCount + 1 :=
    Nat.add_le_add_right (Nat.add_le_add_right (vertex_card_le_graphSize D) _) _
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 2))

theorem denominator_le_graphSize_joint_power (D : GraphData) (K : ℕ) :
    denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K ≤
      (graphSize D + D.requestCount + K + 1)^6 := by
  apply (denominator_le_joint_power D K).trans
  apply Nat.pow_le_pow_left
  have := vertex_card_le_graphSize D
  omega

theorem costScale_le_graphSize (D : GraphData) (K : ℕ) :
    costScale (Fintype.card (NodeReduction.Vertex D)) D.requestCount K ≤
      2*(graphSize D + D.requestCount + 1)^2*D.requestCount*K := by
  apply (costScale_le_polynomial D K).trans
  have hs : Fintype.card D.Vertex + D.requestCount + 1 ≤ graphSize D + D.requestCount + 1 :=
    Nat.add_le_add_right (Nat.add_le_add_right (vertex_card_le_graphSize D) _) _
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hs 2)))

theorem sweepCount_le_graphSize (D : GraphData) (K : ℕ)
    (hh : 0 < D.requestCount) (hK : 0 < K) :
    (sweepCount (denominator (Fintype.card (NodeReduction.Vertex D)) D.requestCount K) K : ℝ) ≤
      9*(K : ℝ)^2*Real.log (graphSize D + D.requestCount + K + 1 : ℕ) := by
  apply (sweepCount_le_log D K hh hK).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.log_le_log (by positivity)
  exact_mod_cast (show Fintype.card D.Vertex + D.requestCount + K + 1 ≤
    graphSize D + D.requestCount + K + 1 by have := vertex_card_le_graphSize D; omega)

theorem outputDenominator_eq (D : GraphData) (eps : ℝ) :
    SparseOriginal.outputDenominator D eps =
      (Fintype.card D.Vertex + (Fintype.card D.Vertex+1).choose 2 + 2*D.requestCount) *
        D.requestCount^2*(accuracyReciprocal eps)^2 :=
  GraphBridge.actual_grid_denominator D (accuracyReciprocal eps)

theorem outputDenominator_le (D : GraphData) (eps : ℝ) :
    SparseOriginal.outputDenominator D eps ≤
      (Fintype.card D.Vertex + D.requestCount + 1)^2 *
        D.requestCount^2*(accuracyReciprocal eps)^2 :=
  denominator_le_polynomial D (accuracyReciprocal eps)

theorem outputDenominator_le_joint_power (D : GraphData) (eps : ℝ) :
    SparseOriginal.outputDenominator D eps ≤
      (Fintype.card D.Vertex + D.requestCount + accuracyReciprocal eps + 1)^6 :=
  denominator_le_joint_power D (accuracyReciprocal eps)

theorem outputDenominator_bits (D : GraphData) (eps : ℝ) :
    (SparseOriginal.outputDenominator D eps).size ≤
      6*(Nat.log 2 (Fintype.card D.Vertex + D.requestCount + accuracyReciprocal eps + 1)+1) :=
  denominator_bits D (accuracyReciprocal eps)

theorem outputDenominator_log2 (D : GraphData) (eps : ℝ) :
    Nat.log 2 (SparseOriginal.outputDenominator D eps)+1 ≤
      6*(Nat.log 2 (Fintype.card D.Vertex + D.requestCount + accuracyReciprocal eps + 1)+1) :=
  denominator_log2 D (accuracyReciprocal eps)

theorem outputDenominator_le_graphSize (D : GraphData) (eps : ℝ) :
    SparseOriginal.outputDenominator D eps ≤
      (graphSize D + D.requestCount + 1)^2 * D.requestCount^2*(accuracyReciprocal eps)^2 :=
  denominator_le_graphSize D (accuracyReciprocal eps)

theorem outputDenominator_bits_graphSize (D : GraphData) (eps : ℝ) :
    (SparseOriginal.outputDenominator D eps).size ≤
      6*(Nat.log 2 (graphSize D + D.requestCount + accuracyReciprocal eps + 1)+1) :=
  size_le_of_le_power (by decide) (denominator_le_graphSize_joint_power D (accuracyReciprocal eps))

theorem output_sweepCount_le_nat (D : GraphData) (eps : ℝ)
    (hh : 0 < D.requestCount) (heps : 0 < eps) (heps1 : eps ≤ 1) :
    sweepCount (SparseOriginal.outputDenominator D eps) (accuracyReciprocal eps) ≤
      7*(accuracyReciprocal eps)^2 *
        ⌈Real.log (Fintype.card D.Vertex + D.requestCount + accuracyReciprocal eps + 1 : ℕ)⌉₊ := by
  have hk := accuracyReciprocal_ge heps heps1
  exact sweepCount_le_nat D (accuracyReciprocal eps) hh (by omega)

theorem output_sweepCount_le_log (D : GraphData) (eps : ℝ)
    (hh : 0 < D.requestCount) (heps : 0 < eps) (heps1 : eps ≤ 1) :
    (sweepCount (SparseOriginal.outputDenominator D eps) (accuracyReciprocal eps) : ℝ) ≤
      9*(accuracyReciprocal eps : ℝ)^2 *
        Real.log (Fintype.card D.Vertex + D.requestCount + accuracyReciprocal eps + 1 : ℕ) := by
  have hk := accuracyReciprocal_ge heps heps1
  exact sweepCount_le_log D (accuracyReciprocal eps) hh (by omega)

theorem output_sweepCount_le_graphSize (D : GraphData) (eps : ℝ)
    (hh : 0 < D.requestCount) (heps : 0 < eps) (heps1 : eps ≤ 1) :
    (sweepCount (SparseOriginal.outputDenominator D eps) (accuracyReciprocal eps) : ℝ) ≤
      9*(accuracyReciprocal eps : ℝ)^2 *
        Real.log (graphSize D + D.requestCount + accuracyReciprocal eps + 1 : ℕ) := by
  have hk := accuracyReciprocal_ge heps heps1
  exact sweepCount_le_graphSize D (accuracyReciprocal eps) hh (by omega)

#print axioms outputDenominator_le
#print axioms outputDenominator_bits
#print axioms costScale_bits
#print axioms coefficientBound_bits
#print axioms accuracyReciprocal_le
#print axioms output_sweepCount_le_log
#print axioms output_sweepCount_le_graphSize
#print axioms resourceCount_le_graphSize
#print axioms rounded_restricted_system_positiveResource_card_le_graphSize

end BuyAtBulkTight.Solver.Sequential.OriginalParameterBounds
