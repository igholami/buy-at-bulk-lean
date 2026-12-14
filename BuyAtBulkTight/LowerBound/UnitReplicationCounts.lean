import BuyAtBulkTight.LowerBound.GraphSize

/-!
# Literal multiplicities and sizes in the unit-demand replication

This is the replication used in Corollary 14 of the authoritative paper:
divide old lengths by `q^m` and give a level-`j` request `(2*q)^(m-j-1)`
unit-demand copies. The counts below refer to that actual indexed family.
-/

set_option autoImplicit false
namespace BuyAtBulkTight.LowerBound.EdgeGap
open scoped BigOperators

def copyCount {m : ℕ} (q : ℕ) (i : Request m) : ℕ := (2 * q) ^ halfScale i

abbrev UnitRequest (m q : ℕ) := (i : Request m) × Fin (copyCount q i)

def unitRequestCount (m q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, 2 ^ j * (2 * q) ^ (m - j - 1)

theorem copyCount_positive {m q : ℕ} (hq : 0 < q) (i : Request m) :
    0 < copyCount q i := by unfold copyCount; positivity

theorem copyCount_demand {m q : ℕ} (hq : 0 < q) (i : Request m) :
    (copyCount q i : ℚ) = (q : ℚ) ^ m * demand q i := by
  have qpos : (0 : ℚ) < q := by exact_mod_cast hq
  have exponent : m = (i.1.val + 1) + halfScale i := by
    have h := level_add_halfScale i
    omega
  simp only [copyCount, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
    demand, halfWidth, connectorLength]
  rw [congrArg (fun k : ℕ => (q : ℚ) ^ k) exponent, pow_add, pow_succ]
  push_cast
  field_simp
  ring

theorem unitRequest_card (m q : ℕ) :
    Fintype.card (UnitRequest m q) = unitRequestCount m q := by
  simp only [UnitRequest, Fintype.card_sigma, Fintype.card_fin]
  rw [Fintype.sum_sigma]
  simp only [copyCount, halfScale, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => 2 ^ j * (2 * q) ^ (m - j - 1)) m

@[simp] theorem unitRequestCount_zero (q : ℕ) : unitRequestCount 0 q = 0 := by
  simp [unitRequestCount]

theorem unitRequestCount_succ (m q : ℕ) :
    unitRequestCount (m + 1) q = (2 * q) ^ m + 2 * unitRequestCount m q := by
  unfold unitRequestCount
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, Nat.add_sub_cancel, one_mul]
  rw [Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have exponents : m + 1 - (j + 1) - 1 = m - j - 1 := by omega
  rw [exponents, pow_succ]
  ring

theorem unitRequestCount_succ_bounds (q m : ℕ) (hq : 2 ≤ q) :
    (2 * q) ^ m ≤ unitRequestCount (m + 1) q ∧
      unitRequestCount (m + 1) q ≤ 2 * (2 * q) ^ m := by
  induction m with
  | zero => simp [unitRequestCount_succ]
  | succ m ih =>
    rw [unitRequestCount_succ (m + 1)]
    constructor
    · omega
    · have base : 4 ≤ 2 * q := by omega
      have grow := Nat.mul_le_mul_right ((2 * q) ^ m) base
      rw [pow_succ]
      nlinarith

theorem unitRequestCount_bounds (m q : ℕ) (hm : 0 < m) (hq : 2 ≤ q) :
    (2 * q) ^ (m - 1) ≤ unitRequestCount m q ∧
      unitRequestCount m q ≤ 2 * (2 * q) ^ (m - 1) := by
  simpa only [Nat.sub_add_cancel hm] using unitRequestCount_succ_bounds q (m - 1) hq

theorem chosen_unitRequestCount_positive (m : ℕ) (hm : 2 ≤ m) :
    0 < unitRequestCount m (m * m) := by
  have bound := (unitRequestCount_bounds m (m * m) (by omega) (by nlinarith)).1
  exact lt_of_lt_of_le (by positivity) bound

/-- The original subdivision size is at most twice the replicated pair count. -/
theorem chosen_original_scale_le_copies (m : ℕ) (hm : 2 ≤ m) :
    m * m * 2 ^ m ≤ 2 * unitRequestCount m (m * m) := by
  have bound := (unitRequestCount_bounds m (m * m) (by omega) (by nlinarith)).1
  have power : m * m ≤ (m * m) ^ (m - 1) := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (by nlinarith : 0 < m * m) (by omega : 1 ≤ m - 1)
  have grow := Nat.mul_le_mul_left (2 ^ (m - 1)) power
  have exp : m - 1 + 1 = m := by omega
  have step : 2 ^ m = 2 * 2 ^ (m - 1) := by
    calc
      2 ^ m = 2 ^ (m - 1 + 1) := congrArg (fun k : ℕ => 2 ^ k) exp.symm
      _ = _ := by rw [pow_succ]; ring
  rw [mul_pow] at bound
  rw [step]
  nlinarith

theorem chosen_vertices_le_copies (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (Vertex m (chosenExponent m)) ≤ 12 * unitRequestCount m (m * m) := by
  have old := chosen_vertex_bound m hm
  have copies := chosen_original_scale_le_copies m hm
  nlinarith

theorem chosen_edges_le_copies (m : ℕ) (hm : 2 ≤ m) :
    edgeCount m (chosenExponent m) ≤ 16 * unitRequestCount m (m * m) := by
  have old := chosen_edge_bound m hm
  have copies := chosen_original_scale_le_copies m hm
  nlinarith

end BuyAtBulkTight.LowerBound.EdgeGap

#print axioms BuyAtBulkTight.LowerBound.EdgeGap.copyCount_demand
#print axioms BuyAtBulkTight.LowerBound.EdgeGap.unitRequest_card
#print axioms BuyAtBulkTight.LowerBound.EdgeGap.chosen_vertices_le_copies
#print axioms BuyAtBulkTight.LowerBound.EdgeGap.chosen_edges_le_copies
