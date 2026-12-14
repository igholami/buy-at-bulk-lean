import BuyAtBulkTight.Solver.ExecutableMinCostFlow
import BuyAtBulkTight.Solver.SparseOracleMagnitude
import Mathlib.Data.Nat.Digits.Lemmas

set_option autoImplicit false

/-!
# Bounds for the actual MCF input words

Coordinate bounds on a finite network imply bounds on the upstream
instance's capacity and cost maxima, bit length, encoded list length,
encoded words, and chosen machine word size. These facts concern the
actual `toInstance.encode`, including signed capacities and demands.
They do not charge construction or decoding instructions.
-/

namespace BuyAtBulkTight.Solver.ExecutableNetworkBounds

open MinCostFlow WordRAM

def integerBits (bound : ℕ) : ℕ := Nat.log 2 bound + 2
def integerWords (bound : ℕ) : ℕ := Nat.log 2 bound + 3

def bitBound (n m capacity cost demand : ℕ) : ℕ :=
  integerBits n + integerBits m +
    m * (2 * integerBits n + 2 * integerBits capacity + integerBits cost) +
    n * integerBits demand

def lengthBound (n m capacity cost demand : ℕ) : ℕ :=
  3 + m * (2 + 2 * integerWords capacity + integerWords cost) +
    n * integerWords demand

def valueBound (n m capacity cost demand : ℕ) : ℕ :=
  n + m + capacity + cost + demand + bitBound n m capacity cost demand + 3

def wordBound (constant n m capacity cost demand : ℕ) : ℕ :=
  constant * (Nat.log 2 (lengthBound n m capacity cost demand +
    valueBound n m capacity cost demand + 2) + 1)

private theorem map_sum_le {α : Type*} (xs : List α) (f : α → ℕ) (B : ℕ)
    (bounded : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs induction =>
      have head := bounded x List.mem_cons_self
      have tail := induction (fun y hy => bounded y (List.mem_cons_of_mem x hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

private theorem flatMap_length_le {α : Type*} (xs : List α) (f : α → List ℕ) (B : ℕ)
    (bounded : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs induction =>
      have head := bounded x List.mem_cons_self
      have tail := induction (fun y hy => bounded y (List.mem_cons_of_mem x hy))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega

private theorem foldr_max_le (xs : List ℕ) (B : ℕ)
    (bounded : ∀ x ∈ xs, x ≤ B) : xs.foldr max 0 ≤ B := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs induction =>
      exact max_le (bounded x List.mem_cons_self)
        (induction (fun y hy => bounded y (List.mem_cons_of_mem x hy)))

private theorem member_le_sum (xs : List ℕ) {x : ℕ} (member : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases member
  | cons y ys induction =>
      rcases List.mem_cons.mp member with rfl | tail
      · simp only [List.sum_cons]
        exact Nat.le_add_right _ _
      · exact (induction tail).trans (by simp only [List.sum_cons]; omega)

theorem intBits_le (z : ℤ) (B : ℕ) (bounded : z.natAbs ≤ B) :
    intBits z ≤ integerBits B :=
  Nat.add_le_add_right (Nat.log_mono_right bounded) 2

theorem integer_digits_length_le (width : ℕ) (positive : 0 < width) (z : ℤ) :
    (Nat.digits (2 ^ width) z.natAbs).length ≤ Nat.log 2 z.natAbs + 1 := by
  have base : 1 < 2 ^ width := Nat.one_lt_two_pow positive.ne'
  apply (Nat.digits_length_le_iff base z.natAbs).mpr
  exact (Nat.lt_pow_succ_log_self (b := 2) (by decide) z.natAbs).trans_le
    (Nat.pow_le_pow_left (show 2 ≤ 2 ^ width by omega) (Nat.log 2 z.natAbs + 1))

theorem encodeInt_length_le (width : ℕ) (positive : 0 < width)
    (z : ℤ) (B : ℕ) (bounded : z.natAbs ≤ B) :
    (encodeInt width z).length ≤ integerWords B := by
  have digits := integer_digits_length_le width positive z
  have logs := Nat.log_mono_right (b := 2) bounded
  simp only [encodeInt, List.length_cons, integerWords]
  omega

theorem encodeInt_member_le (width : ℕ) (positive : 0 < width)
    (z : ℤ) (B : ℕ) (bounded : z.natAbs ≤ B) {value : ℕ}
    (member : value ∈ encodeInt width z) : value ≤ B + 1 := by
  simp only [encodeInt, List.mem_cons] at member
  rcases member with rfl | rfl | digits
  · split <;> omega
  · have h := integer_digits_length_le width positive z
    have logs := Nat.log_le_self 2 z.natAbs
    omega
  · exact ((member_le_sum _ digits).trans (Nat.digit_sum_le _ _)).trans (by omega)

/-- Absolute bounds for all integer fields of an upstream instance. -/
def DataBounds (I : Instance) (capacity cost demand : ℕ) : Prop :=
  (∀ e ∈ I.edges, e.lower.natAbs ≤ capacity ∧ e.upper.natAbs ≤ capacity ∧
    e.cost.natAbs ≤ cost) ∧
  ∀ z ∈ I.demand, z.natAbs ≤ demand

theorem maxima_le (I : Instance) (capacity cost demand : ℕ)
    (bounded : DataBounds I capacity cost demand) :
    I.maxCapacity ≤ max capacity demand ∧ I.maxCost ≤ cost := by
  constructor
  · apply foldr_max_le
    intro value member
    rcases List.mem_append.mp member with edge | vertex
    · obtain ⟨e, edgeMember, rfl⟩ := List.mem_map.mp edge
      exact (max_le (bounded.1 e edgeMember).1 (bounded.1 e edgeMember).2.1).trans (le_max_left _ _)
    · obtain ⟨z, demandMember, rfl⟩ := List.mem_map.mp vertex
      exact (bounded.2 z demandMember).trans (le_max_right _ _)
  · apply foldr_max_le
    intro value member
    obtain ⟨e, edgeMember, rfl⟩ := List.mem_map.mp member
    exact (bounded.1 e edgeMember).2.2

theorem bitLength_le (I : Instance) (valid : I.IsValid)
    (n m capacity cost demand : ℕ) (vertices : I.n ≤ n) (arcs : I.m ≤ m)
    (bounded : DataBounds I capacity cost demand) :
    I.bitLength ≤ bitBound n m capacity cost demand := by
  have headN := intBits_le (I.n : ℤ) n (by simpa only [Int.natAbs_natCast] using vertices)
  have headM := intBits_le (I.m : ℤ) m (by simpa only [Int.natAbs_natCast] using arcs)
  have edges := map_sum_le I.edges Edge.bits
    (2 * integerBits n + 2 * integerBits capacity + integerBits cost) (by
      intro e member
      have tail := intBits_le (e.tail : ℤ) n
        (by simpa only [Int.natAbs_natCast] using (valid.1 e member).1.le.trans vertices)
      have head := intBits_le (e.head : ℤ) n
        (by simpa only [Int.natAbs_natCast] using (valid.1 e member).2.le.trans vertices)
      have lower := intBits_le e.lower capacity (bounded.1 e member).1
      have upper := intBits_le e.upper capacity (bounded.1 e member).2.1
      have price := intBits_le e.cost cost (bounded.1 e member).2.2
      unfold Edge.bits
      omega)
  have demands := map_sum_le I.demand intBits (integerBits demand)
    (fun z member => intBits_le z demand (bounded.2 z member))
  have edgeCount : I.edges.length ≤ m := arcs
  have demandCount : I.demand.length ≤ n := valid.2.trans_le vertices
  have edges' := edges.trans (Nat.mul_le_mul_right _ edgeCount)
  have demands' := demands.trans (Nat.mul_le_mul_right _ demandCount)
  unfold Instance.bitLength bitBound
  omega

theorem encoding_length_le (I : Instance) (valid : I.IsValid)
    (n m capacity cost demand : ℕ) (vertices : I.n ≤ n) (arcs : I.m ≤ m)
    (bounded : DataBounds I capacity cost demand) :
    I.encode.length ≤ lengthBound n m capacity cost demand := by
  have width : 0 < I.limbWidth := Nat.succ_pos _
  have edges := flatMap_length_le I.edges (Edge.encode I.limbWidth)
    (2 + 2 * integerWords capacity + integerWords cost) (by
      intro e member
      have lower := encodeInt_length_le _ width e.lower capacity (bounded.1 e member).1
      have upper := encodeInt_length_le _ width e.upper capacity (bounded.1 e member).2.1
      have price := encodeInt_length_le _ width e.cost cost (bounded.1 e member).2.2
      simp only [Edge.encode, List.length_cons, List.length_append]
      omega)
  have demands := flatMap_length_le I.demand (encodeInt I.limbWidth)
    (integerWords demand) (fun z member => encodeInt_length_le _ width z demand (bounded.2 z member))
  have edges' := edges.trans (Nat.mul_le_mul_right _ arcs)
  have demands' := demands.trans (Nat.mul_le_mul_right _ (valid.2.trans_le vertices))
  simp only [Instance.encode, List.length_cons, List.length_append, lengthBound]
  omega

theorem encoding_member_le (I : Instance) (valid : I.IsValid)
    (n m capacity cost demand : ℕ) (vertices : I.n ≤ n) (arcs : I.m ≤ m)
    (bounded : DataBounds I capacity cost demand) {value : ℕ} (member : value ∈ I.encode) :
    value ≤ valueBound n m capacity cost demand := by
  have width : 0 < I.limbWidth := Nat.succ_pos _
  have bits := bitLength_le I valid n m capacity cost demand vertices arcs bounded
  have limb := Nat.log_le_self 2 I.bitLength
  simp only [Instance.encode, List.mem_cons, List.mem_append] at member
  rcases member with rfl | rfl | rfl | edge | vertex
  · unfold Instance.limbWidth valueBound
    omega
  · unfold valueBound
    omega
  · unfold valueBound
    omega
  · obtain ⟨e, member, word⟩ := List.mem_flatMap.mp edge
    simp only [Edge.encode, List.mem_cons, List.mem_append] at word
    rcases word with rfl | rfl | ((lower | upper) | price)
    · have := (valid.1 e member).1
      unfold valueBound
      omega
    · have := (valid.1 e member).2
      unfold valueBound
      omega
    · have := encodeInt_member_le _ width e.lower capacity (bounded.1 e member).1 lower
      unfold valueBound
      omega
    · have := encodeInt_member_le _ width e.upper capacity (bounded.1 e member).2.1 upper
      unfold valueBound
      omega
    · have := encodeInt_member_le _ width e.cost cost (bounded.1 e member).2.2 price
      unfold valueBound
      omega
  · obtain ⟨z, member, word⟩ := List.mem_flatMap.mp vertex
    have := encodeInt_member_le _ width z demand (bounded.2 z member) word
    unfold valueBound
    omega

theorem encoding_wordSize_le (I : Instance) (valid : I.IsValid)
    (constant n m capacity cost demand : ℕ) (vertices : I.n ≤ n) (arcs : I.m ≤ m)
    (bounded : DataBounds I capacity cost demand) :
    wordSize constant I.encode ≤ wordBound constant n m capacity cost demand := by
  have length := encoding_length_le I valid n m capacity cost demand vertices arcs bounded
  have values := foldr_max_le I.encode (valueBound n m capacity cost demand)
    (fun _ member => encoding_member_le I valid n m capacity cost demand vertices arcs bounded member)
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  apply Nat.log_mono_right
  omega

end BuyAtBulkTight.Solver.ExecutableNetworkBounds
