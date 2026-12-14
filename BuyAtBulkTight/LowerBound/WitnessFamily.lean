import BuyAtBulkTight.LowerBound.DyadicCharging
import BuyAtBulkTight.LowerBound.ConnectorIsolation

/-! Route witnesses from different requests satisfy the precise sparsity
condition of the dyadic charging theorem. -/

namespace BuyAtBulkTight.LowerBound.EdgeGap

open scoped BigOperators

/-- A witness remains in the source block of its request. -/
theorem block_witness {m u : ℕ} (i : Request m) (c : Choice u) (right : Bool) :
    DyadicInterval.block u (witness i c right) =
      ⟨halfScale i + (u + 1), i.2.val⟩ := by
  have hc := c.isLt
  have hidx : (2 * cellIndex i c + if right then 1 else 0) / 2 ^ (u + 1) = i.2.val := by
    apply Nat.div_eq_of_lt_le
    · cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      all_goals dsimp [cellIndex]; rw [pow_succ]; nlinarith
    · cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      all_goals dsimp [cellIndex]; rw [pow_succ]; nlinarith
  simp only [DyadicInterval.block, witness, hidx]

theorem request_eq_of_block_witness_eq {m u : ℕ}
    (i k : Request m) (c d : Choice u) (right right' : Bool)
    (h : DyadicInterval.block u (witness i c right) =
      DyadicInterval.block u (witness k d right')) : i = k := by
  rw [block_witness, block_witness] at h
  have hs := congrArg DyadicInterval.scale h
  have hb := congrArg DyadicInterval.index h
  have hi := i.1.isLt
  have hk := k.1.isLt
  have hj : i.1.val = k.1.val := by
    dsimp [halfScale] at hs
    omega
  exact request_eq_of_level_and_block hj hb

theorem witness_assignment_injective {m u : ℕ}
    (choice : Request m → Choice u) (right : Request m → Bool) :
    Function.Injective (fun i => witness i (choice i) (right i)) := by
  intro i k h
  exact request_eq_of_block_witness_eq i k (choice i) (choice k) (right i) (right k)
    (congrArg (DyadicInterval.block u) h)

theorem witness_family_separated {m u : ℕ} (A : Finset (Request m))
    (choice : Request m → Choice u) (right : Request m → Bool) :
    DyadicInterval.BlockSeparated u (A.image (fun i => witness i (choice i) (right i))) := by
  intro I hI J hJ h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hJ
  have hik := request_eq_of_block_witness_eq i k (choice i) (choice k) (right i) (right k) h
  subst k
  rfl

/-- The integral buying charge, for any chosen collection of requests whose
routes force half-cells contained in `B`. -/
theorem selected_request_charge {m u : ℕ} (A : Finset (Request m))
    (choice : Request m → Choice u) (right : Request m → Bool) (B : Finset ℕ)
    (hB : ∀ i ∈ A, (witness i (choice i) (right i)).edges ⊆ B) :
    (2 * 2 ^ u) * (∑ i ∈ A, halfWidth i) ≤ (4 * 2 ^ u + m) * B.card := by
  let S := A.image fun i => witness i (choice i) (right i)
  have hsep : DyadicInterval.BlockSeparated u S := witness_family_separated A choice right
  have hsc : ∀ I ∈ S, I.scale < m := by
    intro I hI
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
    exact halfScale_lt i
  have hcharge := DyadicInterval.sparse_dyadic_charge u m S hsep hsc
  have hsum : (∑ I ∈ S, I.width) = ∑ i ∈ A, halfWidth i := by
    dsimp [S]
    rw [Finset.sum_image]
    · simp
    · intro i hi k hk h
      exact witness_assignment_injective choice right h
  have hsub : S.biUnion DyadicInterval.edges ⊆ B := by
    intro x hx
    obtain ⟨I, hI, hxI⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
    exact hB i hi hxI
  rw [hsum] at hcharge
  exact hcharge.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

end BuyAtBulkTight.LowerBound.EdgeGap
