import BuyAtBulkTight.LowerBound.ExactUnitReplicationGap
import Mathlib.Data.Nat.Size

/-! Every positive coefficient of the literal unit-demand family is a unit
fraction with denominator at most `h_u^4`. Thus the displayed binary
representations require at most `1 + 4*size(h_u)` magnitude bits. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.LowerBound.EdgeGap
open BuyAtBulk BuyAtBulk.EdgeOnlyGap
attribute [local instance] Classical.propDecidable

def BoundedUnitFraction (H : ℕ) (x : ℚ) : Prop :=
  x = 0 ∨ ∃ d : ℕ, 0 < d ∧ d ≤ H ∧ x = 1/(d : ℚ)

theorem chosen_power_le_copies_squared (m : ℕ) (hm : 2 ≤ m) :
    (m*m)^m ≤ (unitRequestCount m (m*m))^2 := by
  let q := m*m
  let h := unitRequestCount m q
  have qpos : 0 < q := by dsimp [q]; nlinarith
  have lower := (unitRequestCount_bounds m q (by omega) (by dsimp [q]; nlinarith)).1
  have lowerPower : q^(m-1) ≤ h :=
    (Nat.pow_le_pow_left (by omega : q ≤ 2*q) (m-1)).trans lower
  have basePower := Nat.pow_le_pow_right (by omega : 0 < 2*q) (by omega : 1 ≤ m-1)
  simp only [pow_one] at basePower
  have base : q ≤ h := by omega
  have mEq : m = (m-1)+1 := by omega
  calc
    q^m = q^(m-1)*q := by rw [congrArg (fun k : ℕ => q^k) mEq, pow_succ]
    _ ≤ h*h := Nat.mul_le_mul lowerPower base
    _ = h^2 := by ring

theorem scaled_connector_unitFraction (m : ℕ) (hm : 2 ≤ m) (i : Request m) :
    BoundedUnitFraction ((unitRequestCount m (m*m))^2)
      (connectorLength (m*m) i / ((m*m : ℕ) : ℚ)^m) := by
  have qpos : 0 < m*m := by nlinarith
  have qQ : (0 : ℚ) < (m*m : ℕ) := by exact_mod_cast qpos
  refine Or.inr ⟨(m*m)^(m-i.1.val), by positivity, ?_, ?_⟩
  · exact (Nat.pow_le_pow_right qpos (Nat.sub_le _ _)).trans (chosen_power_le_copies_squared m hm)
  · have exponent : i.1.val + (m-i.1.val) = m := Nat.add_sub_of_le i.1.isLt.le
    have power : (((m*m : ℕ) : ℚ)^m) =
        (((m*m : ℕ) : ℚ)^i.1.val) * (((m*m : ℕ) : ℚ)^(m-i.1.val)) := by
      rw [← pow_add, exponent]
    unfold connectorLength
    rw [power]
    push_cast
    field_simp

theorem replicated_coefficients (m : ℕ) (hm : 2 ≤ m)
    (a : Fin (replicatedGraphData m (chosenExponent m) (m*m) (by nlinarith)).resourceCount) :
    BoundedUnitFraction ((unitRequestCount m (m*m))^2)
        ((replicatedGraphData m (chosenExponent m) (m*m) (by nlinarith)).buying a) ∧
      BoundedUnitFraction ((unitRequestCount m (m*m))^2)
        ((replicatedGraphData m (chosenExponent m) (m*m) (by nlinarith)).length a) := by
  have hpos : 0 < unitRequestCount m (m*m) := chosen_unitRequestCount_positive m hm
  have one : BoundedUnitFraction ((unitRequestCount m (m*m))^2) 1 :=
    Or.inr ⟨1, by decide, by nlinarith, by norm_num⟩
  dsimp only [replicatedGraphData, RequestReplication.graphData, RealizationTransport.graphData,
    RequestReplication.data, completeGraphData, GraphData.toInstance]
  rcases (fullResourceCode m (chosenExponent m)).symm a with b | ic
  · cases b with
    | paid _ => exact ⟨one, Or.inl (by simp [length])⟩
    | sourceConnector i _ => exact ⟨Or.inl rfl, scaled_connector_unitFraction m hm i⟩
    | rootConnector i _ => exact ⟨Or.inl rfl, scaled_connector_unitFraction m hm i⟩
  · exact ⟨Or.inl rfl, Or.inl (zero_div _)⟩

private theorem leaf_coefficients (D : GraphData) (H : ℕ)
    (coefficients : ∀ a, BoundedUnitFraction H (D.buying a) ∧ BoundedUnitFraction H (D.length a))
    (a : Fin (privateLeaves D 0 (by norm_num)).resourceCount) :
    BoundedUnitFraction H ((privateLeaves D 0 (by norm_num)).buying a) ∧
      BoundedUnitFraction H ((privateLeaves D 0 (by norm_num)).length a) := by
  let idx := (Fintype.equivFin (Fin D.resourceCount ⊕ (Fin D.requestCount × Bool))).symm
  change BoundedUnitFraction H (match idx a with | .inl j => D.buying j | .inr _ => 0) ∧
    BoundedUnitFraction H (match idx a with | .inl j => D.length j | .inr _ => 0)
  rcases idx a with j | ib
  · exact coefficients j
  · exact ⟨Or.inl rfl, Or.inl rfl⟩

private theorem perturbed_coefficient (h : ℕ) (hh : 1 ≤ h) (x : ℚ)
    (old : BoundedUnitFraction (h^2) x) :
    ∃ d : ℕ, 0 < d ∧ d ≤ h^4 ∧ PositivePerturbation.price (unitEpsilon h) x = 1/(d : ℚ) := by
  by_cases zero : x = 0
  · refine ⟨h^4, by positivity, le_rfl, ?_⟩
    simp [PositivePerturbation.price, zero, unitEpsilon]
  · obtain ⟨d, pos, bound, same⟩ := old.resolve_left zero
    refine ⟨d, pos, bound.trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)), ?_⟩
    simpa only [PositivePerturbation.price, ite_eq_right zero] using same

theorem positiveUnitGraph_coefficients (m : ℕ) (hm : 2 ≤ m)
    (a : Fin (positiveUnitGraph m hm).resourceCount) :
    (∃ d : ℕ, 0 < d ∧ d ≤ (unitRequestCount m (m*m))^4 ∧
      (positiveUnitGraph m hm).buying a = 1/(d : ℚ)) ∧
    (∃ d : ℕ, 0 < d ∧ d ≤ (unitRequestCount m (m*m))^4 ∧
      (positiveUnitGraph m hm).length a = 1/(d : ℚ)) := by
  have old := leaf_coefficients
    (replicatedGraphData m (chosenExponent m) (m*m) (by nlinarith))
    ((unitRequestCount m (m*m))^2) (replicated_coefficients m hm) a
  have hh : 1 ≤ unitRequestCount m (m*m) := chosen_unitRequestCount_positive m hm
  exact ⟨perturbed_coefficient _ hh _ old.1, perturbed_coefficient _ hh _ old.2⟩

theorem denominator_size (h d : ℕ) (bound : d ≤ h^4) : d.size ≤ 4*h.size := by
  apply Nat.size_le.mpr
  calc
    d ≤ h^4 := bound
    _ < (2^h.size)^4 := Nat.pow_lt_pow_left (Nat.lt_size_self h) (by decide)
    _ = 2^(4*h.size) := by rw [← pow_mul, Nat.mul_comm]

/-- Explicit positive numerator/denominator input representation with a
uniform logarithmic bit bound for every buying and rental coefficient. -/
theorem positiveUnitGraph_coefficient_bits (m : ℕ) (hm : 2 ≤ m)
    (a : Fin (positiveUnitGraph m hm).resourceCount) :
    (∃ d : ℕ, 0 < d ∧ d.size ≤ 4*(positiveUnitGraph m hm).requestCount.size ∧
      (positiveUnitGraph m hm).buying a = 1/(d : ℚ)) ∧
    (∃ d : ℕ, 0 < d ∧ d.size ≤ 4*(positiveUnitGraph m hm).requestCount.size ∧
      (positiveUnitGraph m hm).length a = 1/(d : ℚ)) := by
  obtain ⟨⟨b, bpos, bbound, buying⟩, ⟨l, lpos, lbound, rental⟩⟩ :=
    positiveUnitGraph_coefficients m hm a
  rw [positiveUnitGraph_count]
  exact ⟨⟨b, bpos, denominator_size _ _ bbound, buying⟩,
    ⟨l, lpos, denominator_size _ _ lbound, rental⟩⟩

/-- Corollary 14 with the paper's literal replication and perturbation:
unit demands, disjoint terminal occurrences, positive coefficients,
linear graph size, logarithmic coefficient encodings, and the gap between
the attained integral optimum and the attained all-real natural LP optimum. -/
theorem unit_replication_gap_with_encoding :
    ∃ family : ℕ → GraphData,
      ∀ k, k ≤ (family k).requestCount ∧ MatchingTerminals (family k) ∧
        EdgeOnlyInstance (family k) ∧
        (∀ a, 0 < (family k).buying a) ∧ (∀ a, 0 < (family k).length a) ∧
        Fintype.card (family k).Vertex ≤ 14*(family k).requestCount ∧
        (family k).resourceCount ≤ 18*(family k).requestCount ∧
        (∀ a,
          (∃ d : ℕ, 0 < d ∧ d.size ≤ 4*(family k).requestCount.size ∧
            (family k).buying a = 1/(d : ℚ)) ∧
          (∃ d : ℕ, 0 < d ∧ d.size ≤ 4*(family k).requestCount.size ∧
            (family k).length a = 1/(d : ℚ))) ∧
        ∃ opt lp : ℚ, ExactOptima (family k) opt lp ∧ 0 < lp ∧
          0 < realLPValue (family k).toInstance ∧
          (1/48 : ℝ) * (Real.log (family k).requestCount /
            Real.log (Real.log (family k).requestCount)) ≤
              (opt : ℝ)/realLPValue (family k).toInstance := by
  refine ⟨fun k => positiveUnitGraph (k+4) (by omega), ?_⟩
  intro k
  have count : k ≤ (positiveUnitGraph (k+4) (by omega)).requestCount := by
    rw [positiveUnitGraph_count]
    exact (by omega : k ≤ k+4).trans
      (chosen_unitRequestCount_ge_parameter (k+4) (by omega))
  rcases positiveUnitGraph_scope (k+4) (by omega) with
    ⟨matching, edgeOnly, buying, rental, vertices, resources⟩
  exact ⟨count, matching, edgeOnly, buying, rental, vertices, resources,
    positiveUnitGraph_coefficient_bits (k+4) (by omega),
    positiveUnit_exact_gap (k+4) (by omega)⟩

end BuyAtBulkTight.LowerBound.EdgeGap

#print axioms BuyAtBulkTight.LowerBound.EdgeGap.positiveUnitGraph_coefficients
#print axioms BuyAtBulkTight.LowerBound.EdgeGap.positiveUnitGraph_coefficient_bits
#print axioms BuyAtBulkTight.LowerBound.EdgeGap.unit_replication_gap_with_encoding
