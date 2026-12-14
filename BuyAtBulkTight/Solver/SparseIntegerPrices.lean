import BuyAtBulkTight.Solver.SparseRestrictedOracle
import BuyAtBulkTight.Solver.SequentialIntegerUpdates

/-! Natural integer prices are derived for the actual sparse oracle, through
the saturation mask, cost scaling, path reindexing and resource deletion.
This connects the integer update identities to actual responses rather than
postulating integral prices at the interface. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open BuyAtBulk
attribute [local instance] Classical.propDecidable

theorem natural_of_integral_nonnegative {x : ℝ} (nonnegative : 0 ≤ x)
    (integral : ∃ z : ℤ, x = (z : ℝ)) : ∃ n : ℕ, x = (n : ℝ) := by
  obtain ⟨z, value⟩ := integral
  have hz : 0 ≤ z := by rw [value] at nonnegative; exact_mod_cast nonnegative
  refine ⟨z.toNat, ?_⟩
  rw [value, ← Int.cast_natCast, Int.toNat_of_nonneg hz]

namespace ResourceSystem
variable {R : Type} [Fintype R] [DecidableEq R] {h : ℕ}
  {P : Fin h → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
  (S : ResourceSystem R h P)

def ExcessOracle.NaturalPrices (M : ℕ) (oracle : S.ExcessOracle M) : Prop :=
  ∀ i x grid bounds v, ∃ p : ℕ, (oracle.solve i x grid bounds).price v = (p : ℝ)

theorem oracle_naturalPrices_mpr {S T : ResourceSystem R h P} {M : ℕ}
    (same : S = T) (typeEquality : S.ExcessOracle M = T.ExcessOracle M)
    (oracle : T.ExcessOracle M) (integral : ExcessOracle.NaturalPrices T M oracle) :
    ExcessOracle.NaturalPrices S M (typeEquality.mpr oracle) := by
  cases same
  exact integral

theorem reindexOracle_naturalPrices {Q : Fin h → Type} [∀ i, Fintype (Q i)]
    [∀ i, Nonempty (Q i)] (e : ∀ i, Q i ≃ P i) (M : ℕ)
    (oracle : S.ExcessOracle M) (integral : oracle.NaturalPrices S M) :
    (S.reindexOracle e M oracle).NaturalPrices (S.reindex e) M := by
  intro i x grid bounds v
  exact integral i x grid bounds v

/-- A single actual response has a bounded integer-coordinate implementation.
The witnesses are derived from the maintained grid and the actual oracle;
no promise about its prices or openings is added to this conclusion. -/
theorem advance_natural_implementation (c : Parameters)
    (oracle : S.ExcessOracle c.denominator)
    (integral : oracle.NaturalPrices S c.denominator)
    (buying : ∀ v, ∃ beta : ℕ, S.buying v = (beta : ℝ))
    {K : ℕ} (hK : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (i : Fin h) (x : GridOpening R c) (v : R) :
    ∃ a beta p : ℕ,
      1 ≤ a ∧ a ≤ 2*c.denominator ∧ p ≤ beta ∧
      x.value v = (a : ℝ)/c.denominator ∧ S.buying v = (beta : ℝ) ∧
      (oracle.solve i x.value x.grid (x.bounded c)).price v = (p : ℝ) ∧
      (S.nextOpening c oracle i x).value v =
        (IntegerUpdates.updateNumerator K a beta p : ℝ)/c.denominator ∧
      1 ≤ IntegerUpdates.updateNumerator K a beta p ∧
        IntegerUpdates.updateNumerator K a beta p ≤ 2*c.denominator := by
  obtain ⟨a, positive, bounded, opening⟩ := x.exists_numerator c v
  obtain ⟨beta, coefficient⟩ := buying v
  obtain ⟨p, price⟩ := integral i x.value x.grid (x.bounded c) v
  let answer := oracle.solve i x.value x.grid (x.bounded c)
  have priceBound : p ≤ beta := by
    have bound := answer.price_le v
    rw [price, coefficient] at bound
    exact_mod_cast bound
  have value := S.advance_integer_value c hK eta i x answer v a beta p opening coefficient price
  have limits := S.advance_integer_bounds c hK eta i x answer v a beta p opening coefficient price
  exact ⟨a, beta, p, positive, bounded, priceBound, opening, coefficient, price,
    value, limits.1, limits.2.1⟩

end ResourceSystem

namespace SparseSubdivision
local instance integerPriceFullDecEq (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance integerPriceFullDecRel (D : GraphData) (H : SimpleGraph (NodeReduction.Vertex D)) :
    DecidableRel H.Adj := Classical.decRel _

variable (D : GraphData)
  (graphs : Fin D.requestCount → SimpleGraph (NodeReduction.Vertex D))
  (subgraphs : ∀ i, graphs i ≤ NodeReduction.graph D)
  (buying : NodeReduction.Vertex D → ℤ)
  (rental : Fin D.requestCount → NodeReduction.Vertex D → ℤ)
  (hb : ∀ v, 0 ≤ buying v) (ha : ∀ i v, 0 ≤ rental i v)
  [∀ i, Nonempty (Subgraph.FullPath D i (graphs i))]

theorem oracle_naturalPrices (M : ℕ) (hM : 0 < M) :
    ResourceSystem.ExcessOracle.NaturalPrices
      (graphResourceSystem graphs (fun i => .leaf i false) (fun i => .leaf i true)
        buying rental hb ha) M (oracle D graphs subgraphs buying rental hb ha M hM) := by
  intro i x grid bounds v
  let output := data D i (graphs i) (subgraphs i) hM x (fun w => (bounds w).1) grid
    buying (rental i) hb (ha i)
  change ∃ p : ℕ, (if 1 ≤ x v then 0 else output.price v) = (p : ℝ)
  by_cases saturated : 1 ≤ x v
  · exact ⟨0, by simp [saturated]⟩
  · simpa only [ite_eq_right saturated] using
      natural_of_integral_nonnegative (output.price_nonneg v) (output.price_integral v)

variable (buyingReal : NodeReduction.Vertex D → ℝ)
  (rentalReal : Fin D.requestCount → NodeReduction.Vertex D → ℝ)
  (hbReal : ∀ v, 0 ≤ buyingReal v) (haReal : ∀ i v, 0 ≤ rentalReal i v)

theorem roundedOracle_naturalPrices (Q : ℕ) (L : ℝ) (M : ℕ) (hM : 0 < M) :
    ResourceSystem.ExcessOracle.NaturalPrices
      ((nodeResourceSystem graphs (fun i => .leaf i false) (fun i => .leaf i true)
        buyingReal rentalReal hbReal haReal).rounded Q L) M
      (roundedOracle D graphs subgraphs buyingReal rentalReal hbReal haReal Q L M hM) := by
  unfold roundedOracle
  apply ResourceSystem.oracle_naturalPrices_mpr
    (rounded_node_system graphs (fun i => .leaf i false) (fun i => .leaf i true)
      buyingReal rentalReal hbReal haReal Q L)
  exact oracle_naturalPrices D graphs subgraphs _ _ _ _ M hM

end SparseSubdivision

namespace SparseRestricted
local instance integerRestrictedDecEq (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _
local instance integerRestrictedDecRel (D : GraphData) (H : SimpleGraph (NodeReduction.Vertex D)) :
    DecidableRel H.Adj := Classical.decRel _
variable (D : GraphData) (buying : NodeReduction.Vertex D → ℝ)
  (rental : Fin D.requestCount → NodeReduction.Vertex D → ℝ)
  (hb : ∀ v, 0 ≤ buying v) (hc : ∀ i v, 0 ≤ rental i v) (B : ℝ)
  [∀ i, Nonempty ((original D buying rental hb hc).RestrictedPath B i)]

theorem roundedOracle_naturalPrices (Q : ℕ) (L : ℝ) (M : ℕ) (hM : 0 < M) :
    ResourceSystem.ExcessOracle.NaturalPrices
      (((original D buying rental hb hc).restrictedSystem B).rounded Q L) M
      (roundedOracle D buying rental hb hc B Q L M hM) := by
  let graphs := fun _ : Fin D.requestCount => NodeReduction.graph D
  let source : Fin D.requestCount → NodeReduction.Vertex D := fun i => .leaf i false
  let target : Fin D.requestCount → NodeReduction.Vertex D := fun i => .leaf i true
  letI : ∀ i, Nonempty
      ((RestrictedNodeSystem.retainedGraphs graphs buying rental B i).Path (source i) (target i)) :=
    RestrictedNodeSystem.retained_path_nonempty graphs source target buying rental hb hc B
  unfold roundedOracle
  apply ResourceSystem.oracle_naturalPrices_mpr
    (RestrictedNodeSystem.rounded_restricted_eq_reindex graphs source target buying rental hb hc B Q L)
  apply ResourceSystem.reindexOracle_naturalPrices
  exact SparseSubdivision.roundedOracle_naturalPrices D
    (RestrictedNodeSystem.retainedGraphs graphs buying rental B)
    (retained_subgraph D buying rental B)
    ((original D buying rental hb hc).restrictedSystem B).buying
    ((original D buying rental hb hc).restrictedSystem B).rental
    ((original D buying rental hb hc).restrictedSystem B).buying_nonneg
    ((original D buying rental hb hc).restrictedSystem B).rental_nonneg Q L M hM

/-- Closed arithmetic refinement for the sparse, deleted, scaled graph
oracle. Integrality of both coefficients and returned prices is proved from
that oracle's construction; neither is an additional caller hypothesis. -/
theorem roundedOracle_integer_update (Q : ℕ) (L : ℝ) (c : Parameters)
    {K : ℕ} (hK : 0 < K) (eta : c.eta = 1 / (K : ℝ))
    (i : Fin D.requestCount) (x : GridOpening (NodeReduction.Vertex D) c)
    (v : NodeReduction.Vertex D) :
    let S := ((original D buying rental hb hc).restrictedSystem B).rounded Q L
    let oracle := roundedOracle D buying rental hb hc B Q L c.denominator c.positive
    ∃ a beta p : ℕ,
      1 ≤ a ∧ a ≤ 2*c.denominator ∧ p ≤ beta ∧
      x.value v = (a : ℝ)/c.denominator ∧ S.buying v = (beta : ℝ) ∧
      (oracle.solve i x.value x.grid (x.bounded c)).price v = (p : ℝ) ∧
      (S.nextOpening c oracle i x).value v =
        (IntegerUpdates.updateNumerator K a beta p : ℝ)/c.denominator ∧
      1 ≤ IntegerUpdates.updateNumerator K a beta p ∧
        IntegerUpdates.updateNumerator K a beta p ≤ 2*c.denominator := by
  dsimp only
  apply ResourceSystem.advance_natural_implementation _ c _
    (roundedOracle_naturalPrices D buying rental hb hc B Q L c.denominator c.positive)
    _ hK eta i x v
  intro w
  exact ⟨⌈(Q : ℝ)*((original D buying rental hb hc).restrictedSystem B).buying w/L⌉₊, rfl⟩

end SparseRestricted
end BuyAtBulkTight.Solver.Sequential

#print axioms BuyAtBulkTight.Solver.Sequential.ResourceSystem.advance_natural_implementation
#print axioms BuyAtBulkTight.Solver.Sequential.SparseRestricted.roundedOracle_naturalPrices
#print axioms BuyAtBulkTight.Solver.Sequential.SparseRestricted.roundedOracle_integer_update
