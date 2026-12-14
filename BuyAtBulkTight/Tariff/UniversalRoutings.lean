import BuyAtBulkTight.Tariff.LayerMarginals

/-!
# End-to-end universal tariff rounding

A single finite family of actual original-graph routings is constructed
from the fractional paths and demands.  After it is fixed, every
nondecreasing concave tariff satisfies the `69 H` bound and every
nondecreasing subadditive tariff satisfies the `138 H` bound.  The family
size is bounded explicitly and depends only on the number of vertices
and requests, not on any tariff.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Tariff.LayerCloning
open BuyAtBulkTight.Rounding
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {V T : Type} [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
  {h : ℕ} {G : SimpleGraph (V ⊕ T)} {Q : Fin h → Type}
  (f : FinitePathLP G (Fin h) Q)

def originalTraffic (demand : Fin h → ℝ)
    (route : ∀ i, G.Path (f.source i) (f.target i)) (v : V) : ℝ :=
  ∑ i, if Sum.inl v ∈ (route i).val.support then demand i else 0

theorem universal_routing_family (hh : 0 < h) (demand : Fin h → ℝ) (hd : ∀ i, 0 < demand i)
    (private_source : ∀ i, ∃ t, f.source i = Sum.inr t)
    (private_target : ∀ i, ∃ t, f.target i = Sum.inr t) :
    ∃ (n : ℕ) (hn : 0 < n) (routes : Fin n → ∀ i, G.Path (f.source i) (f.target i)),
      n ≤ 4*1024^2*(1024+1)*(2*(Fintype.card V*(h+1)+Fintype.card T))^2 ∧
      (∀ (v : V) (C : ℝ → ℝ), C 0 = 0 →
        MonotoneOn C (Set.Icc 0 (∑ i, demand i)) →
        ConcaveOn ℝ (Set.Icc 0 (∑ i, demand i)) C →
        (uniformLaw n hn).expect (fun ω => C (originalTraffic f demand (routes ω) v)) ≤
          (69 * roundingHeight h) * (layers f demand hd v).payment C) ∧
      (∀ (v : V) (C : ℝ → ℝ), C 0 = 0 →
        MonotoneOn C (Set.Icc 0 (∑ i, demand i)) →
        SubadditiveOn (∑ i, demand i) C →
        (uniformLaw n hn).expect (fun ω => C (originalTraffic f demand (routes ω) v)) ≤
          (138 * roundingHeight h) * (layers f demand hd v).payment C) := by
  obtain ⟨n,hn,clones,size,support,mean⟩ :=
    layer_marginal_family f demand hd private_source private_target hh
  let routes : Fin n → ∀ i, G.Path (f.source i) (f.target i) :=
    fun ω => projectRouting f (clones ω)
  have same_load : ∀ ω v, originalTraffic f demand (routes ω) v = projectedTraffic f demand clones v ω := by
    intro ω v
    rfl
  refine ⟨n,hn,routes,size,?_,?_⟩
  · intro v C h0 mono concave
    simp_rw [same_load]
    exact universal_concave f demand hd (uniformLaw n hn) clones (69 * roundingHeight h)
      (by positivity) support mean v h0 mono concave
  · intro v C h0 mono subadditive
    simp_rw [same_load]
    have bound := universal_subadditive f demand hd (uniformLaw n hn) clones
      (69 * roundingHeight h) support mean v h0 mono subadditive
    have coefficient : (2 : ℝ) * (69 * (roundingHeight h : ℝ)) = 138 * (roundingHeight h : ℝ) := by ring
    rw [coefficient] at bound
    exact bound

/-- The finite family can be materialized directly as a list of exactly
the same size, preserving duplicates as required by uniform sampling. -/
def routingList {n : ℕ} (routes : Fin n → ∀ i, G.Path (f.source i) (f.target i)) := List.ofFn routes

@[simp] theorem routingList_length {n : ℕ}
    (routes : Fin n → ∀ i, G.Path (f.source i) (f.target i)) : (routingList f routes).length = n := by
  simp [routingList]

#print axioms universal_routing_family

end BuyAtBulkTight.Tariff.LayerCloning
