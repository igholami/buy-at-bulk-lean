import BuyAtBulkTight.Rounding.FinitePathLP

/-! A chosen retained distribution for every request, obtained from the
raw finite path LP.  Reversing a retained path preserves buying, length,
and every commodity-wise opening load. -/

noncomputable section
namespace BuyAtBulkTight.Rounding

open BuyAtBulkTight.Packing
open scoped BigOperators

variable {V I : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : I → Type*}

structure RetainedRequest (lp : FinitePathLP G I P) (ρ : ℝ) (i : I) where
  cutoff : ℝ
  chosen : P i
  quantile : IsFiniteQuantile (lp.paths i) (lp.flow i) (lp.pathLength i) ρ cutoff
  chosen_mem : chosen ∈ lp.retained cutoff i
  cheapest : ∀ p ∈ lp.retained cutoff i, lp.pathBuying i chosen ≤ lp.pathBuying i p
  buying_le : lp.pathBuying i chosen ≤ lp.buyingBudget / ρ
  mass_ge : ρ ≤ ∑ p ∈ lp.retained cutoff i, lp.flow i p

def chooseRetention (lp : FinitePathLP G I P) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (i : I) : RetainedRequest lp ρ i :=
  Classical.choice (by
    obtain ⟨cutoff, q, hq, hmem, hmin, hbuy, hmass⟩ := lp.exists_retained_closed ρ hρ hρ1 i
    exact ⟨⟨cutoff, q, hq, hmem, hmin, hbuy, hmass⟩⟩)

namespace RetainedRequest

variable {lp : FinitePathLP G I P} {ρ : ℝ} {i : I} (ret : RetainedRequest lp ρ i)

def paths : Finset (P i) := lp.retained ret.cutoff i

theorem cutoff_nonneg : 0 ≤ ret.cutoff :=
  finiteQuantile_nonneg (lp.paths i) (lp.flow i) (lp.pathLength i)
    (lp.pathLength_nonneg i) ret.quantile

theorem length_le (hρ1 : ρ < 1) : ret.cutoff ≤ lp.fractionalLength i / (1 - ρ) :=
  finiteQuantile_le_mean (lp.paths i) (lp.flow i) (lp.pathLength i)
    (lp.flow_nonneg i) (lp.pathLength_nonneg i) hρ1 (lp.unit i) ret.quantile

theorem flow_pos {p : P i} (hp : p ∈ ret.paths) : 0 < lp.flow i p :=
  (Finset.mem_filter.mp hp).2.1

theorem path_length_le {p : P i} (hp : p ∈ ret.paths) :
    walkCost lp.length (lp.path i p).val ≤ ret.cutoff :=
  (Finset.mem_filter.mp hp).2.2

theorem chosen_length_le : walkCost lp.length (lp.path i ret.chosen).val ≤ ret.cutoff :=
  ret.path_length_le ret.chosen_mem

theorem path_buying_ge {τ : ℝ} (hτ : τ ≤ lp.pathBuying i ret.chosen)
    {p : P i} (hp : p ∈ ret.paths) :
    τ ≤ walkCost lp.buying (lp.path i p).val := hτ.trans (ret.cheapest p hp)

theorem capacity (v : V) : resourceLoad ret.paths (lp.flow i)
    (fun p => (lp.path i p).val.support.toFinset) v ≤ lp.opening v :=
  lp.retained_load_le ret.cutoff i v

theorem reverse_capacity (v : V) : resourceLoad ret.paths (lp.flow i)
    (fun p => (lp.path i p).val.reverse.support.toFinset) v ≤ lp.opening v := by
  simpa only [SimpleGraph.Walk.support_reverse, List.toFinset_reverse] using ret.capacity v

theorem reverse_length_le {p : P i} (hp : p ∈ ret.paths) :
    walkCost lp.length (lp.path i p).val.reverse ≤ ret.cutoff := by
  simpa only [walkCost_reverse] using ret.path_length_le hp

theorem reverse_buying_ge {τ : ℝ} (hτ : τ ≤ lp.pathBuying i ret.chosen)
    {p : P i} (hp : p ∈ ret.paths) :
    τ ≤ walkCost lp.buying (lp.path i p).val.reverse := by
  simpa only [walkCost_reverse] using ret.path_buying_ge hτ hp

end RetainedRequest
end BuyAtBulkTight.Rounding
