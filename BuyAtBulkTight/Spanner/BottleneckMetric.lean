import BuyAtBulkTight.Spanner.TreeCandidates

set_option autoImplicit false

namespace BuyAtBulkTight.Spanner
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem walkBottleneck_le_iff_darts (price : V → ℝ) {s t : V}
    (q : G.Walk s t) (a : ℝ) (ha : 0 ≤ a) :
    walkBottleneck price q ≤ a ↔
      ∀ d ∈ q.darts, min (price d.fst) (price d.snd) ≤ a := by
  induction q with
  | nil => simp [walkBottleneck, ha]
  | @cons x y t e q ih =>
    simp only [walkBottleneck, max_le_iff, Walk.darts_cons, List.mem_cons,
      forall_eq_or_imp, ih]

theorem walkBottleneck_le_of_darts_subset (price : V → ℝ)
    {s t x y : V} (p : G.Walk s t) (q : G.Walk x y)
    (hsub : p.darts ⊆ q.darts) :
    walkBottleneck price p ≤ walkBottleneck price q := by
  rw [walkBottleneck_le_iff_darts price p _ (walkBottleneck_nonneg price q)]
  have h := (walkBottleneck_le_iff_darts price q _
    (walkBottleneck_nonneg price q)).mp le_rfl
  exact fun d hd => h d (hsub hd)

theorem uniqueTreePath_bottleneck_le (hG : G.IsTree) (price : V → ℝ)
    {s t : V} (q : G.Walk s t) :
    walkBottleneck price (uniqueTreePath hG s t) ≤ walkBottleneck price q := by
  classical
  have he := uniqueTreePath_eq hG q.bypass q.bypass_isPath
  rw [← he]
  exact walkBottleneck_le_of_darts_subset price q.bypass q q.darts_bypass_subset_darts

theorem treeBottleneck_triangle (hG : G.IsTree) (price : V → ℝ) (s t u : V) :
    walkBottleneck price (uniqueTreePath hG s u) ≤
      max (walkBottleneck price (uniqueTreePath hG s t))
          (walkBottleneck price (uniqueTreePath hG t u)) := by
  have h := uniqueTreePath_bottleneck_le hG price
    ((uniqueTreePath hG s t).append (uniqueTreePath hG t u))
  rwa [walkBottleneck_append] at h

theorem walkBottleneck_reverse (price : V → ℝ) {s t : V} (q : G.Walk s t) :
    walkBottleneck price q.reverse = walkBottleneck price q := by
  induction q with
  | nil => rfl
  | @cons x y t e q ih =>
    rw [Walk.reverse_cons, walkBottleneck_append, ih]
    change max (walkBottleneck price q) (max (min (price y) (price x)) 0) =
      max (min (price x) (price y)) (walkBottleneck price q)
    rw [min_comm, ← max_assoc, max_comm (walkBottleneck price q), max_assoc]
    rw [max_eq_left (walkBottleneck_nonneg price q)]

theorem treeBottleneck_symm (hG : G.IsTree) (price : V → ℝ) (s t : V) :
    walkBottleneck price (uniqueTreePath hG s t) =
      walkBottleneck price (uniqueTreePath hG t s) := by
  have he := uniqueTreePath_eq hG (uniqueTreePath hG s t).reverse
    (uniqueTreePath_isPath hG s t).reverse
  rw [← he, walkBottleneck_reverse]

end BuyAtBulkTight.Spanner
