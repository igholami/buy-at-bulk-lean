import BuyAtBulkTight.Spanner.ClusterForest
import BuyAtBulkTight.Spanner.StarPotential

set_option autoImplicit false

/-!
# Simultaneous disjoint star merges

Selected leaves point to vertices on the other side of a two-coloring.
The resulting fibers are disjoint stars.  The potential after the merge is
defined from their actual maxima; both the purchasing bound and the decrease
in potential are then derived by summing the local star inequality.
-/

namespace BuyAtBulkTight.Spanner

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def starLeaves (leaves : Finset V) (centerOf : V → V) (c : V) : Finset V :=
  leaves.filter (fun v => centerOf v = c)

noncomputable def mergedPotential (leaves : Finset V) (centerOf : V → V)
    (m : V → ℝ) : ℝ :=
  ∑ c ∈ leavesᶜ, starMaximum (starLeaves leaves centerOf c) c m

theorem sum_starLeaves (leaves : Finset V) (centerOf : V → V)
    (h : ∀ v ∈ leaves, centerOf v ∉ leaves) (f : V → ℝ) :
    (∑ c ∈ leavesᶜ, ∑ v ∈ starLeaves leaves centerOf c, f v) =
      ∑ v ∈ leaves, f v := by
  apply Finset.sum_fiberwise_of_maps_to
  intro v hv
  exact Finset.mem_compl.mpr (h v hv)

theorem mergedPotential_nonneg (leaves : Finset V) (centerOf : V → V)
    (m : V → ℝ) (hm : ∀ v, 0 ≤ m v) :
    0 ≤ mergedPotential leaves centerOf m := by
  apply Finset.sum_nonneg
  intro c _
  exact (hm c).trans (Finset.le_sup' m (Finset.mem_insert_self c _))

theorem star_partition_sum (leaves : Finset V) (centerOf : V → V)
    (h : ∀ v ∈ leaves, centerOf v ∉ leaves) (m : V → ℝ) :
    (∑ c ∈ leavesᶜ,
      ∑ v ∈ insert c (starLeaves leaves centerOf c), m v) = ∑ v, m v := by
  have hdis : ∀ c ∈ leavesᶜ, c ∉ starLeaves leaves centerOf c := by
    intro c hc hmem
    exact (Finset.mem_compl.mp hc) (Finset.mem_filter.mp hmem).1
  calc
    _ = ∑ c ∈ leavesᶜ, (m c + ∑ v ∈ starLeaves leaves centerOf c, m v) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.sum_insert (hdis c hc)]
    _ = (∑ c ∈ leavesᶜ, m c) + ∑ v ∈ leaves, m v := by
      rw [Finset.sum_add_distrib, sum_starLeaves leaves centerOf h m]
    _ = _ := Finset.sum_compl_add_sum leaves m

/-- The exact potential update pays the activities of the selected leaves. -/
theorem selected_stars_drop (leaves : Finset V) (centerOf : V → V)
    (m a : V → ℝ) (h : ∀ v ∈ leaves, centerOf v ∉ leaves)
    (hown : ∀ v ∈ leaves, a v ≤ m v)
    (hother : ∀ v ∈ leaves, a v ≤ m (centerOf v)) :
    (∑ v ∈ leaves, a v) ≤ (∑ v, m v) - mergedPotential leaves centerOf m := by
  have hlocal : ∀ c ∈ leavesᶜ,
      (∑ v ∈ starLeaves leaves centerOf c, a v) ≤
        (∑ v ∈ insert c (starLeaves leaves centerOf c), m v) -
          starMaximum (starLeaves leaves centerOf c) c m := by
    intro c hc
    apply star_charge_le_potential_decrease
    · intro hmem
      exact (Finset.mem_compl.mp hc) (Finset.mem_filter.mp hmem).1
    · intro v hv
      exact hown v (Finset.mem_filter.mp hv).1
    · intro v hv
      obtain ⟨hvl, heq⟩ := Finset.mem_filter.mp hv
      simpa only [heq] using hother v hvl
  have hs := Finset.sum_le_sum hlocal
  rw [sum_starLeaves leaves centerOf h a, Finset.sum_sub_distrib,
    star_partition_sum leaves centerOf h m] at hs
  exact hs

theorem selected_stars_cost (leaves : Finset V) (centerOf : V → V)
    (m a cost : V → ℝ) (h : ∀ v ∈ leaves, centerOf v ∉ leaves)
    (hown : ∀ v ∈ leaves, a v ≤ m v)
    (hother : ∀ v ∈ leaves, a v ≤ m (centerOf v))
    (hcost : ∀ v ∈ leaves, cost v ≤ a v) :
    (∑ v ∈ leaves, cost v) ≤ (∑ v, m v) - mergedPotential leaves centerOf m :=
  (Finset.sum_le_sum hcost).trans (selected_stars_drop leaves centerOf m a h hown hother)

/-- Choosing the heavier color supplies disjoint stars with at least half
the total activity. A vertex with no chosen neighbor has activity zero. -/
theorem exists_half_activity_stars (color : V → Fin 2) (centerOf : V → V)
    (m a : V → ℝ)
    (hzero : ∀ v, centerOf v = v → a v = 0)
    (hcolor : ∀ v, centerOf v ≠ v → color (centerOf v) ≠ color v)
    (hown : ∀ v, a v ≤ m v)
    (hother : ∀ v, a v ≤ m (centerOf v)) :
    ∃ leaves : Finset V,
      (∀ v ∈ leaves, centerOf v ∉ leaves) ∧
      (∑ v, a v) ≤ 2 * ((∑ v, m v) - mergedPotential leaves centerOf m) := by
  classical
  obtain ⟨c, hc⟩ := exists_heavy_color color a
  let all := Finset.univ.filter (fun v => color v = c)
  let leaves := all.filter (fun v => centerOf v ≠ v)
  have hcharge : (∑ v ∈ all, a v) = ∑ v ∈ leaves, a v := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v hv hvl
    have heq : centerOf v = v := by
      by_contra hne
      exact hvl (Finset.mem_filter.mpr ⟨hv, hne⟩)
    exact hzero v heq
  have hseparate : ∀ v ∈ leaves, centerOf v ∉ leaves := by
    intro v hv hw
    obtain ⟨hva,hvne⟩ := Finset.mem_filter.mp hv
    obtain ⟨hwa,_⟩ := Finset.mem_filter.mp hw
    have hvcolor := (Finset.mem_filter.mp hva).2
    have hwcolor := (Finset.mem_filter.mp hwa).2
    exact hcolor v hvne (hwcolor.trans hvcolor.symm)
  refine ⟨leaves,hseparate,?_⟩
  have hdrop := selected_stars_drop leaves centerOf m a hseparate
    (fun v _ => hown v) (fun v _ => hother v)
  change (∑ v, a v) ≤ 2 * ∑ v ∈ all, a v at hc
  rw [hcharge] at hc
  linarith

end BuyAtBulkTight.Spanner
