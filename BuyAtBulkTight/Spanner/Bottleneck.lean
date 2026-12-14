import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Affordable shortcuts on tree paths

Lists in this file represent the successive occurrences on a tree path.
The edge between consecutive occurrences has the minimum endpoint price.
The first-above-threshold and last-above-threshold constructions are the
two operations used for ordinary plans and exceptional exits, respectively.
-/

namespace BuyAtBulkTight.Spanner

variable {V : Type*}

def bottleneck (price : V → ℝ) : List V → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => max (min (price x) (price y)) (bottleneck price (y :: xs))

theorem bottleneck_nonneg (price : V → ℝ) (xs : List V) :
    0 ≤ bottleneck price xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases xs with
    | nil => exact le_rfl
    | cons y ys => exact ih.trans (le_max_right _ _)

/-- The first occurrence whose price exceeds the threshold is included. -/
noncomputable def firstAbovePrefix (price : V → ℝ) (a : ℝ) : List V → List V
  | [] => []
  | x :: xs => if a < price x then [x] else x :: firstAbovePrefix price a xs

theorem firstAbovePrefix_mem (price : V → ℝ) (a : ℝ)
    (xs : List V) : ∀ v ∈ firstAbovePrefix price a xs, v ∈ xs := by
  induction xs with
  | nil => simp [firstAbovePrefix]
  | cons x xs ih =>
    simp only [firstAbovePrefix]
    split_ifs
    · intro v hv
      exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hv))
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · simp
      · exact List.mem_cons_of_mem _ (ih v hv)

theorem firstAbovePrefix_nonempty (price : V → ℝ) (a : ℝ) (x : V) (xs : List V) :
    firstAbovePrefix price a (x :: xs) ≠ [] := by
  simp only [firstAbovePrefix]
  split_ifs <;> simp

theorem firstAbovePrefix_head (price : V → ℝ) (a : ℝ) (x : V) (xs : List V) :
    ∃ ys, firstAbovePrefix price a (x :: xs) = x :: ys := by
  simp only [firstAbovePrefix]
  split_ifs
  · exact ⟨[], rfl⟩
  · exact ⟨_, rfl⟩

/-- A shortcut to the first expensive occurrence is affordable at the
threshold, even if the endpoint price itself is arbitrarily large. -/
theorem firstAbovePrefix_bottleneck_le (price : V → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (xs : List V) :
    bottleneck price (firstAbovePrefix price a xs) ≤ a := by
  induction xs with
  | nil => exact ha
  | cons x xs ih =>
    by_cases hx : a < price x
    · simpa [firstAbovePrefix, hx, bottleneck] using ha
    · have hxa : price x ≤ a := le_of_not_gt hx
      simp only [firstAbovePrefix, if_neg hx]
      cases hpre : firstAbovePrefix price a xs with
      | nil => simpa [bottleneck] using ha
      | cons y ys =>
        cases ys with
        | nil =>
          simp only [bottleneck]
          exact max_le ((min_le_left _ _).trans hxa) ha
        | cons z zs =>
          change max (min (price x) (price y))
            (bottleneck price (y :: z :: zs)) ≤ a
          apply max_le ((min_le_left _ _).trans hxa)
          simpa only [hpre] using ih

theorem bottleneck_le_of_tail_prices (price : V → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (x : V) (xs : List V)
    (h : ∀ v ∈ xs, price v ≤ a) : bottleneck price (x :: xs) ≤ a := by
  induction xs generalizing x with
  | nil => exact ha
  | cons y ys ih =>
    change max (min (price x) (price y)) (bottleneck price (y :: ys)) ≤ a
    refine max_le ((min_le_right _ _).trans (h y (by simp))) ?_
    exact ih y (fun v hv => h v (List.mem_cons_of_mem _ hv))

/-- The last high occurrence exists constructively as a decomposition of
the finite path. Everything after it has price at most the threshold. -/
theorem exists_last_above (price : V → ℝ) (a : ℝ) (xs : List V)
    (h : ∃ v ∈ xs, a < price v) :
    ∃ before z after, xs = before ++ z :: after ∧ a < price z ∧
      (∀ v ∈ after, price v ≤ a) := by
  induction xs with
  | nil => simpa using h
  | cons x xs ih =>
    by_cases ht : ∃ v ∈ xs, a < price v
    · obtain ⟨before,z,after,heq,hz,hlow⟩ := ih ht
      refine ⟨x :: before,z,after,?_,hz,hlow⟩
      simp [heq]
    · have hx : a < price x := by
        obtain ⟨v,hv,hvhigh⟩ := h
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hvhigh
        · exact False.elim (ht ⟨v,hv,hvhigh⟩)
      refine ⟨[],x,xs,rfl,hx,?_⟩
      intro v hv
      exact le_of_not_gt (fun hh => ht ⟨v,hv,hh⟩)

/-- The exceptional-cluster exit is a suffix beginning at a high occurrence
and its whole shortcut is paid by the cluster's activity. -/
theorem exists_affordable_last_high_suffix (price : V → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (xs : List V) (h : ∃ v ∈ xs, a < price v) :
    ∃ before z after, xs = before ++ z :: after ∧ a < price z ∧
      bottleneck price (z :: after) ≤ a := by
  obtain ⟨before,z,after,heq,hz,hlow⟩ := exists_last_above price a xs h
  exact ⟨before,z,after,heq,hz,bottleneck_le_of_tail_prices price a ha z after hlow⟩

/-- Splitting a path at a shared occurrence takes the maximum of the two
segment bottlenecks. It does not add the step prices. -/
theorem bottleneck_append_shared (price : V → ℝ) (xs : List V)
    (z : V) (zs : List V) :
    bottleneck price (xs ++ z :: zs) =
      max (bottleneck price (xs ++ [z])) (bottleneck price (z :: zs)) := by
  induction xs with
  | nil => simpa [bottleneck] using (max_eq_right (bottleneck_nonneg price (z :: zs))).symm
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, bottleneck]
      rw [max_assoc, max_eq_right (bottleneck_nonneg price (z :: zs))]
    | cons y ys =>
      simp only [List.cons_append, bottleneck] at ih ⊢
      rw [ih, max_assoc]

end BuyAtBulkTight.Spanner
