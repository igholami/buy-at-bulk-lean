import BuyAtBulkTight.Packing.ThresholdPrefix
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Concrete node-weighted walks and marked-prefix arms

Walk costs count every occurrence of a vertex, including both endpoints.
Consequently the length certificates remain valid under concatenation.
-/

noncomputable section
namespace BuyAtBulkTight.Rounding

open BuyAtBulkTight.Packing

variable {V : Type*} {G : SimpleGraph V}

def walkCost (weight : V → ℝ) {s t : V} (w : G.Walk s t) : ℝ :=
  listCost weight w.support

@[simp] theorem walkCost_nil (weight : V → ℝ) (s : V) :
    walkCost weight (SimpleGraph.Walk.nil : G.Walk s s) = weight s := by
  simp [walkCost]

@[simp] theorem walkCost_cons (weight : V → ℝ) {s u t : V}
    (edge : G.Adj s u) (w : G.Walk u t) :
    walkCost weight (w.cons edge) = weight s + walkCost weight w := rfl

theorem walkCost_nonneg (weight : V → ℝ) (hw : ∀ v, 0 ≤ weight v)
    {s t : V} (w : G.Walk s t) : 0 ≤ walkCost weight w := listCost_nonneg weight hw _

@[simp] theorem walkCost_reverse (weight : V → ℝ) {s t : V} (w : G.Walk s t) :
    walkCost weight w.reverse = walkCost weight w := by
  simp [walkCost, listCost]

@[simp] theorem walkCost_copy (weight : V → ℝ) {s t s' t' : V}
    (w : G.Walk s t) (hs : s = s') (ht : t = t') :
    walkCost weight (w.copy hs ht) = walkCost weight w := by
  simp only [walkCost, SimpleGraph.Walk.support_copy]

theorem walkCost_append (weight : V → ℝ) {s u t : V}
    (p : G.Walk s u) (q : G.Walk u t) :
    walkCost weight (p.append q) = walkCost weight p + walkCost weight q - weight u := by
  have hq : listCost weight q.support = weight u + listCost weight q.support.tail := by
    conv_lhs => rw [← q.cons_tail_support]
    rfl
  simp only [walkCost, SimpleGraph.Walk.support_append, listCost_append]
  linarith

theorem walkCost_append_le (weight : V → ℝ) (hw : ∀ v, 0 ≤ weight v)
    {s u t : V} (p : G.Walk s u) (q : G.Walk u t) :
    walkCost weight (p.append q) ≤ walkCost weight p + walkCost weight q := by
  rw [walkCost_append]
  linarith [hw u]

theorem walkCost_mono (weight weight' : V → ℝ) (h : ∀ v, weight v ≤ weight' v)
    {s t : V} (w : G.Walk s t) : walkCost weight w ≤ walkCost weight' w :=
  listCost_mono weight weight' h _

theorem walkCost_takeUntil_le [DecidableEq V] (weight : V → ℝ)
    (hw : ∀ v, 0 ≤ weight v) {s t v : V} (w : G.Walk s t) (hv : v ∈ w.support) :
    walkCost weight (w.takeUntil v hv) ≤ walkCost weight w := by
  obtain ⟨suffix, hsuffix⟩ := w.support_takeUntil_prefix_support hv
  change listCost weight (w.takeUntil v hv).support ≤ listCost weight w.support
  rw [← hsuffix, listCost_append]
  exact le_add_of_nonneg_right (listCost_nonneg weight hw suffix)

theorem threshold_pos_of_mark (buying : V → ℝ) {τ : ℝ} {p : List V} {v : V}
    (hv : v ∈ thresholdPrefix buying τ p) : 0 < τ := by
  by_contra hn
  rw [thresholdPrefix_of_nonpos buying (le_of_not_gt hn)] at hv
  simp at hv

/-- The actual graph prefix through a mark has residual price below the
threshold once the meeting vertex has been purchased. -/
theorem marked_takeUntil_residual_lt [DecidableEq V] (buying residual : V → ℝ)
    (hres : ∀ v, residual v ≤ buying v) {s t v : V} (w : G.Walk s t)
    (hzero : residual v = 0) (τ : ℝ)
    (hmark : v ∈ thresholdPrefix buying τ w.support) :
    walkCost residual (w.takeUntil v (mem_of_mem_thresholdPrefix buying τ hmark)) < τ := by
  induction w generalizing τ with
  | nil =>
    have hv := mem_of_mem_thresholdPrefix buying τ hmark
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    subst v
    simpa [hzero] using threshold_pos_of_mark buying hmark
  | @cons s u t edge w ih =>
    have hτ : 0 < τ := threshold_pos_of_mark buying hmark
    by_cases hsv : s = v
    · subst v
      simpa [hzero] using hτ
    · have htail : v ∈ thresholdPrefix buying (τ - buying s) w.support := by
        simp only [SimpleGraph.Walk.support_cons, thresholdPrefix,
          ite_eq_right (not_le_of_gt hτ), List.mem_cons] at hmark
        exact hmark.resolve_left (Ne.symm hsv)
      have hi := ih (τ - buying s) htail
      rw [SimpleGraph.Walk.takeUntil_cons
        (mem_of_mem_thresholdPrefix buying (τ - buying s) htail) hsv edge]
      rw [walkCost_cons]
      linarith [hres s]

/-- An arm is the first witness prefix followed by the reverse of the
earlier center's witness prefix. -/
def markedArm [DecidableEq V] (buying : V → ℝ) (τ : ℝ)
    {s t c d v : V} (p : G.Walk s t) (q : G.Walk c d)
    (hp : v ∈ thresholdPrefix buying τ p.support)
    (hq : v ∈ thresholdPrefix buying τ q.support) : G.Walk s c :=
  (p.takeUntil v (mem_of_mem_thresholdPrefix buying τ hp)).append
    (q.takeUntil v (mem_of_mem_thresholdPrefix buying τ hq)).reverse

theorem markedArm_buying_le [DecidableEq V] (buying residual : V → ℝ) (τ : ℝ)
    (hres : ∀ v, residual v ≤ buying v) (hr : ∀ v, 0 ≤ residual v)
    {s t c d v : V} (p : G.Walk s t) (q : G.Walk c d)
    (hzero : residual v = 0)
    (hp : v ∈ thresholdPrefix buying τ p.support)
    (hq : v ∈ thresholdPrefix buying τ q.support) :
    walkCost residual (markedArm buying τ p q hp hq) ≤ 2 * τ := by
  have hleft := marked_takeUntil_residual_lt buying residual hres p hzero τ hp
  have hright := marked_takeUntil_residual_lt buying residual hres q hzero τ hq
  have hsum := walkCost_append_le residual hr
    (p.takeUntil v (mem_of_mem_thresholdPrefix buying τ hp))
    (q.takeUntil v (mem_of_mem_thresholdPrefix buying τ hq)).reverse
  rw [walkCost_reverse] at hsum
  change walkCost residual (markedArm buying τ p q hp hq) ≤ _ at hsum
  linarith

theorem markedArm_length_le [DecidableEq V] (buying length : V → ℝ) (τ : ℝ)
    (hl : ∀ v, 0 ≤ length v) {s t c d v : V} (p : G.Walk s t) (q : G.Walk c d)
    (hp : v ∈ thresholdPrefix buying τ p.support)
    (hq : v ∈ thresholdPrefix buying τ q.support) :
    walkCost length (markedArm buying τ p q hp hq) ≤ walkCost length p + walkCost length q := by
  have hleft := walkCost_takeUntil_le length hl p (mem_of_mem_thresholdPrefix buying τ hp)
  have hright := walkCost_takeUntil_le length hl q (mem_of_mem_thresholdPrefix buying τ hq)
  have hsum := walkCost_append_le length hl
    (p.takeUntil v (mem_of_mem_thresholdPrefix buying τ hp))
    (q.takeUntil v (mem_of_mem_thresholdPrefix buying τ hq)).reverse
  rw [walkCost_reverse] at hsum
  change walkCost length (markedArm buying τ p q hp hq) ≤ _ at hsum
  linarith

def residualPrice [DecidableEq V] (buying : V → ℝ) (bought : Finset V) (v : V) : ℝ :=
  if v ∈ bought then 0 else buying v

theorem residualPrice_nonneg [DecidableEq V] (buying : V → ℝ) (bought : Finset V)
    (hb : ∀ v, 0 ≤ buying v) (v : V) : 0 ≤ residualPrice buying bought v := by
  unfold residualPrice
  split_ifs
  · exact le_rfl
  · exact hb v

theorem residualPrice_le [DecidableEq V] (buying : V → ℝ) (bought : Finset V)
    (hb : ∀ v, 0 ≤ buying v) (v : V) : residualPrice buying bought v ≤ buying v := by
  unfold residualPrice
  split_ifs
  · exact hb v
  · exact le_rfl

@[simp] theorem residualPrice_of_bought [DecidableEq V] (buying : V → ℝ)
    {bought : Finset V} {v : V} (hv : v ∈ bought) : residualPrice buying bought v = 0 := by
  simp [residualPrice, hv]

end BuyAtBulkTight.Rounding
