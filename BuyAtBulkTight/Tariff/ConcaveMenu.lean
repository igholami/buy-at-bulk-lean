import BuyAtBulkTight.Tariff.FiniteMenu
import BuyAtBulkTight.Tariff.AdjacentKnots
import BuyAtBulkTight.Tariff.Secants

/-! The piecewise-linear interpolant is an explicit finite affine menu. -/
noncomputable section
namespace BuyAtBulkTight.Tariff

variable (S : Finset ℝ) {D : ℝ} {C : ℝ → ℝ}
  (bounds : ∀ t ∈ S, 0 ≤ t ∧ t ≤ D) (h0 : C 0 = 0)
  (mono : MonotoneOn C (Set.Icc 0 D)) (concave : ConcaveOn ℝ (Set.Icc 0 D) C)

def segmentMenu : FiniteMenu (AdjacentKnots S) where
  buying p := secantIntercept C p.left p.right
  rental p := secantSlope C p.left p.right
  buying_nonneg p := secantIntercept_nonneg concave h0 (bounds _ p.left_mem).1 p.lt (bounds _ p.right_mem).2
  rental_nonneg p := secantSlope_nonneg mono (bounds _ p.left_mem).1 p.lt (bounds _ p.right_mem).2

theorem segmentMenu_line (p : AdjacentKnots S) (u : ℝ) :
    (segmentMenu S bounds h0 mono concave).line p u = secantValue C p.left p.right u :=
  (secant_affine C p.lt u).symm

variable [Nonempty (AdjacentKnots S)]

/-- At every load in the interval, one adjacent pair brackets that load,
so the minimum extended line is at most the concave tariff. -/
theorem segmentMenu_le (zero_mem : (0 : ℝ) ∈ S) (total_mem : D ∈ S)
    {u : ℝ} (hu : 0 ≤ u) (huD : u ≤ D) :
    (segmentMenu S bounds h0 mono concave).value u ≤ C u := by
  by_cases hu0 : u = 0
  · simp [hu0, h0]
  · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    obtain ⟨p,hp0,hp1⟩ := AdjacentKnots.bracket zero_mem total_mem hup huD
    calc
      _ ≤ (segmentMenu S bounds h0 mono concave).line p u := FiniteMenu.value_le_line _ p hu
      _ = secantValue C p.left p.right u := segmentMenu_line _ _ _ _ _ p u
      _ ≤ C u := secant_below_concave concave (bounds _ p.left_mem).1 p.lt
        (bounds _ p.right_mem).2 hp0.le hp1

/-- Every segment line lies above every queried value outside its own
open interval.  Consecutiveness excludes any queried point inside it. -/
theorem query_le_segmentMenu {t : ℝ} (ht : t ∈ S) :
    C t ≤ (segmentMenu S bounds h0 mono concave).value t := by
  by_cases ht0 : t = 0
  · simp [ht0, h0]
  · simp only [FiniteMenu.value, ite_eq_right ht0]
    apply Finset.le_inf'
    intro p _
    rw [segmentMenu_line]
    rcases p.outside ht with left | right
    · exact secant_above_left concave (bounds _ ht).1 left p.lt (bounds _ p.right_mem).2
    · exact secant_above_right concave (bounds _ p.left_mem).1 p.lt right (bounds _ ht).2

theorem segmentMenu_at_query (zero_mem : (0 : ℝ) ∈ S) (total_mem : D ∈ S)
    {t : ℝ} (ht : t ∈ S) : (segmentMenu S bounds h0 mono concave).value t = C t :=
  le_antisymm (segmentMenu_le S bounds h0 mono concave zero_mem total_mem (bounds _ ht).1 (bounds _ ht).2)
    (query_le_segmentMenu S bounds h0 mono concave ht)

include h0 concave in
theorem concave_ratio {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) (huD : u ≤ D) :
    C u ≤ (u / t) * C t := by
  have hu : 0 < u := ht.trans_le htu
  have share := concave_share concave h0 ht.le htu hu huD
  have multiplied := mul_le_mul_of_nonneg_right share hu.le
  have cancel : (t / u * C u) * u = t * C u := by field_simp
  rw [cancel] at multiplied
  have target : C u ≤ (u * C t) / t := (le_div_iff₀ ht).mpr (by nlinarith)
  convert target using 1 <;> ring

/-- A queried predecessor at relative distance `1+eps` controls the
interpolant's multiplicative error at that load. -/
theorem tariff_le_segmentMenu {u eps : ℝ} (heps : 0 ≤ eps) (hu : 0 ≤ u) (huD : u ≤ D)
    (near : ∃ t ∈ S, 0 < t ∧ t ≤ u ∧ u ≤ (1 + eps) * t) :
    C u ≤ (1 + eps) * (segmentMenu S bounds h0 mono concave).value u := by
  obtain ⟨t,ht,ht0,htu,hut⟩ := near
  have Ct0 : 0 ≤ C t := by
    have h := mono ⟨le_rfl,ht0.le.trans (bounds _ ht).2⟩ (bounds _ ht) ht0.le
    simpa only [h0] using h
  have queried := query_le_segmentMenu S bounds h0 mono concave ht
  have interpolant := (segmentMenu S bounds h0 mono concave).monotone D
    (bounds _ ht) ⟨hu,huD⟩ htu
  have ratio : u / t ≤ 1 + eps := (div_le_iff₀ ht0).mpr hut
  calc
    C u ≤ (u / t) * C t := concave_ratio h0 concave ht0 htu huD
    _ ≤ (1 + eps) * C t := mul_le_mul_of_nonneg_right ratio Ct0
    _ ≤ _ := mul_le_mul_of_nonneg_left (queried.trans interpolant) (by linarith)

end BuyAtBulkTight.Tariff
