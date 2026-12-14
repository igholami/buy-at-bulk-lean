import BuyAtBulkTight.Tariff.Costs

/-! Affine segment lines of a concave zero-at-zero tariff. -/
noncomputable section
namespace BuyAtBulkTight.Tariff

def secantValue (C : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  ((b - x) * C a + (x - a) * C b) / (b - a)

def secantSlope (C : ℝ → ℝ) (a b : ℝ) : ℝ := (C b - C a) / (b - a)
def secantIntercept (C : ℝ → ℝ) (a b : ℝ) : ℝ := (b * C a - a * C b) / (b - a)

theorem secant_affine (C : ℝ → ℝ) {a b : ℝ} (hab : a < b) (x : ℝ) :
    secantValue C a b x = secantIntercept C a b + secantSlope C a b * x := by
  have hn : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  unfold secantValue secantIntercept secantSlope
  field_simp
  ring

theorem secant_at_left (C : ℝ → ℝ) {a b : ℝ} (hab : a < b) : secantValue C a b a = C a := by
  have hn : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  simp [secantValue, hn]

theorem secant_at_right (C : ℝ → ℝ) {a b : ℝ} (hab : a < b) : secantValue C a b b = C b := by
  have hn : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  simp [secantValue, hn]

theorem secant_below_concave {C : ℝ → ℝ} {D a b x : ℝ}
    (concave : ConcaveOn ℝ (Set.Icc 0 D) C) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ D)
    (hax : a ≤ x) (hxb : x ≤ b) : secantValue C a b x ≤ C x := by
  have hden : 0 < b - a := sub_pos.mpr hab
  have hn : b - a ≠ 0 := ne_of_gt hden
  have total : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp; ring
  have point : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by field_simp; ring
  have bound : (b - x) / (b - a) * C a + (x - a) / (b - a) * C b ≤
      C ((b - x) / (b - a) * a + (x - a) / (b - a) * b) :=
    concave.2 ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩
      (div_nonneg (sub_nonneg.mpr hxb) hden.le) (div_nonneg (sub_nonneg.mpr hax) hden.le) total
  rw [point] at bound
  have expression : secantValue C a b x =
      (b - x) / (b - a) * C a + (x - a) / (b - a) * C b := by
    unfold secantValue
    ring
  rwa [expression]

theorem secant_above_left {C : ℝ → ℝ} {D a b t : ℝ}
    (concave : ConcaveOn ℝ (Set.Icc 0 D) C) (ht : 0 ≤ t) (hta : t ≤ a)
    (hab : a < b) (hb : b ≤ D) : C t ≤ secantValue C a b t := by
  have htb : t < b := hta.trans_lt hab
  have bound := secant_below_concave concave ht htb hb hta hab.le
  unfold secantValue at bound ⊢
  have numerator := (div_le_iff₀ (sub_pos.mpr htb)).mp bound
  apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
  nlinarith

theorem secant_above_right {C : ℝ → ℝ} {D a b t : ℝ}
    (concave : ConcaveOn ℝ (Set.Icc 0 D) C) (ha : 0 ≤ a) (hab : a < b)
    (hbt : b ≤ t) (ht : t ≤ D) : C t ≤ secantValue C a b t := by
  have hat : a < t := hab.trans_le hbt
  have bound := secant_below_concave concave ha hat ht hab.le hbt
  unfold secantValue at bound ⊢
  have numerator := (div_le_iff₀ (sub_pos.mpr hat)).mp bound
  apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
  nlinarith

theorem secantSlope_nonneg {C : ℝ → ℝ} {D a b : ℝ}
    (mono : MonotoneOn C (Set.Icc 0 D)) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ D) :
    0 ≤ secantSlope C a b := by
  exact div_nonneg (sub_nonneg.mpr (mono ⟨ha,hab.le.trans hb⟩ ⟨ha.trans hab.le,hb⟩ hab.le))
    (sub_nonneg.mpr hab.le)

theorem secantIntercept_nonneg {C : ℝ → ℝ} {D a b : ℝ}
    (concave : ConcaveOn ℝ (Set.Icc 0 D) C) (h0 : C 0 = 0)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ D) : 0 ≤ secantIntercept C a b := by
  have bound := secant_above_left concave (t := 0) le_rfl ha hab hb
  rw [h0, secant_affine C hab, mul_zero, add_zero] at bound
  exact bound

end BuyAtBulkTight.Tariff
