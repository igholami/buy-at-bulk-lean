import BuyAtBulkTight.Tariff.Costs

/-! A fixed additive grid on an interval of aspect ratio at most two. -/
noncomputable section
namespace BuyAtBulkTight.Tariff

def gridPoint (lower upper : ℝ) (c k : ℕ) : ℝ :=
  lower + (upper - lower) * (k : ℝ) / (c : ℝ)

@[simp] theorem gridPoint_zero (lower upper : ℝ) (c : ℕ) : gridPoint lower upper c 0 = lower := by
  simp [gridPoint]

theorem gridPoint_last (lower upper : ℝ) {c : ℕ} (hc : 0 < c) :
    gridPoint lower upper c c = upper := by
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hc
  unfold gridPoint
  field_simp
  ring

theorem gridPoint_ge_lower {lower upper : ℝ} {c k : ℕ} (hlu : lower ≤ upper) :
    lower ≤ gridPoint lower upper c k := by
  unfold gridPoint
  have hn : 0 ≤ (upper - lower) * (k : ℝ) / (c : ℝ) := by positivity
  linarith

theorem gridPoint_le_upper {lower upper : ℝ} {c k : ℕ} (hlu : lower ≤ upper)
    (hc : 0 < c) (hk : k ≤ c) : gridPoint lower upper c k ≤ upper := by
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hkr : (k : ℝ) ≤ c := by exact_mod_cast hk
  have bound : (k : ℝ) / (c : ℝ) ≤ 1 := (div_le_one hcr).mpr hkr
  have h := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr hlu)
  unfold gridPoint
  rw [mul_div_assoc]
  nlinarith

/-- Some grid point is just below the target load, within a multiplicative
factor `1 + 1/c`.  The proof also covers singleton intervals. -/
theorem grid_covers {lower upper x : ℝ} {c : ℕ} (hc : 0 < c)
    (hl : 0 < lower) (hlu : lower ≤ upper) (htwo : upper ≤ 2 * lower)
    (hxl : lower ≤ x) (hxu : x ≤ upper) :
    ∃ k : Fin (c + 1), gridPoint lower upper c k.val ≤ x ∧
      x ≤ (1 + 1 / (c : ℝ)) * gridPoint lower upper c k.val := by
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  by_cases equal : upper = lower
  · have hx : x = lower := by linarith
    refine ⟨⟨0, by omega⟩, ?_, ?_⟩
    · simp [hx]
    · simp only [gridPoint_zero, hx]
      calc
        lower ≤ lower + lower / (c : ℝ) := le_add_of_nonneg_right (div_nonneg hl.le hcr.le)
        _ = _ := by ring
  · have gap : 0 < upper - lower := sub_pos.mpr (lt_of_le_of_ne hlu (Ne.symm equal))
    let mesh : ℝ := (upper - lower) / (c : ℝ)
    have mesh_pos : 0 < mesh := div_pos gap hcr
    have mesh_c : (c : ℝ) * mesh = upper - lower := by
      dsimp [mesh]
      field_simp
    let ratio : ℝ := (x - lower) / mesh
    have ratio0 : 0 ≤ ratio := div_nonneg (sub_nonneg.mpr hxl) mesh_pos.le
    have ratio_le : ratio ≤ (c : ℝ) := by
      apply (div_le_iff₀ mesh_pos).mpr
      rw [mesh_c]
      linarith
    let k : ℕ := ⌊ratio⌋₊
    have kr : (k : ℝ) ≤ ratio := Nat.floor_le ratio0
    have ratio_lt : ratio < (k : ℝ) + 1 := Nat.lt_floor_add_one ratio
    have kc : k ≤ c := by exact_mod_cast kr.trans ratio_le
    have formula : gridPoint lower upper c k = lower + mesh * (k : ℝ) := by
      dsimp [gridPoint, mesh]
      ring
    have low : gridPoint lower upper c k ≤ x := by
      have bound := (le_div_iff₀ mesh_pos).mp kr
      rw [formula]
      nlinarith
    have near : x ≤ gridPoint lower upper c k + mesh := by
      have bound := (div_lt_iff₀ mesh_pos).mp ratio_lt
      rw [formula]
      nlinarith
    have step_le : mesh ≤ gridPoint lower upper c k / (c : ℝ) := by
      apply (le_div_iff₀ hcr).mpr
      have low_grid := gridPoint_ge_lower (c := c) (k := k) hlu
      nlinarith
    refine ⟨⟨k, by omega⟩, low, ?_⟩
    calc
      x ≤ gridPoint lower upper c k + mesh := near
      _ ≤ gridPoint lower upper c k + gridPoint lower upper c k / (c : ℝ) := add_le_add le_rfl step_le
      _ = _ := by ring

end BuyAtBulkTight.Tariff
