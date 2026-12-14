import BuyAtBulkTight.Tariff.FiniteMenu

/-! Scaling and reindexing finite menus preserve their represented values. -/
noncomputable section
namespace BuyAtBulkTight.Tariff.FiniteMenu
variable {A B : Type*} (M : FiniteMenu A)

def scale (r : ℝ) (hr : 0 ≤ r) : FiniteMenu A where
  buying a := r * M.buying a
  rental a := r * M.rental a
  buying_nonneg a := mul_nonneg hr (M.buying_nonneg a)
  rental_nonneg a := mul_nonneg hr (M.rental_nonneg a)

def reindex (e : B ≃ A) : FiniteMenu B where
  buying b := M.buying (e b)
  rental b := M.rental (e b)
  buying_nonneg b := M.buying_nonneg (e b)
  rental_nonneg b := M.rental_nonneg (e b)

theorem scale_line (r : ℝ) (hr : 0 ≤ r) (a : A) (u : ℝ) :
    (M.scale r hr).line a u = r * M.line a u := by unfold scale line; ring

variable [Fintype A] [Nonempty A]

theorem scale_value (r : ℝ) (hr : 0 ≤ r) {u : ℝ} (hu : 0 ≤ u) :
    (M.scale r hr).value u = r * M.value u := by
  by_cases hu0 : u = 0
  · simp [hu0]
  · obtain ⟨a,ha⟩ := M.value_attained hu0
    obtain ⟨b,hb⟩ := (M.scale r hr).value_attained hu0
    apply le_antisymm
    · calc
        _ ≤ (M.scale r hr).line a u := (M.scale r hr).value_le_line a hu
        _ = r * M.value u := by rw [M.scale_line, ha]
    · calc
        _ ≤ r * M.line b u := mul_le_mul_of_nonneg_left (M.value_le_line b hu) hr
        _ = (M.scale r hr).value u := by rw [hb, M.scale_line]

theorem reindex_value [Fintype B] [Nonempty B] (e : B ≃ A) {u : ℝ} (hu : 0 ≤ u) :
    (M.reindex e).value u = M.value u := by
  by_cases hu0 : u = 0
  · simp [hu0]
  · obtain ⟨a,ha⟩ := M.value_attained hu0
    obtain ⟨b,hb⟩ := (M.reindex e).value_attained hu0
    apply le_antisymm
    · calc
        _ ≤ (M.reindex e).line (e.symm a) u := (M.reindex e).value_le_line _ hu
        _ = M.value u := by simpa only [reindex, line, Equiv.apply_symm_apply] using ha.symm
    · calc
        _ ≤ M.line (e b) u := M.value_le_line _ hu
        _ = (M.reindex e).value u := hb.symm

end BuyAtBulkTight.Tariff.FiniteMenu
