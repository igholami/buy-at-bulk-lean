import BuyAtBulkTight.Tariff.CompactMenuLP

/-! A common finite option alphabet on the node-reduced graph. Options
belonging to another resource duplicate a designated local option; the
extra option is free only at vertices without a resource. Consequently
this extension is exact and has polynomially many coordinates. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BuyAtBulkTight.Tariff.MenuOptionExtension
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {R V : Type} [Fintype R] [Fintype V] {A : R → Type} [∀ a, Fintype (A a)]

abbrev SharedOption (A : R → Type) := Unit ⊕ ((a : R) × A a)

theorem sharedOption_count : Fintype.card (SharedOption A) = 1 + ∑ a, Fintype.card (A a) := by
  simp [SharedOption, Fintype.card_sum, Fintype.card_sigma]

def select (default : (a : R) → A a) (a : R) : SharedOption A → A a
  | .inl _ => default a
  | .inr ⟨b, option⟩ => if same : b = a then same ▸ option else default a

@[simp] theorem select_self (default : (a : R) → A a) (a : R) (option : A a) :
    select default a (.inr ⟨a, option⟩) = option := by
  simp [select]

def extendValue (location : R → V) (free : V → ℚ) (g : (a : R) → A a → ℚ)
    (v : V) : SharedOption A → ℚ
  | .inl _ => if (∃ a, location a = v) then 0 else free v
  | .inr ⟨a, option⟩ => if location a = v then g a option else 0

def price (location : R → V) (default : (a : R) → A a)
    (cost : (a : R) → A a → ℚ) (v : V) (option : SharedOption A) : ℚ :=
  ∑ a, if location a = v then cost a (select default a option) else 0

theorem sum_extend (location : R → V) (free : V → ℚ)
    (g : (a : R) → A a → ℚ) (v : V) :
    (∑ option, extendValue location free g v option) =
      (if (∃ a, location a = v) then 0 else free v) +
        ∑ a, ∑ option, if location a = v then g a option else 0 := by
  simp [SharedOption, extendValue, Fintype.sum_sum_type, Fintype.sum_sigma]

theorem sum_extend_at (location : R → V) (injective : Function.Injective location)
    (free : V → ℚ) (g : (a : R) → A a → ℚ) (a : R) :
    (∑ option, extendValue location free g (location a) option) = ∑ option, g a option := by
  rw [sum_extend]
  have eqiff (b : R) : location b = location a ↔ b = a := injective.eq_iff
  simp [eqiff]

theorem sum_extend_free (location : R → V) (free : V → ℚ)
    (g : (a : R) → A a → ℚ) (v : V) (unassigned : ¬∃ a, location a = v) :
    (∑ option, extendValue location free g v option) = free v := by
  rw [sum_extend]
  have absent (a : R) : location a ≠ v := fun equal => unassigned ⟨a, equal⟩
  simp [unassigned, absent]

theorem extend_nonneg (location : R → V) (free : V → ℚ)
    (g : (a : R) → A a → ℚ) (hf : ∀ v, 0 ≤ free v) (hg : ∀ a option, 0 ≤ g a option)
    (v : V) (option : SharedOption A) : 0 ≤ extendValue location free g v option := by
  cases option with
  | inl _ => simp only [extendValue]; split_ifs <;> first | exact le_rfl | exact hf v
  | inr ao => simp only [extendValue]; split_ifs <;> first | exact hg ao.1 ao.2 | exact le_rfl

theorem extend_mono (location : R → V) (free free' : V → ℚ)
    (g g' : (a : R) → A a → ℚ) (hf : ∀ v, free v ≤ free' v)
    (hg : ∀ a option, g a option ≤ g' a option) (v : V) (option : SharedOption A) :
    extendValue location free g v option ≤ extendValue location free' g' v option := by
  cases option with
  | inl _ => simp only [extendValue]; split_ifs <;> first | exact le_rfl | exact hf v
  | inr ao => simp only [extendValue]; split_ifs <;> first | exact hg ao.1 ao.2 | exact le_rfl

theorem price_at (location : R → V) (injective : Function.Injective location)
    (default : (a : R) → A a) (cost : (a : R) → A a → ℚ)
    (a : R) (option : SharedOption A) :
    price location default cost (location a) option = cost a (select default a option) := by
  have eqiff (b : R) : location b = location a ↔ b = a := injective.eq_iff
  simp [price, eqiff]

theorem price_free (location : R → V) (default : (a : R) → A a)
    (cost : (a : R) → A a → ℚ) (v : V) (unassigned : ¬∃ a, location a = v)
    (option : SharedOption A) : price location default cost v option = 0 := by
  have absent (a : R) : location a ≠ v := fun equal => unassigned ⟨a, equal⟩
  simp [price, absent]

theorem price_nonneg (location : R → V) (default : (a : R) → A a)
    (cost : (a : R) → A a → ℚ) (positive : ∀ a option, 0 ≤ cost a option)
    (v : V) (option : SharedOption A) : 0 ≤ price location default cost v option := by
  apply Finset.sum_nonneg
  intro a _
  split_ifs <;> first | exact positive a _ | exact le_rfl

theorem price_weighted_sum (location : R → V) (default : (a : R) → A a)
    (cost : (a : R) → A a → ℚ) (g : V → ℚ) (option : SharedOption A) :
    (∑ v, price location default cost v option * g v) =
      ∑ a, cost a (select default a option) * g (location a) := by
  simp only [price, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

theorem extension_cost (location : R → V) (injective : Function.Injective location)
    (default : (a : R) → A a) (cost g : (a : R) → A a → ℚ) (free : V → ℚ) :
    (∑ v, ∑ option, price location default cost v option *
      extendValue location free g v option) = ∑ a, ∑ option, cost a option * g a option := by
  rw [Finset.sum_comm, Fintype.sum_sum_type]
  have free_zero : (∑ option : Unit, ∑ v, price location default cost v (.inl option) *
      extendValue location free g v (.inl option)) = 0 := by
    apply Finset.sum_eq_zero
    intro option _
    apply Finset.sum_eq_zero
    intro v _
    by_cases covered : ∃ a, location a = v
    · simp [extendValue, covered]
    · simp [extendValue, covered, price_free location default cost v covered]
  rw [free_zero, zero_add, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro option _
  simp only [extendValue, mul_ite, mul_zero]
  simp [price_at location injective, select_self]

def collapseValue (location : R → V) (default : (a : R) → A a)
    (g : V → SharedOption A → ℚ) (a : R) (option : A a) : ℚ :=
  ∑ o, if select default a o = option then g (location a) o else 0

theorem collapse_total (location : R → V) (default : (a : R) → A a)
    (g : V → SharedOption A → ℚ) (a : R) :
    (∑ option, collapseValue location default g a option) = ∑ o, g (location a) o := by
  simp only [collapseValue]
  rw [Finset.sum_comm]
  simp

theorem collapse_nonneg (location : R → V) (default : (a : R) → A a)
    (g : V → SharedOption A → ℚ) (positive : ∀ v o, 0 ≤ g v o) (a : R) (option : A a) :
    0 ≤ collapseValue location default g a option := by
  apply Finset.sum_nonneg
  intro o _
  split_ifs <;> first | exact positive _ _ | exact le_rfl

theorem collapse_mono (location : R → V) (default : (a : R) → A a)
    (g g' : V → SharedOption A → ℚ) (bound : ∀ v o, g v o ≤ g' v o)
    (a : R) (option : A a) :
    collapseValue location default g a option ≤ collapseValue location default g' a option := by
  apply Finset.sum_le_sum
  intro o _
  split_ifs <;> first | exact bound _ _ | exact le_rfl

theorem collapse_cost (location : R → V) (default : (a : R) → A a)
    (cost : (a : R) → A a → ℚ) (g : V → SharedOption A → ℚ) :
    (∑ a, ∑ option, cost a option * collapseValue location default g a option) =
      ∑ v, ∑ o, price location default cost v o * g v o := by
  simp only [collapseValue, Finset.mul_sum, mul_ite, mul_zero]
  have local_sum (a : R) :
      (∑ option, ∑ o, if select default a o = option then cost a option * g (location a) o else 0) =
        ∑ o, cost a (select default a o) * g (location a) o := by
    rw [Finset.sum_comm]
    simp
  simp_rw [local_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  exact (price_weighted_sum location default cost (fun v => g v o) o).symm

end BuyAtBulkTight.Tariff.MenuOptionExtension

#print axioms BuyAtBulkTight.Tariff.MenuOptionExtension.extension_cost
#print axioms BuyAtBulkTight.Tariff.MenuOptionExtension.collapse_cost
