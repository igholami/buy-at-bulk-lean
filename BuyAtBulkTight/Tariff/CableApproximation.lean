import BuyAtBulkTight.Tariff.FiniteMenu
import Mathlib.Algebra.Order.Floor.Semiring

set_option autoImplicit false

/-!
# Integer cable installations and their finite affine menu

Every cable type has a positive capacity and a nonnegative buying cost.
Capacities add across an arbitrary finite installation. An affine menu
option can be implemented by a ceiling number of copies, and the menu
value is at most twice the cost of every feasible integer installation.
No optimal installation is assumed or computed.
-/

noncomputable section
namespace BuyAtBulkTight.Tariff
open scoped BigOperators

structure CableMenu (A : Type*) where
  buying : A → ℝ
  capacity : A → ℝ
  buying_nonneg : ∀ a, 0 ≤ buying a
  capacity_pos : ∀ a, 0 < capacity a

namespace CableMenu
variable {A : Type*} (C : CableMenu A)

def unitPrice (a : A) : ℝ := C.buying a / C.capacity a

theorem unitPrice_nonneg (a : A) : 0 ≤ C.unitPrice a :=
  div_nonneg (C.buying_nonneg a) (C.capacity_pos a).le

def menu : FiniteMenu A where
  buying := C.buying
  rental := C.unitPrice
  buying_nonneg := C.buying_nonneg
  rental_nonneg := C.unitPrice_nonneg

def copies (a : A) (u : ℝ) : ℕ := ⌈u / C.capacity a⌉₊

theorem copies_capacity (a : A) (u : ℝ) : u ≤ (C.copies a u : ℝ) * C.capacity a :=
  (div_le_iff₀ (C.capacity_pos a)).mp (Nat.le_ceil (u / C.capacity a))

theorem copies_cost_le_line (a : A) (u : ℝ) (hu : 0 ≤ u) :
    (C.copies a u : ℝ) * C.buying a ≤ C.menu.line a u := by
  have hc := (Nat.ceil_lt_add_one (div_nonneg hu (C.capacity_pos a).le)).le
  have hm := mul_le_mul_of_nonneg_right hc (C.buying_nonneg a)
  change (C.copies a u : ℝ) * C.buying a ≤ _ at hm
  apply hm.trans_eq
  unfold menu FiniteMenu.line unitPrice
  ring

@[simp] theorem copies_zero (a : A) : C.copies a 0 = 0 := by simp [copies]

variable [Fintype A]

def installationCapacity (count : A → ℕ) : ℝ := ∑ a, (count a : ℝ) * C.capacity a

def installationCost (count : A → ℕ) : ℝ := ∑ a, (count a : ℝ) * C.buying a

def Feasible (u : ℝ) (count : A → ℕ) : Prop := u ≤ C.installationCapacity count

theorem installationCapacity_nonneg (count : A → ℕ) : 0 ≤ C.installationCapacity count :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (Nat.cast_nonneg _) (C.capacity_pos a).le)

theorem installationCost_nonneg (count : A → ℕ) : 0 ≤ C.installationCost count :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (Nat.cast_nonneg _) (C.buying_nonneg a))

@[simp] theorem zero_capacity : C.installationCapacity (fun _ => 0) = 0 := by
  simp [installationCapacity]

@[simp] theorem zero_cost : C.installationCost (fun _ => 0) = 0 := by
  simp [installationCost]

def singleInstallation (a : A) (u : ℝ) : A → ℕ := by
  classical
  exact fun b => if b = a then C.copies a u else 0

theorem single_capacity (a : A) (u : ℝ) :
    C.installationCapacity (C.singleInstallation a u) = (C.copies a u : ℝ) * C.capacity a := by
  classical
  simp [installationCapacity, singleInstallation, ite_mul]

theorem single_cost (a : A) (u : ℝ) :
    C.installationCost (C.singleInstallation a u) = (C.copies a u : ℝ) * C.buying a := by
  classical
  simp [installationCost, singleInstallation, ite_mul]

theorem single_feasible (a : A) (u : ℝ) : C.Feasible u (C.singleInstallation a u) := by
  rw [Feasible, single_capacity]
  exact C.copies_capacity a u

theorem single_cost_le_line (a : A) (u : ℝ) (hu : 0 ≤ u) :
    C.installationCost (C.singleInstallation a u) ≤ C.menu.line a u := by
  rw [single_cost]
  exact C.copies_cost_le_line a u hu

theorem used_buying_le_cost (count : A → ℕ) (a : A) (ha : 0 < count a) :
    C.buying a ≤ C.installationCost count := by
  have hcount : (1 : ℝ) ≤ count a := by exact_mod_cast ha
  have hsingle := Finset.single_le_sum (s := Finset.univ)
    (f := fun b => (count b : ℝ) * C.buying b)
    (fun b _ => mul_nonneg (Nat.cast_nonneg _) (C.buying_nonneg b)) (Finset.mem_univ a)
  have hfirst := mul_le_mul_of_nonneg_right hcount (C.buying_nonneg a)
  calc
    C.buying a ≤ (count a : ℝ) * C.buying a := by simpa only [one_mul] using hfirst
    _ ≤ C.installationCost count := hsingle

theorem used_nonempty (count : A → ℕ) (u : ℝ) (hu : 0 < u) (feasible : C.Feasible u count) :
    ∃ a, 0 < count a := by
  by_contra hn
  have hzero : ∀ a, count a = 0 := by
    intro a
    exact Nat.eq_zero_of_not_pos (fun ha => hn ⟨a, ha⟩)
  have hc : C.installationCapacity count = 0 := by simp [installationCapacity, hzero]
  change u ≤ C.installationCapacity count at feasible
  rw [hc] at feasible
  exact (not_lt_of_ge feasible) hu

/-- A least-unit-price type among those actually purchased has its
unit price times the whole installed capacity bounded by the total cost. -/
theorem least_unitPrice_capacity (count : A → ℕ) (a : A)
    (least : ∀ b, 0 < count b → C.unitPrice a ≤ C.unitPrice b) :
    C.unitPrice a * C.installationCapacity count ≤ C.installationCost count := by
  unfold installationCapacity installationCost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : count b = 0
  · simp [hb]
  · have hmin := least b (Nat.pos_of_ne_zero hb)
    have hbase : C.unitPrice a * C.capacity b ≤ C.buying b :=
      (le_div_iff₀ (C.capacity_pos b)).mp hmin
    have hm := mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (count b))
    convert hm using 1 <;> ring

/-- The comparison type is selected from a supplied feasible integer
installation. This does not require an optimality hypothesis. -/
theorem exists_used_line_le_twice (count : A → ℕ) (u : ℝ) (hu : 0 < u)
    (feasible : C.Feasible u count) :
    ∃ a, 0 < count a ∧ C.menu.line a u ≤ 2 * C.installationCost count := by
  classical
  let used := Finset.univ.filter (fun a => 0 < count a)
  have hused : used.Nonempty := by
    obtain ⟨a, ha⟩ := C.used_nonempty count u hu feasible
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image used C.unitPrice hused
  have hapos : 0 < count a := (Finset.mem_filter.mp ha).2
  have hleast : ∀ b, 0 < count b → C.unitPrice a ≤ C.unitPrice b := by
    intro b hb
    exact hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
  have hb := C.used_buying_le_cost count a hapos
  have hcap := C.least_unitPrice_capacity count a hleast
  have huprice : C.unitPrice a * u ≤ C.installationCost count :=
    (mul_le_mul_of_nonneg_left feasible (C.unitPrice_nonneg a)).trans hcap
  refine ⟨a, hapos, ?_⟩
  change C.buying a + C.unitPrice a * u ≤ _
  linarith

variable [Nonempty A]

/-- The menu is within a factor of two of every feasible mixed-type
installation, including zero traffic and zero cable prices. -/
theorem value_le_twice_installation (count : A → ℕ) (u : ℝ) (hu : 0 ≤ u)
    (feasible : C.Feasible u count) : C.menu.value u ≤ 2 * C.installationCost count := by
  by_cases hu0 : u = 0
  · rw [hu0, FiniteMenu.value_zero]
    exact mul_nonneg (by norm_num) (C.installationCost_nonneg count)
  · obtain ⟨a, _, ha⟩ := C.exists_used_line_le_twice count u (lt_of_le_of_ne hu (Ne.symm hu0)) feasible
    exact (C.menu.value_le_line a hu).trans ha

/-- A menu value can be implemented by a concrete integer installation
consisting of copies of one attained affine option. -/
theorem exists_installation_le_value (u : ℝ) (hu : 0 ≤ u) :
    ∃ count : A → ℕ, C.Feasible u count ∧ C.installationCost count ≤ C.menu.value u := by
  by_cases hu0 : u = 0
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · simp [Feasible, hu0]
    · simp [hu0]
  · obtain ⟨a, ha⟩ := C.menu.value_attained hu0
    exact ⟨C.singleInstallation a u, C.single_feasible a u,
      (C.single_cost_le_line a u hu).trans_eq ha.symm⟩

/-- An explicit single-type installation is a factor-two replacement
for any feasible mixed installation. -/
theorem exists_factor_two_installation (count : A → ℕ) (u : ℝ) (hu : 0 ≤ u)
    (feasible : C.Feasible u count) :
    ∃ replacement : A → ℕ, C.Feasible u replacement ∧
      C.installationCost replacement ≤ C.menu.value u ∧
      C.installationCost replacement ≤ 2 * C.installationCost count := by
  obtain ⟨replacement, hr, hcost⟩ := C.exists_installation_le_value u hu
  exact ⟨replacement, hr, hcost, hcost.trans (C.value_le_twice_installation count u hu feasible)⟩

#print axioms value_le_twice_installation
#print axioms exists_installation_le_value
#print axioms exists_factor_two_installation

end CableMenu
end BuyAtBulkTight.Tariff
