import BuyAtBulkTight.Solver.SequentialCompact
import BuyAtBulkTight.Solver.SequentialFlowTransport

/-! Pushing a finite path flow through an actual path map cannot increase its
support. Colliding paths are summed; no replacement distribution is assumed. -/
set_option autoImplicit false
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.UnitFlow
open scoped BigOperators
variable {A B : Type} [Fintype A] [Fintype B]
local instance supportTransportDecEq : DecidableEq B := Classical.decEq _

@[ext] theorem ext {f g : UnitFlow A} (masses : ∀ a, f.mass a = g.mass a) : f = g := by
  cases f with
  | mk fm fn fu =>
    cases g with
    | mk gm gn gu =>
      have equal : fm = gm := funext masses
      cases equal
      rfl

theorem push_support_subset (map : A → B) (f : UnitFlow A) :
    (f.push map).positiveSupport ⊆ f.positiveSupport.image map := by
  classical
  intro b member
  have nonzero : (∑ a, if map a = b then f.mass a else 0) ≠ 0 :=
    (Finset.mem_filter.mp member).2
  obtain ⟨a, _, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
  by_cases equal : map a = b
  · have positive : f.mass a ≠ 0 := by simpa only [ite_eq_left equal] using term
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, positive⟩, equal⟩
  · simp only [ite_eq_right equal, ne_eq, not_true_eq_false] at term

theorem push_support_card_le (map : A → B) (f : UnitFlow A) :
    (f.push map).positiveSupport.card ≤ f.positiveSupport.card := by
  classical
  exact (Finset.card_le_card (push_support_subset map f)).trans Finset.card_image_le

theorem dirac_support_card (a : A) : (UnitFlow.dirac a).positiveSupport.card = 1 := by
  classical
  have support : (UnitFlow.dirac a).positiveSupport = {a} := by
    ext b
    simp [positiveSupport, dirac]
  rw [support, Finset.card_singleton]

theorem push_subtype (predicate : B → Prop) [DecidablePred predicate]
    (map : A → {b : B // predicate b}) (f : UnitFlow A) (b : B) :
    (f.push (fun a => (map a).val)).mass b =
      if hb : predicate b then (f.push map).mass ⟨b,hb⟩ else 0 := by
  classical
  by_cases hb : predicate b
  · rw [dite_eq_left hb]
    unfold push
    apply Finset.sum_congr rfl
    intro a _
    simp only [Subtype.ext_iff]
  · rw [dite_eq_right hb]
    apply Finset.sum_eq_zero
    intro a _
    have different : (map a).val ≠ b := by
      intro equal
      exact hb (equal ▸ (map a).property)
    exact ite_eq_right different

end BuyAtBulkTight.Solver.Sequential.UnitFlow
