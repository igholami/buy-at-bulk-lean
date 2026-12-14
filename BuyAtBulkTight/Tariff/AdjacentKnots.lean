import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith

/-! Consecutive pairs of queried loads, constructed directly from a finite set. -/
noncomputable section
namespace BuyAtBulkTight.Tariff
attribute [local instance] Classical.propDecidable

def AdjacentKnots (S : Finset ℝ) :=
  {p : {x : ℝ // x ∈ S} × {x : ℝ // x ∈ S} //
    p.1.val < p.2.val ∧ ∀ t ∈ S, ¬(p.1.val < t ∧ t < p.2.val)}

instance (S : Finset ℝ) : Fintype (AdjacentKnots S) := by
  unfold AdjacentKnots
  infer_instance

namespace AdjacentKnots
variable {S : Finset ℝ}

def left (p : AdjacentKnots S) : ℝ := p.val.1.val
def right (p : AdjacentKnots S) : ℝ := p.val.2.val
theorem left_mem (p : AdjacentKnots S) : p.left ∈ S := p.val.1.property
theorem right_mem (p : AdjacentKnots S) : p.right ∈ S := p.val.2.property
theorem lt (p : AdjacentKnots S) : p.left < p.right := p.property.1
theorem outside (p : AdjacentKnots S) {t : ℝ} (ht : t ∈ S) : t ≤ p.left ∨ p.right ≤ t := by
  have gap := p.property.2 t ht
  by_cases h : t ≤ p.left
  · exact Or.inl h
  · exact Or.inr (le_of_not_gt (fun ht' => gap ⟨lt_of_not_ge h,ht'⟩))

theorem left_injective : Function.Injective (fun p : AdjacentKnots S => p.val.1) := by
  intro p q he
  have left_eq : p.left = q.left := congrArg Subtype.val he
  have right_eq : p.right = q.right := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hpq | hqp
    · exact (q.property.2 p.right p.right_mem) ⟨by change q.left < p.right; rw [← left_eq]; exact p.lt,hpq⟩
    · exact (p.property.2 q.right q.right_mem) ⟨by change p.left < q.right; rw [left_eq]; exact q.lt,hqp⟩
  apply Subtype.ext
  exact Prod.ext he (Subtype.ext right_eq)

theorem card_le (S : Finset ℝ) : Fintype.card (AdjacentKnots S) ≤ S.card := by
  simpa using Fintype.card_le_of_injective (fun p : AdjacentKnots S => p.val.1) left_injective

/-- Maximum queried load below `x` and minimum queried load at least `x`
are an actual consecutive pair. -/
theorem bracket {D x : ℝ} (zero_mem : (0 : ℝ) ∈ S) (total_mem : D ∈ S)
    (hx : 0 < x) (hxD : x ≤ D) : ∃ p : AdjacentKnots S, p.left < x ∧ x ≤ p.right := by
  let L := S.filter (fun t => t < x)
  let R := S.filter (fun t => x ≤ t)
  have hL : L.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨zero_mem,hx⟩⟩
  have hR : R.Nonempty := ⟨D, Finset.mem_filter.mpr ⟨total_mem,hxD⟩⟩
  let a := L.max' hL
  let b := R.min' hR
  have aL : a ∈ L := Finset.max'_mem L hL
  have bR : b ∈ R := Finset.min'_mem R hR
  have aS : a ∈ S := (Finset.mem_filter.mp aL).1
  have bS : b ∈ S := (Finset.mem_filter.mp bR).1
  have ax : a < x := (Finset.mem_filter.mp aL).2
  have xb : x ≤ b := (Finset.mem_filter.mp bR).2
  have ab : a < b := ax.trans_le xb
  have gap : ∀ t ∈ S, ¬(a < t ∧ t < b) := by
    intro t ht bounds
    by_cases tx : t < x
    · have ta : t ≤ a := Finset.le_max' L t (Finset.mem_filter.mpr ⟨ht,tx⟩)
      exact (not_le_of_gt bounds.1) ta
    · have bt : b ≤ t := Finset.min'_le R t (Finset.mem_filter.mpr ⟨ht,le_of_not_gt tx⟩)
      exact (not_le_of_gt bounds.2) bt
  exact ⟨⟨(⟨a,aS⟩,⟨b,bS⟩),⟨ab,gap⟩⟩,ax,xb⟩

theorem nonempty {D : ℝ} (zero_mem : (0 : ℝ) ∈ S) (total_mem : D ∈ S) (hD : 0 < D) :
    Nonempty (AdjacentKnots S) := by
  obtain ⟨p,_,_⟩ := bracket zero_mem total_mem hD le_rfl
  exact ⟨p⟩

end AdjacentKnots
end BuyAtBulkTight.Tariff
