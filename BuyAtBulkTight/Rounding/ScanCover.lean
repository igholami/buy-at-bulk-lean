import BuyAtBulkTight.Packing.CenterSelection
import BuyAtBulkTight.Covering.CommonCover
import Mathlib.Data.Fintype.Sigma

/-!
# One common cover for all completed center scans

Saved overlaps are indexed by their positions in their respective scan
lists.  Equal sets from different rows remain different covering rows.
-/

noncomputable section
namespace BuyAtBulkTight.Rounding

open BuyAtBulkTight.Packing BuyAtBulkTight.Covering
open scoped BigOperators

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    {R : L → Type*}

def SavedRow (marked : (j : L) → R j → Finset V) (opening : V → ℝ)
    (δ : ℝ) (rows : (j : L) → List (R j)) : Type _ :=
  (j : L) × Fin (savedOverlaps (marked j) opening δ (rows j) ∅).length

instance savedRowFintype (marked : (j : L) → R j → Finset V) (opening : V → ℝ)
    (δ : ℝ) (rows : (j : L) → List (R j)) :
    Fintype (SavedRow marked opening δ rows) := inferInstanceAs
      (Fintype ((j : L) × Fin (savedOverlaps (marked j) opening δ (rows j) ∅).length))

def savedSet (marked : (j : L) → R j → Finset V) (opening : V → ℝ)
    (δ : ℝ) (rows : (j : L) → List (R j))
    (q : SavedRow marked opening δ rows) : Finset V :=
  (savedOverlaps (marked q.1) opening δ (rows q.1) ∅)[q.2].2

omit [Fintype V] in
theorem savedRow_card_le (marked : (j : L) → R j → Finset V) (opening : V → ℝ)
    (δ : ℝ) (rows : (j : L) → List (R j)) :
    Fintype.card (SavedRow marked opening δ rows) ≤ ∑ j, (rows j).length := by
  change Fintype.card ((j : L) × Fin (savedOverlaps (marked j) opening δ (rows j) ∅).length) ≤ _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_le_sum (fun j _ => savedOverlaps_length_le (marked j) opening δ (rows j) ∅)

omit [Fintype V] [Fintype L] in
theorem savedSet_mass (marked : (j : L) → R j → Finset V) (opening : V → ℝ)
    (δ : ℝ) (rows : (j : L) → List (R j))
    (q : SavedRow marked opening δ rows) : δ ≤ ∑ v ∈ savedSet marked opening δ rows q, opening v := by
  exact savedOverlap_mass (marked q.1) opening δ (rows q.1) ∅ (List.getElem_mem q.2.isLt)

/-- A single execution of weighted greedy cover covers all levels.  Its
price bound uses the actual total number of original rows. -/
theorem exists_cover_for_scans (marked : (j : L) → R j → Finset V)
    (buying opening : V → ℝ) (rows : (j : L) → List (R j))
    (hb : ∀ v, 0 ≤ buying v) (hx : ∀ v, 0 ≤ opening v)
    (B ρ : ℝ) (hB : 0 < B) (hρ : 0 < ρ) (h H J : ℕ)
    (hh : 0 < h) (hJ : 0 < J) (hJH : 2 * J + 1 ≤ H)
    (hpower : (2 * h : ℝ) ≤ (2 : ℝ) ^ H)
    (hrows : ∑ j, (rows j).length ≤ 2 * h * J) :
    ∃ bought : Finset V,
      (∀ j q, q ∈ savedOverlaps (marked j) opening (ρ / 21) (rows j) ∅ →
        ∃ v ∈ bought, v ∈ q.2) ∧
      (∑ v ∈ bought, buying v) ≤ ((H : ℝ) - 1) * B / (2 * ρ) + (21 / ρ) *
        ∑ v, buying v * opening v * min (1 + (7 / 8 : ℝ) * H)
          (logPlus (buying v / (B / (2 * ρ * h)))) := by
  classical
  let A := savedSet marked opening (ρ / 21) rows
  let U : Finset (SavedRow marked opening (ρ / 21) rows) := Finset.univ
  have hcount : U.card ≤ 2 * h * J := by
    exact (savedRow_card_le marked opening (ρ / 21) rows).trans hrows
  have hmass : ∀ q ∈ U, ρ / 21 ≤ ∑ v ∈ A q, opening v :=
    fun q _ => savedSet_mass marked opening (ρ / 21) rows q
  obtain ⟨bought, hcover, hcost⟩ := common_cover_purchase A U buying opening hb hx
    B ρ hB hρ h H J hh hJ hJH hpower hcount hmass
  refine ⟨bought, ?_, hcost⟩
  intro j q hq
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hq
  have hc := hcover ⟨j, k⟩ (Finset.mem_univ _)
  obtain ⟨v, hv⟩ := hc
  refine ⟨v, (Finset.mem_inter.mp hv).1, ?_⟩
  have hA : A ⟨j, k⟩ = q.2 := by
    dsimp [A, savedSet]
    rw [← hk]
    rfl
  simpa only [hA] using (Finset.mem_inter.mp hv).2

end BuyAtBulkTight.Rounding
