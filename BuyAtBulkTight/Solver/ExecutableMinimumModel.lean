import BuyAtBulkTight.Solver.ExecutableCostColumns

set_option autoImplicit false

/-! The deterministic strict-improvement scan used for selecting among
the saved physical candidates. Its cost fields are the exact column sums. -/

namespace BuyAtBulkTight.Solver.ExecutableMinimum

open WordRAM MinCostFlow.Scaling.Machine

structure Candidate where
  table : ℕ
  columns : List ExecutableCostColumns.Column

def Candidate.value (candidate : Candidate) : ℕ := ExecutableCostColumns.value candidate.columns

def Candidate.Stored (candidate : Candidate) (w requests resources records coefficient : ℕ) (mem : ℕ → ℕ) : Prop :=
  candidate.columns.length = resources ∧
  ExecutableCostColumns.Stored w requests candidate.table records mem 0 coefficient candidate.columns ∧
  candidate.table + requests < 2 ^ w ∧ candidate.value < 2 ^ w

/-- A strict improvement replaces the earlier candidate; ties keep it. -/
def scan (index best score : ℕ) : List Candidate → ℕ × ℕ
  | [] => (best, score)
  | candidate :: candidates =>
      if candidate.value < score then scan (index + 1) index candidate.value candidates
      else scan (index + 1) best score candidates

def selected : List Candidate → ℕ × ℕ
  | [] => (0, 0)
  | candidate :: candidates => scan 1 0 candidate.value candidates

theorem scan_score_le (index best score : ℕ) (candidates : List Candidate) :
    (scan index best score candidates).2 ≤ score := by
  induction candidates generalizing index best score with
  | nil => exact le_rfl
  | cons candidate candidates induction =>
      by_cases better : candidate.value < score
      · rw [scan, if_pos better]
        exact (induction _ _ _).trans better.le
      · rw [scan, if_neg better]
        exact induction _ _ _

theorem scan_le_member (index best score : ℕ) (candidates : List Candidate) (candidate : Candidate)
    (member : candidate ∈ candidates) : (scan index best score candidates).2 ≤ candidate.value := by
  induction candidates generalizing index best score with
  | nil => simp at member
  | cons first rest induction =>
      rcases List.mem_cons.mp member with same | tail
      · subst candidate
        by_cases better : first.value < score
        · rw [scan, if_pos better]
          exact scan_score_le _ _ _ _
        · rw [scan, if_neg better]
          exact (scan_score_le _ _ _ _).trans (Nat.le_of_not_gt better)
      · by_cases better : first.value < score
        · rw [scan, if_pos better]
          exact induction _ _ _ tail
        · rw [scan, if_neg better]
          exact induction _ _ _ tail

/-- Both returned fields come from the same original candidate. -/
theorem scan_origin (index best score : ℕ) (candidates : List Candidate) :
    ((scan index best score candidates).1 = best ∧ (scan index best score candidates).2 = score) ∨
      ∃ k, ∃ within : k < candidates.length,
        (scan index best score candidates).1 = index + k ∧
        (scan index best score candidates).2 = candidates[k].value := by
  induction candidates generalizing index best score with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons candidate candidates induction =>
      by_cases better : candidate.value < score
      · rw [scan, if_pos better]
        rcases induction (index + 1) index candidate.value with seed | ⟨k, within, position, value⟩
        · exact Or.inr ⟨0, by simp, by simpa using seed.1, seed.2⟩
        · refine Or.inr ⟨k + 1, by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using within,
            by omega, ?_⟩
          exact value
      · rw [scan, if_neg better]
        rcases induction (index + 1) best score with seed | ⟨k, within, position, value⟩
        · exact Or.inl seed
        · refine Or.inr ⟨k + 1, by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using within,
            by omega, ?_⟩
          exact value

theorem selected_lt {candidates : List Candidate} (nonempty : candidates ≠ []) :
    (selected candidates).1 < candidates.length := by
  cases candidates with
  | nil => contradiction
  | cons candidate candidates =>
      rcases scan_origin 1 0 candidate.value candidates with seed | ⟨k, within, position, _⟩
      · change (scan 1 0 candidate.value candidates).1 < candidates.length + 1
        omega
      · change (scan 1 0 candidate.value candidates).1 < candidates.length + 1
        omega

theorem selected_value {candidates : List Candidate} (nonempty : candidates ≠ []) :
    (candidates[(selected candidates).1]'(selected_lt nonempty)).value = (selected candidates).2 := by
  cases candidates with
  | nil => contradiction
  | cons candidate candidates =>
      have within : (scan 1 0 candidate.value candidates).1 < (candidate :: candidates).length :=
        selected_lt nonempty
      change ((candidate :: candidates)[(scan 1 0 candidate.value candidates).1]'within).value =
        (scan 1 0 candidate.value candidates).2
      rcases scan_origin 1 0 candidate.value candidates with seed | ⟨k, within, position, value⟩
      · simpa only [seed.1, List.getElem_cons_zero] using seed.2.symm
      · simpa only [position, Nat.add_comm 1 k, List.getElem_cons_succ] using value.symm

theorem selected_le {candidates : List Candidate} (nonempty : candidates ≠ []) (k : ℕ) (within : k < candidates.length) :
    (selected candidates).2 ≤ candidates[k].value := by
  cases candidates with
  | nil => contradiction
  | cons candidate candidates =>
      cases k with
      | zero => exact scan_score_le 1 0 candidate.value candidates
      | succ k =>
          have tailWithin : k < candidates.length := by
            simpa only [List.length_cons, Nat.succ_lt_succ_iff] using within
          exact scan_le_member 1 0 candidate.value candidates candidates[k]
            (List.getElem_mem tailWithin)

end BuyAtBulkTight.Solver.ExecutableMinimum

#print axioms BuyAtBulkTight.Solver.ExecutableMinimum.selected_value
#print axioms BuyAtBulkTight.Solver.ExecutableMinimum.selected_le
