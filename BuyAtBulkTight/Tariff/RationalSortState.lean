import BuyAtBulkTight.Tariff.RationalMaxPrefix

/-! The semantic invariant of the actual repeated-maximum sort. Each chosen
index is removed once from the remaining input; ties preserve multiplicities.
The invariant relates the stored output prefix to the entire original input. -/

set_option autoImplicit false
namespace BuyAtBulkTight.Tariff.RationalMachine.MaxScan

theorem available_complete {h : ℕ} (used : Fin h → Bool) :
    available used h = (List.finRange h).filter (fun i => !used i) := by
  unfold available
  rw [List.take_of_length_le (by simp only [List.length_finRange]; rfl)]

theorem available_nodup {h : ℕ} (used : Fin h → Bool) : (available used h).Nodup := by
  rw [available_complete]
  exact (List.nodup_finRange h).filter _

theorem available_mark {h : ℕ} (used : Fin h → Bool) (chosen : Fin h) :
    available (Function.update used chosen true) h = (available used h).erase chosen := by
  rw [(available_nodup used).erase_eq_filter, available_complete, available_complete,
    List.filter_filter]
  congr 1
  funext i
  by_cases same : i = chosen
  · subst i
    simp
  · simp [Function.update_of_ne same, same]

structure SortState {h : ℕ} (z : Fin h → ℚ) where
  used : Fin h → Bool
  output : List ℚ
  length : output.length + (available used h).length = h
  permutation : (output ++ (available used h).map z).Perm (List.ofFn z)
  sorted : output.Pairwise (fun a b => b ≤ a)
  separated : ∀ a ∈ output, ∀ i ∈ available used h, z i ≤ a

def SortState.initial {h : ℕ} (z : Fin h → ℚ) : SortState z where
  used := fun _ => false
  output := []
  length := by simp [available_complete]
  permutation := by simp only [available_complete, Bool.not_false, List.filter_true,
    List.nil_append, ← List.ofFn_eq_map]; exact List.Perm.refl _
  sorted := List.Pairwise.nil
  separated := by simp

def SortState.advance {h : ℕ} {z : Fin h → ℚ} (s : SortState z) (best : Fin h)
    (chosen : best ∈ selected z s.used h) : SortState z where
  used := Function.update s.used best true
  output := s.output ++ [z best]
  length := by
    rw [available_mark, List.length_append, List.length_singleton]
    have member := List.argmax_mem chosen
    have erase := List.length_erase_add_one member
    have old := s.length
    omega
  permutation := by
    rw [available_mark, List.append_assoc]
    have member := List.argmax_mem chosen
    have rearrange := (List.perm_cons_erase member).map z
    have transport : (s.output ++ ([z best] ++ ((available s.used h).erase best).map z)).Perm
        (s.output ++ (available s.used h).map z) := by
      simpa only [List.map_cons, List.singleton_append] using rearrange.symm.append_left s.output
    exact transport.trans s.permutation
  sorted := by
    apply List.pairwise_append.mpr
    refine ⟨s.sorted, List.pairwise_singleton _ _, ?_⟩
    intro a before b singleton
    have equal : b = z best := List.mem_singleton.mp singleton
    subst b
    exact s.separated a before best (List.argmax_mem chosen)
  separated := by
    intro a before i remaining
    rw [available_mark] at remaining
    have old : i ∈ available s.used h := List.mem_of_mem_erase remaining
    rcases List.mem_append.mp before with previous | singleton
    · exact s.separated a previous i old
    · have equal : a = z best := List.mem_singleton.mp singleton
      subst a
      exact List.le_of_mem_argmax old chosen

theorem SortState.advance_remaining {h : ℕ} {z : Fin h → ℚ} (s : SortState z)
    (best : Fin h) (chosen : best ∈ selected z s.used h) :
    (available (s.advance best chosen).used h).length+1 = (available s.used h).length := by
  change (available (Function.update s.used best true) h).length+1 = _
  rw [available_mark]
  exact List.length_erase_add_one (List.argmax_mem chosen)

theorem SortState.choose_exists {h : ℕ} {z : Fin h → ℚ} (s : SortState z)
    (remaining : 0 < (available s.used h).length) :
    ∃ best, selected z s.used h = some best := by
  cases choice : selected z s.used h with
  | some best => exact ⟨best, rfl⟩
  | none =>
    have empty : available s.used h = [] := List.argmax_eq_none.mp choice
    rw [empty, List.length_nil] at remaining
    omega

theorem SortState.finished {h : ℕ} {z : Fin h → ℚ} (s : SortState z)
    (done : (available s.used h).length = 0) :
    s.output = LayerSelection.orderedValues z := by
  have empty : available s.used h = [] := List.length_eq_zero_iff.mp done
  have permutation : s.output.Perm (List.ofFn z) := by
    simpa only [empty, List.map_nil, List.append_nil] using s.permutation
  rw [LayerSelection.orderedValues_eq]
  have sorted : (List.ofFn (fun j => z (rationalLayerOrder z j))).Pairwise
      (fun a b => b ≤ a) := (RationalCopies.layerOrder_antitone z).sortedGE_ofFn.pairwise
  exact (permutation.trans ((rationalLayerOrder z).ofFn_comp_perm z).symm).eq_of_pairwise'
    s.sorted sorted

end BuyAtBulkTight.Tariff.RationalMachine.MaxScan

#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.SortState.advance
#print axioms BuyAtBulkTight.Tariff.RationalMachine.MaxScan.SortState.finished
