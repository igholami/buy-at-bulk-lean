import BuyAtBulkTight.Execution.CenterPrefixRequests
import BuyAtBulkTight.Execution.SharedPrefixCoverage

/-!
# Physical private-tree size for the actual selected centers

The branch lists enumerate precisely the retained paths of the terminal occurrence
that created each selected center. Their physical `StoredTree` node count therefore
satisfies the original-input bound, including the binary fan nodes. The companion
bound sums the verified costs of the actual maximum-table and tree-construction
program for these centers. It is a sum of local executions, not yet a machine
implementation of the global loop and source-array layout.
-/

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open BuyAtBulkTight.Rounding
open BuyAtBulkTight.Execution.PrefixBranch
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : Nat} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i) (base : ℝ) (J : Nat)

def centerSlots (start length : CenterPath lp ret base J → Nat)
    (c : ChosenCenter lp ret base J) : List (Nat × Nat) :=
  (Finset.univ : Finset ↥(ret (chosenRow lp ret base J c).1.val).paths).toList.map
    (fun p => (start ⟨c, p⟩, length ⟨c, p⟩))

@[simp] theorem centerSlots_length (start length : CenterPath lp ret base J → Nat)
    (c : ChosenCenter lp ret base J) :
    (centerSlots lp ret base J start length c).length =
      Fintype.card ↥(ret (chosenRow lp ret base J c).1.val).paths := by
  simp [centerSlots]

theorem centerSlots_size_sum (start length : CenterPath lp ret base J → Nat) :
    (∑ c, fanSize (centerSlots lp ret base J start length c)) =
      Fintype.card (ChosenCenter lp ret base J) + Fintype.card (CenterPath lp ret base J) +
        ∑ b, length b := by
  have hlength (c : ChosenCenter lp ret base J) :
      ((centerSlots lp ret base J start length c).map Prod.snd).sum =
        ∑ p : ↥(ret (chosenRow lp ret base J c).1.val).paths, length ⟨c, p⟩ := by
    simp only [centerSlots, List.map_map, Function.comp_def, Finset.sum_map_toList]
  have hcard : (∑ c : ChosenCenter lp ret base J,
      Fintype.card ↥(ret (chosenRow lp ret base J c).1.val).paths) =
        Fintype.card (CenterPath lp ret base J) := Fintype.card_sigma.symm
  have hsum := (Fintype.sum_sigma length).symm
  simp only [fanSize, centerSlots_length, hlength, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_one, hcard, hsum]

theorem centerSlots_valid (source : List Nat) (start length : CenterPath lp ret base J → Nat)
    (hvalid : ∀ b, start b + length b ≤ source.length) (c : ChosenCenter lp ret base J) :
    ∀ slot ∈ centerSlots lp ret base J start length c, slot.1 + slot.2 ≤ source.length := by
  intro slot hm
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
  exact hvalid ⟨c, p⟩

/-- This counts the actual physical trees emitted by `fanProgram`, with one
separate allocation per center and no identification of equal graph labels. -/
theorem private_tree_nodes_le_original (source : List Nat)
    (label address : ChosenCenter lp ret base J → Nat)
    (start length : CenterPath lp ret base J → Nat)
    (hvalid : ∀ b, start b + length b ≤ source.length)
    (hlen : ∀ b, length b ≤
      (lp.path (chosenRow lp ret base J b.1).1.val b.2.val).val.support.length) :
    (∑ c, (fan source (label c) (centerSlots lp ret base J start length c) (address c)).nodes) ≤
      6 * J * originalInputSize lp := by
  simp_rw [fan_nodes _ (centerSlots_valid lp ret base J source start length hvalid _) _]
  rw [centerSlots_size_sum]
  exact total_private_fan_storage_le_original lp ret base J length hlen

def centerLimits (c : ChosenCenter lp ret base J) : List Nat :=
  (Finset.univ : Finset ↥(ret (chosenRow lp ret base J c).1.val).paths).toList.map
    (fun p => (lp.path (chosenRow lp ret base J c).1.val p.val).val.support.length)

@[simp] theorem centerLimits_length (c : ChosenCenter lp ret base J) :
    (centerLimits lp ret base J c).length =
      Fintype.card ↥(ret (chosenRow lp ret base J c).1.val).paths := by
  simp [centerLimits]

theorem centerLimits_sum_le_original :
    (∑ c, (centerLimits lp ret base J c).sum) ≤ 2 * J * originalInputSize lp := by
  simpa only [centerLimits, Finset.sum_map_toList, Fintype.sum_sigma] using
    center_prefix_storage_le_original lp ret base J

theorem computed_private_nodes_le_original
    (inputs : ChosenCenter lp ret base J → SharedInput)
    (hwidth : ∀ c, (inputs c).starts.length = (centerLimits lp ret base J c).length)
    (hrequests : ∀ c request, request ∈ (inputs c).requests →
      request.1 < (centerLimits lp ret base J c).length ∧
        request.2 ≤ (centerLimits lp ret base J c).getD request.1 0) :
    (∑ c, fanSize (inputs c).slots) ≤ 6 * J * originalInputSize lp := by
  have hs : (∑ c, fanSize (inputs c).slots) ≤
      (∑ c : ChosenCenter lp ret base J,
        (1 + (centerLimits lp ret base J c).length + (centerLimits lp ret base J c).sum)) := by
    apply Finset.sum_le_sum
    intro c _
    simpa only [SharedInput.slots, hwidth c] using
      maximalSlots_size_le (hwidth c) (inputs c).requests (hrequests c)
  have hcard := center_prefix_slots_le_original lp ret base J
  have hcenters := (center_count_le_prefix_slots lp ret base J).trans hcard
  have hlength := centerLimits_sum_le_original lp ret base J
  have hcount : (∑ c, (centerLimits lp ret base J c).length) =
      Fintype.card (CenterPath lp ret base J) := by
    simp only [centerLimits_length, Fintype.card_sigma]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Nat.nsmul_eq_mul, Nat.mul_one, hcount] at hs
  nlinarith

/-- Sum of the concrete costs already proved for `sharedProgram`. The remaining
global caller must additionally account for its own input/output bookkeeping. -/
theorem shared_center_program_cost_sum_le
    (inputs : ChosenCenter lp ret base J → SharedInput)
    (hwidth : ∀ c, (inputs c).starts.length = (centerLimits lp ret base J c).length)
    (hrequests : ∀ c request, request ∈ (inputs c).requests →
      request.1 < (centerLimits lp ret base J c).length ∧
        request.2 ≤ (centerLimits lp ret base J c).getD request.1 0) :
    (∑ c, sharedCost (inputs c)) ≤
      1628 * J * originalInputSize lp + 100 * ∑ c, (inputs c).requests.length := by
  have hn := computed_private_nodes_le_original lp ret base J inputs hwidth hrequests
  have hb := center_prefix_slots_le_original lp ret base J
  have hc := (center_count_le_prefix_slots lp ret base J).trans hb
  have hw : (∑ c, (inputs c).starts.length) = Fintype.card (CenterPath lp ret base J) := by
    simp_rw [hwidth, centerLimits_length]
    exact Fintype.card_sigma.symm
  simp only [sharedCost, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Nat.nsmul_eq_mul]
  rw [hw]
  nlinarith

end BuyAtBulkTight.Execution.CenterPrefix
