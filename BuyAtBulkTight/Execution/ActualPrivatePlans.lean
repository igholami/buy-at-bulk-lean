import BuyAtBulkTight.Execution.GlobalInputIntervals
import BuyAtBulkTight.Execution.CenterPrivateTrees
import BuyAtBulkTight.Execution.PrivateForestMachine

/-!
# Actual complete-path branches for the private auxiliary forest

There is one oriented retained path branch per selected center/path occurrence.
Copying its complete path keeps the same `O(A J)` storage and construction bound.
Every requested removed prefix is proved to be its actual initial subchain. Extra
tails belong only to this auxiliary representation: the purchased network and
reported routes must use the saved requested intervals, as expressed by the prefix
identity below and the subsequent physical-path theorem.
-/

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open BuyAtBulkTight.Rounding BuyAtBulkTight.Execution.CompactIntervals
open BuyAtBulkTight.Execution.PhysicalForest
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : Nat} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i) (base : ℝ) (J : Nat)

def fullCenterInterval (b : CenterPath lp ret base J) :
    InputInterval lp ret (chosenRow lp ret base J b.1).1.val :=
  InputInterval.prefix b.2 (chosenRow lp ret base J b.1).2
    (lp.path (chosenRow lp ret base J b.1).1.val b.2.val).val.support.length le_rfl

def fullCenterDescriptor (encode : V → Nat) (b : CenterPath lp ret base J) : Interval :=
  (fullCenterInterval lp ret base J b).global encode

theorem fullCenterDescriptor_valid (encode : V → Nat) (b : CenterPath lp ret base J) :
    (fullCenterDescriptor lp ret base J encode b).Valid (retainedSegments lp ret encode).flatten :=
  (fullCenterInterval lp ret base J b).global_valid encode

theorem fullCenterDescriptor_view (encode : V → Nat) (b : CenterPath lp ret base J) :
    view (retainedSegments lp ret encode).flatten (fullCenterDescriptor lp ret base J encode b) =
      (centerPathLabels lp ret base J b).map encode := by
  rw [fullCenterDescriptor, InputInterval.view_global]
  dsimp only [fullCenterInterval]
  rw [InputInterval.view_prefix]
  unfold centerPathLabels
  rw [activeWalk_support_oriented]
  cases he : (chosenRow lp ret base J b.1).2 <;> simp [he]

theorem fullCenterDescriptor_length (encode : V → Nat) (b : CenterPath lp ret base J) :
    (fullCenterDescriptor lp ret base J encode b).length =
      (lp.path (chosenRow lp ret base J b.1).1.val b.2.val).val.support.length := by
  have hh := congrArg List.length (fullCenterDescriptor_view lp ret base J encode b)
  simpa only [view_length, List.length_map, centerPathLabels_length] using hh

/-- The actual saved prefix uses only this initial subchain of the complete copy. -/
theorem fullCenterDescriptor_requested (encode : V → Nat) {bought : Finset V} {j : Fin J}
    {r : ActiveRow lp ret base j.val} (a : AssignedRecipeArm lp ret base J bought j r)
    {request : CenterPath lp ret base J × Nat} (he : a.centerRequest lp ret base J = some request) :
    request.1.1 = ⟨j, a.centerIndex⟩ ∧
      (view (retainedSegments lp ret encode).flatten
        (fullCenterDescriptor lp ret base J encode request.1)).take request.2 =
          a.recipe.centerPrefix.support.map encode ∧
      0 < request.2 ∧ request.2 ≤ (fullCenterDescriptor lp ret base J encode request.1).length := by
  obtain ⟨hcenter, hprefix, hpos, hbound⟩ := a.centerRequest_spec lp ret base J he
  refine ⟨hcenter, ?_, hpos, ?_⟩
  · rw [fullCenterDescriptor_view, ← List.map_take, ← hprefix]
  · simpa only [fullCenterDescriptor_length] using hbound

def fullCenterSlots (encode : V → Nat) (c : ChosenCenter lp ret base J) : List Interval :=
  (Finset.univ : Finset ↥(ret (chosenRow lp ret base J c).1.val).paths).toList.map
    (fun p => fullCenterDescriptor lp ret base J encode ⟨c, p⟩)

@[simp] theorem fullCenterSlots_length (encode : V → Nat) (c : ChosenCenter lp ret base J) :
    (fullCenterSlots lp ret base J encode c).length =
      Fintype.card ↥(ret (chosenRow lp ret base J c).1.val).paths := by simp [fullCenterSlots]

theorem fullCenterSlots_total (encode : V → Nat) (c : ChosenCenter lp ret base J) :
    total (fullCenterSlots lp ret base J encode c) =
      ∑ p : ↥(ret (chosenRow lp ret base J c).1.val).paths,
        (lp.path (chosenRow lp ret base J c).1.val p.val).val.support.length := by
  simp only [total, fullCenterSlots, List.map_map, Function.comp_def,
    fullCenterDescriptor_length, Finset.sum_map_toList]

def fullCenterPlans (encode : V → Nat) : List (CenterPlan (ChosenCenter lp ret base J)) :=
  (Finset.univ : Finset (ChosenCenter lp ret base J)).toList.map fun c =>
    ⟨c, encode (centerRepresentative lp ret base J c), fullCenterSlots lp ret base J encode c⟩

@[simp] theorem fullCenterPlans_length (encode : V → Nat) :
    (fullCenterPlans lp ret base J encode).length = Fintype.card (ChosenCenter lp ret base J) := by
  simp [fullCenterPlans]

private theorem forest_slots_length {C : Type} (plans : List (CenterPlan C)) :
    (forestSlots plans).length = (plans.map (fun p => p.branches.length)).sum := by
  induction plans with
  | nil => rfl
  | cons p ps ih => simp [ih]

private theorem forest_slots_total {C : Type} (plans : List (CenterPlan C)) :
    total (forestSlots plans) = (plans.map (fun p => total p.branches)).sum := by
  induction plans with
  | nil => rfl
  | cons p ps ih => simp [total_append_eq, ih]

theorem fullCenterPlans_slots_length (encode : V → Nat) :
    (forestSlots (fullCenterPlans lp ret base J encode)).length = Fintype.card (CenterPath lp ret base J) := by
  rw [forest_slots_length]
  simp only [fullCenterPlans, List.map_map, Function.comp_def, fullCenterSlots_length,
    Finset.sum_map_toList, Fintype.card_sigma]

theorem fullCenterPlans_slots_total (encode : V → Nat) :
    total (forestSlots (fullCenterPlans lp ret base J encode)) =
      ∑ b : CenterPath lp ret base J,
        (lp.path (chosenRow lp ret base J b.1).1.val b.2.val).val.support.length := by
  rw [forest_slots_total]
  simp only [fullCenterPlans, List.map_map, Function.comp_def, fullCenterSlots_total,
    Finset.sum_map_toList, Fintype.sum_sigma]

theorem fullCenterPlans_valid (encode : V → Nat) :
    ∀ d ∈ forestSlots (fullCenterPlans lp ret base J encode), d.Valid (retainedSegments lp ret encode).flatten := by
  intro d hd
  obtain ⟨p, hp, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  obtain ⟨path, hpath, rfl⟩ := List.mem_map.mp hd
  exact fullCenterDescriptor_valid lp ret base J encode ⟨c, path⟩

theorem fullCenterPlans_slot_size_le (encode : V → Nat) :
    (fullCenterPlans lp ret base J encode).length +
      (forestSlots (fullCenterPlans lp ret base J encode)).length +
      total (forestSlots (fullCenterPlans lp ret base J encode)) ≤ 6 * J * originalInputSize lp := by
  rw [fullCenterPlans_length, fullCenterPlans_slots_length, fullCenterPlans_slots_total]
  exact total_private_fan_storage_le_original lp ret base J _ (fun _ => le_rfl)

theorem fullCenterPlans_vertices_le (encode : V → Nat) :
    privateVertexCount (fullCenterPlans lp ret base J encode) ≤ 4 * J * originalInputSize lp := by
  rw [privateVertexCount_eq, fullCenterPlans_length, fullCenterPlans_slots_total]
  have hc := (center_count_le_prefix_slots lp ret base J).trans (center_prefix_slots_le_original lp ret base J)
  have hl := center_prefix_storage_le_original lp ret base J
  nlinarith

def actualPrivateInput (encode : V → Nat) (oldLabels oldParents oldStarts oldRoots : List Nat) :
    ForestInput (ChosenCenter lp ret base J) where
  source := (retainedSegments lp ret encode).flatten
  plans := fullCenterPlans lp ret base J encode
  oldLabels := oldLabels
  oldParents := oldParents
  oldStarts := oldStarts
  oldRoots := oldRoots

theorem actualPrivateInput_cost_le (encode : V → Nat) (oldLabels oldParents oldStarts oldRoots : List Nat) :
    forestCost (actualPrivateInput lp ret base J encode oldLabels oldParents oldStarts oldRoots) ≤
      2400 * J * originalInputSize lp + 100 := by
  have hc := forestCost_le_slot_size (actualPrivateInput lp ret base J encode oldLabels oldParents oldStarts oldRoots)
  have hs := fullCenterPlans_slot_size_le lp ret base J encode
  dsimp only [actualPrivateInput] at hc ⊢
  nlinarith

end BuyAtBulkTight.Execution.CenterPrefix
