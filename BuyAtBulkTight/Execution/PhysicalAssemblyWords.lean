import BuyAtBulkTight.Execution.ActualPhysicalAssembly
import Mathlib.Data.Nat.Log

/-!
# Complete array storage and logarithmic word width of physical construction

The input layout counts the original retained source, every descriptor and endpoint
array, both physical label/parent buffers, saved branch starts and center roots,
and both final-edge buffers. All retained tails are included. The address magnitude
and maximum original label remain explicit in the width; no bound on an arbitrary
supplied address or label is silently assumed.
-/

namespace BuyAtBulkTight.Execution.PhysicalForest

open BuyAtBulkTight.Execution.CompactIntervals

variable {C E : Type}

structure AssemblyInput.Shape (input : AssemblyInput C E) : Prop where
  privateLabels : input.oldPrivateLabels.length = privateVertexCount input.centers
  privateParents : input.oldPrivateParents.length = privateVertexCount input.centers
  starts : input.oldStarts.length = (forestSlots input.centers).length
  roots : input.oldRoots.length = input.centers.length
  middleLabels : input.oldMiddleLabels.length = middleVertexCount input.middles
  middleParents : input.oldMiddleParents.length = middleVertexCount input.middles
  leftEnds : input.oldLeftEnds.length = input.middles.length
  rightEnds : input.oldRightEnds.length = input.middles.length

def assemblySegments (input : AssemblyInput C E) : List (List Nat) :=
  [input.source, input.centers.map CenterPlan.label, input.centers.map (fun p => p.branches.length),
    lows (forestSlots input.centers), highs (forestSlots input.centers), directions (forestSlots input.centers),
    input.middles.map (fun p => p.intervals.length), input.middles.map MiddlePlan.left, input.middles.map MiddlePlan.right,
    lows (middleSlots input.middles), highs (middleSlots input.middles), directions (middleSlots input.middles),
    input.oldPrivateLabels ++ input.oldMiddleLabels, input.oldPrivateParents ++ input.oldMiddleParents,
    input.oldStarts, input.oldRoots, input.oldLeftEnds, input.oldRightEnds]

def assemblyCellCount (input : AssemblyInput C E) : Nat :=
  input.source.length + 3 * input.centers.length + 4 * (forestSlots input.centers).length +
    5 * input.middles.length + 3 * (middleSlots input.middles).length +
    2 * (privateVertexCount input.centers + middleVertexCount input.middles)

theorem assemblySegments_length (input : AssemblyInput C E) (hshape : input.Shape) :
    (assemblySegments input).flatten.length = assemblyCellCount input := by
  simp only [assemblySegments, List.flatten_cons, List.flatten_nil, List.length_append,
    List.length_nil, List.length_map, lows, highs, directions,
    hshape.privateLabels, hshape.privateParents, hshape.starts, hshape.roots,
    hshape.middleLabels, hshape.middleParents, hshape.leftEnds, hshape.rightEnds, assemblyCellCount]
  omega

theorem middleSlots_length_le_three (plans : List (MiddlePlan E))
    (hpieces : ∀ p ∈ plans, p.intervals.length ≤ 3) : (middleSlots plans).length ≤ 3 * plans.length := by
  induction plans with
  | nil => simp
  | cons p ps ih =>
    have hp := hpieces p (by simp)
    have ht := ih (fun q hq => hpieces q (by simp [hq]))
    simp only [middleSlots_cons, List.length_append, List.length_cons]
    omega

def constructionWordSize (input : AssemblyInput C E) (address maximum : Nat) : Nat :=
  Nat.log 2 (address + assemblyCellCount input + maximum + 8) + 1

theorem construction_word_capacity (input : AssemblyInput C E) (address maximum : Nat) :
    address + assemblyCellCount input + maximum + 8 < 2 ^ constructionWordSize input address maximum :=
  Nat.lt_pow_succ_log_self (by decide) _

theorem construction_word_room (input : AssemblyInput C E) (address maximum : Nat) :
    let w := constructionWordSize input address maximum
    (∀ a ≤ address, a + privateVertexCount input.centers + middleVertexCount input.middles < 2 ^ w) ∧
      (∀ a ≤ address, a + input.centers.length < 2 ^ w) ∧
      (∀ a ≤ address, a + (forestSlots input.centers).length < 2 ^ w) ∧
      (∀ a ≤ address, a + input.middles.length < 2 ^ w) ∧
      (∀ a ≤ address, a + (middleSlots input.middles).length < 2 ^ w) ∧
      (∀ a ≤ address, a + input.source.length < 2 ^ w) ∧ maximum < 2 ^ w ∧ 2 < 2 ^ w := by
  have hh := construction_word_capacity input address maximum
  unfold assemblyCellCount at hh
  dsimp only
  exact ⟨by intro a ha; omega, by intro a ha; omega, by intro a ha; omega,
    by intro a ha; omega, by intro a ha; omega, by intro a ha; omega, by omega, by omega⟩

end BuyAtBulkTight.Execution.PhysicalForest

noncomputable section
namespace BuyAtBulkTight.Execution.CenterPrefix

open BuyAtBulkTight.Rounding BuyAtBulkTight.Spanner
open BuyAtBulkTight.Execution.CompactIntervals BuyAtBulkTight.Execution.PhysicalForest

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h : Nat} {P : Fin h → Type} {ρ : ℝ}
    (lp : FinitePathLP G (Fin h) P) (ret : ∀ i, RetainedRequest lp ρ i) (base : ℝ) (J : Nat)
    (bought : Finset V) (covered : CoversScans lp ret base J bought)
    (hbase : 0 ≤ base) (htop : ∀ i, lp.pathBuying i (ret i).chosen ≤ buyingLevel base J)

theorem actualAssemblyInput_cells_le
    (recipes : ∀ e, PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (hsimple : MergeForest.SelectedSimple
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).pointLinks selected)
    (encode : V → Nat)
    (left right : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link → Nat)
    (buffers : AssemblyInput (ChosenCenter lp ret base J)
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link) :
    assemblyCellCount (actualAssemblyInput lp ret base J bought covered hbase htop recipes selected encode left right buffers) ≤
      originalInputSize lp + 22 * J * originalInputSize lp + 192 * J ^ 2 * originalInputSize lp := by
  have hs := retainedSegments_size_le_original lp ret encode
  have hc := (center_count_le_prefix_slots lp ret base J).trans (center_prefix_slots_le_original lp ret base J)
  have hl := center_prefix_slots_le_original lp ret base J
  have hp := fullCenterPlans_vertices_le lp ret base J encode
  have hm := actualMiddlePlans_vertices_le lp ret base J bought covered hbase htop recipes selected hsimple encode left right
  have he := middleVertexCount_ge_length _
    (actualMiddlePlans_positive lp ret base J bought covered hbase htop recipes selected hsimple encode left right)
  have hd := middleSlots_length_le_three _
    (actualMiddlePlans_pieces lp ret base J bought covered hbase htop recipes selected encode left right)
  dsimp only [assemblyCellCount, actualAssemblyInput]
  rw [fullCenterPlans_length, fullCenterPlans_slots_length]
  nlinarith

theorem actualAssemblyInput_wordSize_le
    (recipes : ∀ e, PrefixLinkRecipe lp ret base J bought covered hbase htop e)
    (selected : Finset (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link)
    (hsimple : MergeForest.SelectedSimple
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).pointLinks selected)
    (encode : V → Nat)
    (left right : (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link → Nat)
    (buffers : AssemblyInput (ChosenCenter lp ret base J)
      (generatedPrefixTreeFamily lp ret base J bought covered hbase htop).Link) (address maximum : Nat) :
    constructionWordSize (actualAssemblyInput lp ret base J bought covered hbase htop recipes selected encode left right buffers)
        address maximum ≤
      Nat.log 2 (address + (originalInputSize lp + 22 * J * originalInputSize lp +
        192 * J ^ 2 * originalInputSize lp) + maximum + 8) + 1 := by
  have hc := actualAssemblyInput_cells_le lp ret base J bought covered hbase htop recipes selected hsimple encode left right buffers
  unfold constructionWordSize
  exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1

end BuyAtBulkTight.Execution.CenterPrefix
