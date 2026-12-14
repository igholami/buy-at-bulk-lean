import BuyAtBulkTight.Tariff.CloneCoordinateProgram
import BuyAtBulkTight.Tariff.CloneCounter

/-! The concrete dense input/output layout for compact transport cloning.
The arrays are placed after a caller-selected nonnegative origin.
This allows composition with already-produced layer and node coordinates.
Only the original transport matrix and one proportion per clone and commodity
are scalar inputs. The parent map is an actual finite index-bank array.
The output region starts after both scalar input arrays. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.PlacedTransport
open OAI.Optimization.LinearProgramming
open RAM RAM.Block

structure Data where
  origin : ℕ
  commodities : ℕ
  vertices : ℕ
  clones : ℕ
  parent : Fin clones → Fin vertices
  proportion : Fin commodities → Fin clones → ℚ
  flow : Fin commodities → Fin vertices → Fin vertices → ℚ

def Data.flowStart (D : Data) : ℕ := 3+D.origin+D.commodities*D.clones
def Data.outputStart (D : Data) : ℕ := D.flowStart+D.commodities*D.vertices*D.vertices
def Data.entries (D : Data) : ℕ := D.commodities*D.clones*D.clones
def Data.addressBound (D : Data) : ℕ :=
  D.outputStart+D.entries+64+D.commodities+D.vertices+D.clones
def Data.proportionAddress (D : Data) (i a : ℕ) : ℕ := 3+D.origin+i*D.clones+a
def Data.flowAddress (D : Data) (i a b : ℕ) : ℕ := D.flowStart+(i*D.vertices+a)*D.vertices+b
def Data.outputAddress (D : Data) (i a b : ℕ) : ℕ := D.outputStart+(i*D.clones+a)*D.clones+b
def Data.value (D : Data) (i : Fin D.commodities) (a b : Fin D.clones) : ℚ :=
  D.proportion i a * D.proportion i b * D.flow i (D.parent a) (D.parent b)

theorem pair_lt {i h a n : ℕ} (hi : i < h) (ha : a < n) : i*n+a < h*n := by
  calc
    i*n+a < i*n+n := Nat.add_lt_add_left ha _
    _ = (i+1)*n := by ring
    _ ≤ h*n := Nat.mul_le_mul_right n (by omega)

theorem Data.proportion_range (D : Data) (i : Fin D.commodities) (a : Fin D.clones) :
    3 ≤ D.proportionAddress i a ∧ D.proportionAddress i a < D.outputStart := by
  have inner := pair_lt i.isLt a.isLt
  dsimp [Data.proportionAddress, Data.outputStart, Data.flowStart]
  omega

theorem Data.flow_range (D : Data) (i : Fin D.commodities) (a b : Fin D.vertices) :
    3 ≤ D.flowAddress i a b ∧ D.flowAddress i a b < D.outputStart := by
  have inner := pair_lt (pair_lt i.isLt a.isLt) b.isLt
  dsimp [Data.flowAddress, Data.outputStart, Data.flowStart]
  omega

theorem Data.output_range (D : Data) (i : Fin D.commodities) (a b : Fin D.clones) :
    D.outputStart ≤ D.outputAddress i a b ∧ D.outputAddress i a b ≤ D.addressBound := by
  have inner := pair_lt (pair_lt i.isLt a.isLt) b.isLt
  dsimp [Data.outputAddress, Data.addressBound, Data.entries]
  omega

theorem Data.start_low (D : Data) : 3 ≤ D.outputStart := by
  dsimp [Data.outputStart, Data.flowStart]
  omega

theorem Data.size_bounds (D : Data) :
    D.commodities ≤ D.addressBound ∧ D.vertices ≤ D.addressBound ∧ D.clones ≤ D.addressBound ∧
      D.outputStart ≤ D.addressBound := by
  dsimp [Data.addressBound]
  omega

structure Encoding (D : Data) (B : ℕ) (m : Memory ℚ) : Prop where
  vertices : m.index 9 = D.vertices
  clones : m.index 10 = D.clones
  parent_base : m.index 11 = 64
  proportion_base : m.index 12 = 3+D.origin
  flow_base : m.index 13 = D.flowStart
  output_base : m.index 14 = D.outputStart
  commodities : m.index 15 = D.commodities
  parents : ∀ a : Fin D.clones, m.index (64+a.val) = (D.parent a).val
  proportions : ∀ i : Fin D.commodities, ∀ a : Fin D.clones,
    m.data (D.proportionAddress i a) = D.proportion i a
  flows : ∀ i : Fin D.commodities, ∀ a b : Fin D.vertices,
    m.data (D.flowAddress i a b) = D.flow i a b
  proportion_bits : ∀ i a, ratBits (D.proportion i a) ≤ B
  flow_bits : ∀ i a b, ratBits (D.flow i a b) ≤ B
  safe : Bounded (3+10*B) m
  small_indices : ∀ j : Fin 20, m.index j ≤ D.addressBound

structure Stable (D : Data) (B : ℕ) (initial s : Memory ℚ) : Prop where
  safe : Bounded (3+10*B) s
  small_indices : ∀ j : Fin 20, s.index j ≤ D.addressBound
  parameters : ∀ j, 9 ≤ j → j < 20 → s.index j = initial.index j
  parents : ∀ j, 64 ≤ j → s.index j = initial.index j
  sources : ∀ j, 3 ≤ j → j < D.outputStart → s.data j = initial.data j

theorem Encoding.stable {D : Data} {B : ℕ} {m : Memory ℚ} (e : Encoding D B m) :
    Stable D B m m := ⟨e.safe, e.small_indices, fun _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl⟩

structure Current (D : Data) (s : Memory ℚ) (i : Fin D.commodities) (a b : Fin D.clones) : Prop where
  commodity : s.index 6 = i.val
  left : s.index 7 = a.val
  right : s.index 8 = b.val

theorem Stable.parent_left {D : Data} {B : ℕ} {initial s : Memory ℚ}
    (encoding : Encoding D B initial) (stable : Stable D B initial s)
    {i : Fin D.commodities} {a b : Fin D.clones} (current : Current D s i a b) :
    CloneAddresses.parentLeft s = (D.parent a).val := by
  unfold CloneAddresses.parentLeft
  rw [stable.parameters 11 (by decide) (by decide), encoding.parent_base, current.left,
    stable.parents _ (by omega), encoding.parents]

theorem Stable.parent_right {D : Data} {B : ℕ} {initial s : Memory ℚ}
    (encoding : Encoding D B initial) (stable : Stable D B initial s)
    {i : Fin D.commodities} {a b : Fin D.clones} (current : Current D s i a b) :
    CloneAddresses.parentRight s = (D.parent b).val := by
  unfold CloneAddresses.parentRight
  rw [stable.parameters 11 (by decide) (by decide), encoding.parent_base, current.right,
    stable.parents _ (by omega), encoding.parents]

theorem Stable.addresses {D : Data} {B : ℕ} {initial s : Memory ℚ}
    (encoding : Encoding D B initial) (stable : Stable D B initial s)
    {i : Fin D.commodities} {a b : Fin D.clones} (current : Current D s i a b) :
    CloneAddresses.sourceLeft s = D.proportionAddress i a ∧
      CloneAddresses.sourceRight s = D.proportionAddress i b ∧
      CloneAddresses.sourceFlow s = D.flowAddress i (D.parent a) (D.parent b) ∧
      CloneAddresses.destination s = D.outputAddress i a b := by
  have n := (stable.parameters 9 (by decide) (by decide)).trans encoding.vertices
  have c := (stable.parameters 10 (by decide) (by decide)).trans encoding.clones
  have q := (stable.parameters 12 (by decide) (by decide)).trans encoding.proportion_base
  have f := (stable.parameters 13 (by decide) (by decide)).trans encoding.flow_base
  have o := (stable.parameters 14 (by decide) (by decide)).trans encoding.output_base
  simp only [CloneAddresses.sourceLeft, CloneAddresses.sourceRight, CloneAddresses.sourceFlow,
    CloneAddresses.destination, n, c, q, f, o, current.commodity, current.left, current.right,
    stable.parent_left encoding current, stable.parent_right encoding current,
    Data.proportionAddress, Data.flowAddress, Data.outputAddress, and_self]

theorem Stable.input {D : Data} {B : ℕ} {initial s : Memory ℚ}
    (encoding : Encoding D B initial) (stable : Stable D B initial s)
    {i : Fin D.commodities} {a b : Fin D.clones} (current : Current D s i a b) :
    CloneCoordinate.Input B D.addressBound s := by
  obtain ⟨left, right, flow, output⟩ := stable.addresses encoding current
  have source_read (j : ℕ) (range : 3 ≤ j ∧ j < D.outputStart) : s.data j = initial.data j :=
    stable.sources j range.1 range.2
  refine ⟨stable.safe, ?_, stable.small_indices, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stable.parameters 11 (by decide) (by decide), encoding.parent_base]
  · rw [stable.parent_left encoding current]
    exact (D.parent a).isLt.le.trans D.size_bounds.2.1
  · rw [stable.parent_right encoding current]
    exact (D.parent b).isLt.le.trans D.size_bounds.2.1
  · rw [left]
    exact ⟨(D.proportion_range i a).1, (D.proportion_range i a).2.le.trans D.size_bounds.2.2.2⟩
  · rw [right]
    exact ⟨(D.proportion_range i b).1, (D.proportion_range i b).2.le.trans D.size_bounds.2.2.2⟩
  · rw [flow]
    exact ⟨(D.flow_range i (D.parent a) (D.parent b)).1,
      (D.flow_range i (D.parent a) (D.parent b)).2.le.trans D.size_bounds.2.2.2⟩
  · rw [output]
    exact ⟨D.start_low.trans (D.output_range i a b).1, (D.output_range i a b).2⟩
  · rw [left, source_read _ (D.proportion_range i a), encoding.proportions]
    exact encoding.proportion_bits i a
  · rw [right, source_read _ (D.proportion_range i b), encoding.proportions]
    exact encoding.proportion_bits i b
  · rw [flow, source_read _ (D.flow_range i (D.parent a) (D.parent b)), encoding.flows]
    exact encoding.flow_bits i (D.parent a) (D.parent b)

theorem Stable.value {D : Data} {B : ℕ} {initial s : Memory ℚ}
    (encoding : Encoding D B initial) (stable : Stable D B initial s)
    {i : Fin D.commodities} {a b : Fin D.clones} (current : Current D s i a b) :
    CloneCoordinate.value s = D.value i a b := by
  obtain ⟨left, right, flow, _⟩ := stable.addresses encoding current
  unfold CloneCoordinate.value Data.value
  rw [left, right, flow,
    stable.sources _ (D.proportion_range i a).1 (D.proportion_range i a).2,
    stable.sources _ (D.proportion_range i b).1 (D.proportion_range i b).2,
    stable.sources _ (D.flow_range i (D.parent a) (D.parent b)).1
      (D.flow_range i (D.parent a) (D.parent b)).2,
    encoding.proportions, encoding.proportions, encoding.flows]

end BuyAtBulkTight.Tariff.RationalMachine.PlacedTransport
