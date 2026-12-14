import BuyAtBulkTight.Solver.SequentialSplitCosts
import BuyAtBulkTight.Solver.SequentialPriceMask

set_option autoImplicit false

/-! Complete graph-path instances of the sequential resource model. The
distance is the actual minimum over all simple paths. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential
open scoped BigOperators
variable {V : Type} [Fintype V]
local instance graphModelDecEq : DecidableEq V := Classical.decEq _
local instance graphModelDecRel (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

def graphPathCost (G : SimpleGraph V) {s t : V} (cost : V → ℝ) (p : G.Path s t) : ℝ :=
  ∑ v ∈ p.val.support.toFinset, cost v

def graphDistance (G : SimpleGraph V) (s t : V) [Nonempty (G.Path s t)]
    (cost : V → ℝ) : ℝ :=
  (Finset.univ : Finset (G.Path s t)).inf' Finset.univ_nonempty (graphPathCost G cost)

theorem graphDistance_le_path (G : SimpleGraph V) (s t : V) [Nonempty (G.Path s t)]
    (cost : V → ℝ) (p : G.Path s t) :
    graphDistance G s t cost ≤ graphPathCost G cost p :=
  Finset.inf'_le _ (Finset.mem_univ p)

theorem graphDistance_attained (G : SimpleGraph V) (s t : V) [Nonempty (G.Path s t)]
    (cost : V → ℝ) : ∃ p : G.Path s t, graphDistance G s t cost = graphPathCost G cost p := by
  obtain ⟨p, hp, minimal⟩ := Finset.exists_min_image
    (Finset.univ : Finset (G.Path s t)) (graphPathCost G cost) Finset.univ_nonempty
  refine ⟨p, le_antisymm (graphDistance_le_path G s t cost p) ?_⟩
  apply Finset.le_inf'
  intro q hq
  exact minimal q hq

theorem mean_graphPathCost (G : SimpleGraph V) {s t : V} (cost : V → ℝ)
    (f : UnitFlow (G.Path s t)) :
    (∑ p, f.mass p * graphPathCost G cost p) = ∑ v, cost v * f.nodeLoad G v := by
  simp only [graphPathCost, Finset.mul_sum]
  calc
    _ = ∑ p, ∑ v, if v ∈ p.val.support then f.mass p * cost v else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [f.nodeLoad_eq G v, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> simp [mul_comm]

theorem graphDistance_le_flow (G : SimpleGraph V) (s t : V) [Nonempty (G.Path s t)]
    (cost : V → ℝ) (f : UnitFlow (G.Path s t)) :
    graphDistance G s t cost ≤ ∑ v, cost v * f.nodeLoad G v := by
  rw [← mean_graphPathCost G cost f]
  calc
    _ = ∑ p, f.mass p * graphDistance G s t cost := by
      rw [← Finset.sum_mul, f.unit, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_left (graphDistance_le_path G s t cost p) (f.nonneg p)

variable {h : ℕ}

/-- All simple paths of each commodity graph, with node resources. Different
commodity graphs allow the forbidden-resource deletions used by the solver. -/
def graphResourceSystem (graphs : Fin h → SimpleGraph V) (source target : Fin h → V)
    (buying : V → ℤ) (rental : Fin h → V → ℤ)
    (hb : ∀ v, 0 ≤ buying v) (hr : ∀ i v, 0 ≤ rental i v) :
    ResourceSystem V h (fun i => (graphs i).Path (source i) (target i)) where
  uses i p := p.val.support.toFinset
  buying v := (buying v : ℝ)
  rental i v := (rental i v : ℝ)
  buying_nonneg v := by exact_mod_cast hb v
  rental_nonneg i v := by exact_mod_cast hr i v

variable (graphs : Fin h → SimpleGraph V) (source target : Fin h → V)
  (buying : V → ℤ) (rental : Fin h → V → ℤ)
  (hb : ∀ v, 0 ≤ buying v) (hr : ∀ i v, 0 ≤ rental i v)

@[simp] theorem graphResourceSystem_load (i : Fin h)
    (f : UnitFlow ((graphs i).Path (source i) (target i))) (v : V) :
    (graphResourceSystem graphs source target buying rental hb hr).load i f v =
      f.nodeLoad (graphs i) v := by
  rw [f.nodeLoad_eq]
  simp only [ResourceSystem.load, graphResourceSystem, List.mem_toFinset]

@[simp] theorem graphResourceSystem_pathCost (i : Fin h) (price : V → ℝ)
    (p : (graphs i).Path (source i) (target i)) :
    (graphResourceSystem graphs source target buying rental hb hr).pathCost i price p =
      graphPathCost (graphs i) (fun v => (rental i v : ℝ) + price v) p := rfl

@[simp] theorem graphResourceSystem_excessCost (i : Fin h) (x : V → ℝ)
    (f : UnitFlow ((graphs i).Path (source i) (target i))) :
    (graphResourceSystem graphs source target buying rental hb hr).excessCost i x f =
      graphExcessCost (graphs i) buying (rental i) x f := by
  unfold ResourceSystem.excessCost graphExcessCost
  simp only [graphResourceSystem_load]
  rfl

variable [∀ i, Nonempty ((graphs i).Path (source i) (target i))]

@[simp] theorem graphResourceSystem_distance (i : Fin h) (price : V → ℝ) :
    (graphResourceSystem graphs source target buying rental hb hr).distance i price =
      graphDistance (graphs i) (source i) (target i)
        (fun v => (rental i v : ℝ) + price v) := rfl

/-- Interface adapter only: an established graph excess identity produces the
same response used by the sequential sweeps, with saturated prices masked. -/
def responseFromGraphIdentity (i : Fin h) (x : V → ℝ)
    (f : UnitFlow ((graphs i).Path (source i) (target i))) (price : V → ℝ)
    (hp0 : ∀ v, 0 ≤ price v) (hpb : ∀ v, price v ≤ (buying v : ℝ))
    (identity : graphExcessCost (graphs i) buying (rental i) x f =
      graphDistance (graphs i) (source i) (target i)
        (fun v => (rental i v : ℝ) + price v) - ∑ v, price v * x v) :
    (graphResourceSystem graphs source target buying rental hb hr).ExcessResponse i x :=
  (graphResourceSystem graphs source target buying rental hb hr).responseFromIdentity
    i x f price hp0 hpb (by simpa only [graphResourceSystem_excessCost,
      graphResourceSystem_distance] using identity)

/-- The same complete path inventory with arbitrary nonnegative real costs.
This is the bridge used before and after the integer coefficient scaling. -/
def nodeResourceSystem (graphs : Fin h → SimpleGraph V) (source target : Fin h → V)
    (buyingReal : V → ℝ) (rentalReal : Fin h → V → ℝ)
    (hbReal : ∀ v, 0 ≤ buyingReal v) (hrReal : ∀ i v, 0 ≤ rentalReal i v) :
    ResourceSystem V h (fun i => (graphs i).Path (source i) (target i)) where
  uses i p := p.val.support.toFinset
  buying := buyingReal
  rental := rentalReal
  buying_nonneg := hbReal
  rental_nonneg := hrReal

omit [∀ i, Nonempty ((graphs i).Path (source i) (target i))] in
theorem graphResourceSystem_eq_nodeResourceSystem :
    graphResourceSystem graphs source target buying rental hb hr =
      nodeResourceSystem graphs source target (fun v => (buying v : ℝ))
        (fun i v => (rental i v : ℝ))
        (fun v => by exact_mod_cast hb v) (fun i v => by exact_mod_cast hr i v) := rfl

variable (buyingReal : V → ℝ) (rentalReal : Fin h → V → ℝ)
  (hbReal : ∀ v, 0 ≤ buyingReal v) (hrReal : ∀ i v, 0 ≤ rentalReal i v)

omit [∀ i, Nonempty ((graphs i).Path (source i) (target i))] in
@[simp] theorem nodeResourceSystem_load (i : Fin h)
    (f : UnitFlow ((graphs i).Path (source i) (target i))) (v : V) :
    (nodeResourceSystem graphs source target buyingReal rentalReal hbReal hrReal).load i f v =
      f.nodeLoad (graphs i) v := by
  rw [f.nodeLoad_eq]
  simp only [ResourceSystem.load, nodeResourceSystem, List.mem_toFinset]

omit [∀ i, Nonempty ((graphs i).Path (source i) (target i))] in
@[simp] theorem nodeResourceSystem_pathCost (i : Fin h) (price : V → ℝ)
    (p : (graphs i).Path (source i) (target i)) :
    (nodeResourceSystem graphs source target buyingReal rentalReal hbReal hrReal).pathCost i price p =
      graphPathCost (graphs i) (fun v => rentalReal i v + price v) p := rfl

@[simp] theorem nodeResourceSystem_distance (i : Fin h) (price : V → ℝ) :
    (nodeResourceSystem graphs source target buyingReal rentalReal hbReal hrReal).distance i price =
      graphDistance (graphs i) (source i) (target i)
        (fun v => rentalReal i v + price v) := rfl

omit [∀ i, Nonempty ((graphs i).Path (source i) (target i))] in
@[simp] theorem nodeResourceSystem_excessCost (i : Fin h) (x : V → ℝ)
    (f : UnitFlow ((graphs i).Path (source i) (target i))) :
    (nodeResourceSystem graphs source target buyingReal rentalReal hbReal hrReal).excessCost i x f =
      ∑ v, (rentalReal i v * f.nodeLoad (graphs i) v +
        buyingReal v * max (f.nodeLoad (graphs i) v - x v) 0) := by
  unfold ResourceSystem.excessCost
  simp only [nodeResourceSystem_load]
  rfl

end BuyAtBulkTight.Solver.Sequential
