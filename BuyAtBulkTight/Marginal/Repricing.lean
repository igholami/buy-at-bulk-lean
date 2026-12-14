import BuyAtBulkTight.Rounding.FullTheorems
import BuyAtBulkTight.Marginal.Resources

set_option autoImplicit false

/-! Actual repricing of a finite path LP. Resources may be any finite
set disjoint from the zero-cost terminal vertices. No rounding oracle
is postulated: later modules invoke the proved rounding theorem. -/
noncomputable section
namespace BuyAtBulkTight.Marginal
open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}

def nodeThroughput (lp : FinitePathLP G (Fin h) P) (i : Fin h) (v : V) : ℝ :=
  resourceLoad (lp.paths i) (lp.flow i) (fun p => (lp.path i p).val.support.toFinset) v

def fractionalTraffic (lp : FinitePathLP G (Fin h) P) (demand : Fin h → ℝ) (v : V) : ℝ :=
  ∑ i, demand i * nodeThroughput lp i v

def buyIndicator {lp : FinitePathLP G (Fin h) P} (out : IntegralOutput lp) (v : V) : ℝ :=
  if v ∈ out.bought then 1 else 0

def pathIndicator {lp : FinitePathLP G (Fin h) P} (out : IntegralOutput lp)
    (i : Fin h) (v : V) : ℝ := if v ∈ (out.path i).val.support then 1 else 0

def traffic {lp : FinitePathLP G (Fin h) P} (out : IntegralOutput lp)
    (demand : Fin h → ℝ) (v : V) : ℝ := ∑ i, demand i * pathIndicator out i v

theorem nodeThroughput_nonneg (lp : FinitePathLP G (Fin h) P) (i : Fin h) (v : V) :
    0 ≤ nodeThroughput lp i v := resourceLoad_nonneg _ _ _ (lp.flow_nonneg i) v

theorem fractionalTraffic_nonneg (lp : FinitePathLP G (Fin h) P)
    (demand : Fin h → ℝ) (hd : ∀ i, 0 ≤ demand i) (v : V) :
    0 ≤ fractionalTraffic lp demand v :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hd i) (nodeThroughput_nonneg lp i v))

theorem positive_throughput (lp : FinitePathLP G (Fin h) P) {v : V}
    (hv : v ∈ lp.positiveVertices) : ∃ i, 0 < nodeThroughput lp i v := by
  obtain ⟨i,p,hp,hpos,hmem⟩ := hv
  refine ⟨i,hpos.trans_le ?_⟩
  have hs := Finset.single_le_sum (s := lp.paths i) (f := fun q =>
    if v ∈ (lp.path i q).val.support.toFinset then lp.flow i q else 0)
    (fun q _ => by split_ifs; exact lp.flow_nonneg i q; exact le_rfl) hp
  simpa only [nodeThroughput,resourceLoad,List.mem_toFinset,if_pos hmem] using hs

theorem positive_opening (lp : FinitePathLP G (Fin h) P) {v : V}
    (hv : v ∈ lp.positiveVertices) : 0 < lp.opening v := by
  obtain ⟨i,hi⟩ := positive_throughput lp hv
  exact hi.trans_le (lp.capacity i v)

theorem positive_fractionalTraffic (lp : FinitePathLP G (Fin h) P)
    (demand : Fin h → ℝ) (hd : ∀ i, 0 < demand i) {v : V}
    (hv : v ∈ lp.positiveVertices) : 0 < fractionalTraffic lp demand v := by
  obtain ⟨i,hi⟩ := positive_throughput lp hv
  exact (mul_pos (hd i) hi).trans_le (Finset.single_le_sum
    (fun j _ => mul_nonneg (hd j).le (nodeThroughput_nonneg lp j v)) (Finset.mem_univ i))

theorem buyIndicator_nonneg {lp : FinitePathLP G (Fin h) P} (out : IntegralOutput lp) (v : V) :
    0 ≤ buyIndicator out v := by unfold buyIndicator; split_ifs <;> norm_num

theorem traffic_nonneg {lp : FinitePathLP G (Fin h) P} (out : IntegralOutput lp)
    (demand : Fin h → ℝ) (hd : ∀ i, 0 ≤ demand i) (v : V) : 0 ≤ traffic out demand v := by
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (hd i)
  unfold pathIndicator
  split_ifs <;> norm_num

def reprice (lp : FinitePathLP G (Fin h) P) (b l : V → ℝ)
    (hb : ∀ v, 0 ≤ b v) (hl : ∀ v, 0 ≤ l v)
    (bs : ∀ i, b (lp.source i) = 0) (bt : ∀ i, b (lp.target i) = 0)
    (ls : ∀ i, l (lp.source i) = 0) (lt : ∀ i, l (lp.target i) = 0) :
    FinitePathLP G (Fin h) P :=
  {lp with
    buying := b
    length := l
    buying_nonneg := hb
    length_nonneg := hl
    source_buying := bs
    target_buying := bt
    source_length := ls
    target_length := lt}

def unpriceOutput (lp : FinitePathLP G (Fin h) P) (b l : V → ℝ)
    (hb : ∀ v, 0 ≤ b v) (hl : ∀ v, 0 ≤ l v)
    (bs : ∀ i, b (lp.source i) = 0) (bt : ∀ i, b (lp.target i) = 0)
    (ls : ∀ i, l (lp.source i) = 0) (lt : ∀ i, l (lp.target i) = 0)
    (out : IntegralOutput (reprice lp b l hb hl bs bt ls lt)) : IntegralOutput lp where
  bought := out.bought
  path := out.path
  supported := out.supported

theorem buying_identity {lp : FinitePathLP G (Fin h) P} (out : IntegralOutput lp) :
    (∑ v, lp.buying v * buyIndicator out v) = out.buying := by
  classical
  simp [buyIndicator,IntegralOutput.buying]

theorem rental_identity {lp : FinitePathLP G (Fin h) P} (out : IntegralOutput lp)
    (demand : Fin h → ℝ) :
    (∑ v, lp.length v * traffic out demand v) = out.rental demand := by
  classical
  simp only [traffic, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hh : (∑ v, lp.length v * (demand i * pathIndicator out i v)) =
      demand i * ∑ v, lp.length v * pathIndicator out i v := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hh, pathCost_eq_sum]
  congr 1
  simp [pathIndicator, ← List.mem_toFinset]

theorem fractionalRental_identity (lp : FinitePathLP G (Fin h) P) (demand : Fin h → ℝ) :
    (∑ v, lp.length v * fractionalTraffic lp demand v) = fractionalRental lp demand := by
  classical
  simp only [fractionalTraffic,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hw := lp.weighted_pathCost_eq_load lp.length i
  change (∑ p ∈ lp.paths i, lp.flow i p * walkCost lp.length (lp.path i p).val) =
    ∑ v, lp.length v * nodeThroughput lp i v at hw
  change (∑ v, lp.length v * (demand i * nodeThroughput lp i v)) =
    demand i * ∑ p ∈ lp.paths i, lp.flow i p * walkCost lp.length (lp.path i p).val
  rw [hw,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem sourceSupported_zero {lp : FinitePathLP G (Fin h) P} (out : IntegralOutput lp)
    (hs : out.SourceSupported) {v : V} (hv : v ∉ lp.positiveVertices) (demand : Fin h → ℝ) :
    buyIndicator out v = 0 ∧ traffic out demand v = 0 := by
  have hb : v ∉ out.bought := fun hm => hv (hs.1 v hm)
  constructor
  · simp [buyIndicator,hb]
  · apply Finset.sum_eq_zero
    intro i _
    have hm : v ∉ (out.path i).val.support := fun hm => hb (out.supported i v hm)
    simp [pathIndicator,hm]

end BuyAtBulkTight.Marginal
