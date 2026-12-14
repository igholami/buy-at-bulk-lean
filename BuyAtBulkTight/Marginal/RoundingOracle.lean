import BuyAtBulkTight.Marginal.Repricing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace BuyAtBulkTight.Marginal
open BuyAtBulkTight.Rounding
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}

def activeResource (lp : FinitePathLP G (Fin h) P) (R : Finset V) (v : V) : Prop :=
  v ∈ R ∧ v ∈ lp.positiveVertices

def maskedPrice (lp : FinitePathLP G (Fin h) P) (R : Finset V)
    (z : Bool × V → ℝ) (kind : Bool) (v : V) : ℝ := by
  classical
  exact if activeResource lp R v then z (kind,v) else 0

abbrev supportedOutput (lp : FinitePathLP G (Fin h) P) := {out : IntegralOutput lp // out.SourceSupported}

def maskedUsage (lp : FinitePathLP G (Fin h) P) (R : Finset V) (demand : Fin h → ℝ)
    (out : supportedOutput lp) (j : Bool × V) : ℝ := by
  classical
  exact if activeResource lp R j.2 then
    if j.1 then traffic out.1 demand j.2 else buyIndicator out.1 j.2 else 0

def positiveBenchmark (lp : FinitePathLP G (Fin h) P) (R : Finset V)
    (demand : Fin h → ℝ) (j : Bool × V) : ℝ := by
  classical
  exact if activeResource lp R j.2 then
    if j.1 then fractionalTraffic lp demand j.2 else lp.opening j.2 else 1

theorem positiveBenchmark_pos (lp : FinitePathLP G (Fin h) P) (R : Finset V)
    (demand : Fin h → ℝ) (hd : ∀ i, 0 < demand i) (j : Bool × V) :
    0 < positiveBenchmark lp R demand j := by
  classical
  unfold positiveBenchmark
  split_ifs with ha hk
  · exact positive_fractionalTraffic lp demand hd ha.2
  · exact positive_opening lp ha.2
  · exact zero_lt_one

theorem maskedPrice_nonneg (lp : FinitePathLP G (Fin h) P) (R : Finset V)
    (z : Bool × V → ℝ) (hz : ∀ j, 0 ≤ z j) (kind : Bool) (v : V) :
    0 ≤ maskedPrice lp R z kind v := by
  classical
  unfold maskedPrice
  split_ifs
  · exact hz _
  · exact le_rfl

theorem maskedPrice_off (lp : FinitePathLP G (Fin h) P) (R : Finset V)
    (z : Bool × V → ℝ) (kind : Bool) (v : V) (hv : v ∉ R) :
    maskedPrice lp R z kind v = 0 := by
  simp [maskedPrice,activeResource,hv]

def objectiveReprice (lp : FinitePathLP G (Fin h) P) (R : Finset V)
    (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R)
    (z : Bool × V → ℝ) (hz : ∀ j, 0 ≤ z j) : FinitePathLP G (Fin h) P :=
  reprice lp (maskedPrice lp R z false) (maskedPrice lp R z true)
    (maskedPrice_nonneg lp R z hz false) (maskedPrice_nonneg lp R z hz true)
    (fun i => maskedPrice_off lp R z false _ (hs i))
    (fun i => maskedPrice_off lp R z false _ (ht i))
    (fun i => maskedPrice_off lp R z true _ (hs i))
    (fun i => maskedPrice_off lp R z true _ (ht i))

def forgetObjectivePrices (lp : FinitePathLP G (Fin h) P) (R : Finset V)
    (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R)
    (z : Bool × V → ℝ) (hz : ∀ j, 0 ≤ z j)
    (out : IntegralOutput (objectiveReprice lp R hs ht z hz)) : IntegralOutput lp where
  bought := out.bought
  path := out.path
  supported := out.supported

theorem maskedUsage_nonneg (lp : FinitePathLP G (Fin h) P) (R : Finset V)
    (demand : Fin h → ℝ) (hd : ∀ i, 0 ≤ demand i) (out : supportedOutput lp)
    (j : Bool × V) : 0 ≤ maskedUsage lp R demand out j := by
  unfold maskedUsage
  split_ifs
  · exact traffic_nonneg out.1 demand hd _
  · exact buyIndicator_nonneg out.1 _
  · exact le_rfl

theorem weightedUsage_identity (lp : FinitePathLP G (Fin h) P) (R : Finset V)
    (demand : Fin h → ℝ) (z : Bool × V → ℝ) (out : supportedOutput lp) :
    (∑ j, z j * maskedUsage lp R demand out j) =
      (∑ v, maskedPrice lp R z false v * buyIndicator out.1 v) +
      ∑ v, maskedPrice lp R z true v * traffic out.1 demand v := by
  classical
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,maskedUsage,Bool.false_eq_true,
    if_false,if_true]
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro v _ <;>
    by_cases hv : activeResource lp R v <;> simp [maskedPrice,hv]

theorem repriced_budget_le (lp : FinitePathLP G (Fin h) P) (R : Finset V)
    (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R)
    (demand : Fin h → ℝ) (z : Bool × V → ℝ) (hz : ∀ j, 0 ≤ z j) :
    (objectiveReprice lp R hs ht z hz).buyingBudget +
      fractionalRental (objectiveReprice lp R hs ht z hz) demand ≤
      ∑ j, z j * positiveBenchmark lp R demand j := by
  classical
  rw [← fractionalRental_identity]
  change (∑ v, maskedPrice lp R z false v * lp.opening v) +
      (∑ v, maskedPrice lp R z true v * fractionalTraffic lp demand v) ≤ _
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,positiveBenchmark,Bool.false_eq_true,
    if_false,if_true]
  rw [add_comm (∑ v, z (true,v) * _) (∑ v, z (false,v) * _)]
  apply add_le_add <;> apply Finset.sum_le_sum <;> intro v _ <;>
    by_cases hv : activeResource lp R v <;> simp [maskedPrice,hv,hz]

def objectiveChoice (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (R : Finset V) (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R)
    (demand : Fin h → ℝ) (hd : ∀ i, 0 < demand i)
    (z : Bool × V → ℝ) (hz : ∀ j, 0 ≤ z j) :
    IntegralOutput (objectiveReprice lp R hs ht z hz) :=
  Classical.choose (supported_objective_rounding_all (objectiveReprice lp R hs ht z hz)
    hh demand (fun i => (hd i).le))

theorem objectiveChoice_spec (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (R : Finset V) (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R)
    (demand : Fin h → ℝ) (hd : ∀ i, 0 < demand i)
    (z : Bool × V → ℝ) (hz : ∀ j, 0 ≤ z j) :
    (objectiveChoice lp hh R hs ht demand hd z hz).SourceSupported ∧
      (objectiveChoice lp hh R hs ht demand hd z hz).objective demand ≤
        (342/5:ℝ)*roundingHeight h*((objectiveReprice lp R hs ht z hz).buyingBudget+
          fractionalRental (objectiveReprice lp R hs ht z hz) demand) := by
  have hc := Classical.choose_spec (supported_objective_rounding_all
    (objectiveReprice lp R hs ht z hz) hh demand (fun i => (hd i).le))
  exact ⟨hc.1,hc.2.1⟩

def actualObjectiveOracle (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (R : Finset V) (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R)
    (demand : Fin h → ℝ) (hd : ∀ i, 0 < demand i) :
    ResourceOracle (maskedUsage lp R demand) (positiveBenchmark lp R demand)
      ((342/5:ℝ)*roundingHeight h) where
  choose z hz := ⟨forgetObjectivePrices lp R hs ht z hz
    (objectiveChoice lp hh R hs ht demand hd z hz),
    (objectiveChoice_spec lp hh R hs ht demand hd z hz).1⟩
  nonnegative z hz j := maskedUsage_nonneg lp R demand (fun i => (hd i).le) _ j
  objective z hz := by
    let out := objectiveChoice lp hh R hs ht demand hd z hz
    have hc := (objectiveChoice_spec lp hh R hs ht demand hd z hz).2
    erw [weightedUsage_identity]
    change (∑ v, (objectiveReprice lp R hs ht z hz).buying v * buyIndicator out v) +
      (∑ v, (objectiveReprice lp R hs ht z hz).length v * traffic out demand v) ≤ _
    rw [buying_identity,rental_identity]
    exact hc.trans (mul_le_mul_of_nonneg_left (repriced_budget_le lp R hs ht demand z hz)
      (by positivity))

#print axioms actualObjectiveOracle
end BuyAtBulkTight.Marginal
