import BuyAtBulkTight.Marginal.RoutingLists

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace BuyAtBulkTight.Marginal
open BuyAtBulkTight.Rounding
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}

def buyPrice (lp : FinitePathLP G (Fin h) P) (R : Finset V) (z : V → ℝ) (v : V) : ℝ := by
  classical
  exact if activeResource lp R v then z v else 0

def buyBenchmark (lp : FinitePathLP G (Fin h) P) (R : Finset V) (v : V) : ℝ := by
  classical
  exact if activeResource lp R v then lp.opening v else 1

abbrev lengthOutput (lp : FinitePathLP G (Fin h) P) :=
  {out : IntegralOutput lp // out.SourceSupported ∧
    ∀ i, walkCost lp.length (out.path i).val ≤
      (603/5:ℝ)*roundingHeight h*lp.fractionalLength i}

def buyUsage (lp : FinitePathLP G (Fin h) P) (R : Finset V) (out : lengthOutput lp) (v : V) : ℝ := by
  classical
  exact if activeResource lp R v then buyIndicator out.1 v else 0

theorem buyBenchmark_pos (lp : FinitePathLP G (Fin h) P) (R : Finset V) (v : V) :
    0 < buyBenchmark lp R v := by
  unfold buyBenchmark
  split_ifs with ha
  · exact positive_opening lp ha.2
  · exact zero_lt_one

theorem buyPrice_nonneg (lp : FinitePathLP G (Fin h) P) (R : Finset V)
    (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) (v : V) : 0 ≤ buyPrice lp R z v := by
  unfold buyPrice
  split_ifs
  · exact hz v
  · exact le_rfl

theorem buyPrice_off (lp : FinitePathLP G (Fin h) P) (R : Finset V)
    (z : V → ℝ) (v : V) (hv : v ∉ R) : buyPrice lp R z v = 0 := by
  simp [buyPrice,activeResource,hv]

def buyingReprice (lp : FinitePathLP G (Fin h) P) (R : Finset V)
    (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R)
    (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) : FinitePathLP G (Fin h) P :=
  reprice lp (buyPrice lp R z) lp.length (buyPrice_nonneg lp R z hz) lp.length_nonneg
    (fun i => buyPrice_off lp R z _ (hs i)) (fun i => buyPrice_off lp R z _ (ht i))
    lp.source_length lp.target_length

def lengthChoice (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (R : Finset V) (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R)
    (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) : IntegralOutput (buyingReprice lp R hs ht z hz) :=
  Classical.choose (supported_simultaneous_rounding_all (buyingReprice lp R hs ht z hz) hh)

theorem lengthChoice_spec (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (R : Finset V) (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R)
    (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) :
    (lengthChoice lp hh R hs ht z hz).SourceSupported ∧
    (lengthChoice lp hh R hs ht z hz).buying ≤
      (603/5:ℝ)*roundingHeight h*(buyingReprice lp R hs ht z hz).buyingBudget ∧
    ∀ i, walkCost lp.length ((lengthChoice lp hh R hs ht z hz).path i).val ≤
      (603/5:ℝ)*roundingHeight h*lp.fractionalLength i :=
  Classical.choose_spec (supported_simultaneous_rounding_all (buyingReprice lp R hs ht z hz) hh)

def forgetBuyingPrices (lp : FinitePathLP G (Fin h) P) (R : Finset V)
    (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R)
    (z : V → ℝ) (hz : ∀ v, 0 ≤ z v)
    (out : IntegralOutput (buyingReprice lp R hs ht z hz)) : IntegralOutput lp where
  bought := out.bought
  path := out.path
  supported := out.supported

def actualSimultaneousOracle (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (R : Finset V) (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R) :
    ResourceOracle (buyUsage lp R) (buyBenchmark lp R) ((603/5:ℝ)*roundingHeight h) where
  choose z hz := ⟨forgetBuyingPrices lp R hs ht z hz (lengthChoice lp hh R hs ht z hz),
    (lengthChoice_spec lp hh R hs ht z hz).1, (lengthChoice_spec lp hh R hs ht z hz).2.2⟩
  nonnegative z hz v := by
    unfold buyUsage
    split_ifs
    · exact buyIndicator_nonneg _ _
    · exact le_rfl
  objective z hz := by
    let out := lengthChoice lp hh R hs ht z hz
    have hid : (∑ v, z v * buyUsage lp R
        ⟨forgetBuyingPrices lp R hs ht z hz out,
          (lengthChoice_spec lp hh R hs ht z hz).1,
          (lengthChoice_spec lp hh R hs ht z hz).2.2⟩ v) = out.buying := by
      calc
        _ = ∑ v, (buyingReprice lp R hs ht z hz).buying v * buyIndicator out v := by
          apply Finset.sum_congr rfl
          intro v _
          by_cases hv : activeResource lp R v <;>
            simp [buyUsage,buyPrice,buyingReprice,reprice,forgetBuyingPrices,buyIndicator,hv]
        _ = out.buying := buying_identity out
    rw [hid]
    apply (lengthChoice_spec lp hh R hs ht z hz).2.1.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro v _
    change buyPrice lp R z v * lp.opening v ≤ _
    by_cases hv : activeResource lp R v <;> simp [buyPrice,buyBenchmark,hv,hz]

theorem prescribed_length_routing_list (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (R : Finset V) (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R) :
    ∃ outputs : List (IntegralOutput lp), outputs ≠ [] ∧
      outputs.length ≤ 4*1024^2*(1024+1)*(Fintype.card V)^2 ∧
      (∀ out ∈ outputs, out.SourceSupported ∧
        ∀ i, walkCost lp.length (out.path i).val ≤ 121*roundingHeight h*lp.fractionalLength i) ∧
      ∀ v ∈ R, listMean outputs (fun out => buyIndicator out v) ≤
        121*roundingHeight h*lp.opening v := by
  classical
  letI : Nonempty V := ⟨lp.source ⟨0,hh⟩⟩
  let oracle := actualSimultaneousOracle lp hh R hs ht
  have hH : (0:ℝ) < roundingHeight h := by exact_mod_cast roundingHeight_pos h hh
  have hK : (0:ℝ) < (603/5:ℝ)*roundingHeight h := by positivity
  let L := oracle.uniformList (buyBenchmark_pos lp R) hK 1024 (by norm_num)
  have hnonempty : L ≠ [] := oracle.uniformList_nonempty _ hK 1024 (by norm_num)
  have hmean : ∀ v, listMean L (fun out => buyUsage lp R out v) ≤
      121*roundingHeight h*buyBenchmark lp R v := by
    intro v
    exact simultaneous_resource_mean_le (buyUsage lp R) (buyBenchmark lp R)
      (buyBenchmark_pos lp R) (roundingHeight h) hH oracle v
  refine ⟨L.map Subtype.val,?_,?_,?_,?_⟩
  · intro he
    have he' := congrArg List.length he
    simp only [List.length_map,List.length_nil] at he'
    exact hnonempty (List.length_eq_zero_iff.mp he')
  · simpa only [List.length_map] using
      oracle.uniformList_size (buyBenchmark_pos lp R) hK 1024 (by norm_num)
  · intro out hout
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp hout
    refine ⟨o.2.1,fun i => (o.2.2 i).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (lp.fractionalLength_nonneg i)
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  · intro v hv
    rw [listMean_map]
    by_cases hpos : v ∈ lp.positiveVertices
    · have ha : activeResource lp R v := ⟨hv,hpos⟩
      simpa [buyUsage,buyBenchmark,ha,listMean,buyIndicator] using hmean v
    · have hb : ∀ o : lengthOutput lp, buyIndicator o.1 v = 0 :=
        fun o => (sourceSupported_zero o.1 o.2.1 hpos (fun _ => 0)).1
      simpa [listMean,hb] using
        mul_nonneg (show (0:ℝ) ≤ 121*roundingHeight h by positivity) (lp.opening_nonneg v)

#print axioms actualSimultaneousOracle
#print axioms prescribed_length_routing_list
end BuyAtBulkTight.Marginal
