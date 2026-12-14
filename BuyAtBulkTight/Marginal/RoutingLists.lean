import BuyAtBulkTight.Marginal.RoundingOracle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Unconditional finite marginal lists obtained from the new rounder.
The list contains actual simple-path outputs, with positive-flow support.
Zero fractional coordinates require no division and are preserved. -/
noncomputable section
namespace BuyAtBulkTight.Marginal
open BuyAtBulkTight.Rounding
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}

def listMean {O : Type*} (L : List O) (f : O → ℝ) : ℝ := (L.map f).sum / (L.length : ℝ)

theorem listMean_map {O Q : Type*} (L : List O) (f : O → Q) (g : Q → ℝ) :
    listMean (L.map f) g = listMean L (fun o => g (f o)) := by
  simp [listMean,List.map_map,Function.comp_def]

theorem objective_routing_list (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (R : Finset V) (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R)
    (demand : Fin h → ℝ) (hd : ∀ i, 0 < demand i) :
    ∃ outputs : List (IntegralOutput lp),
      outputs ≠ [] ∧
      outputs.length ≤ 4*1024^2*(1024+1)*(2*Fintype.card V)^2 ∧
      (∀ out ∈ outputs, out.SourceSupported) ∧
      ∀ v ∈ R,
        listMean outputs (fun out => buyIndicator out v) ≤
          69*roundingHeight h*lp.opening v ∧
        listMean outputs (fun out => traffic out demand v) ≤
          69*roundingHeight h*fractionalTraffic lp demand v := by
  classical
  letI : Nonempty V := ⟨lp.source ⟨0,hh⟩⟩
  let oracle := actualObjectiveOracle lp hh R hs ht demand hd
  have hH : (0:ℝ) < roundingHeight h := by exact_mod_cast roundingHeight_pos h hh
  have hK : (0:ℝ) < (342/5:ℝ)*roundingHeight h := by positivity
  let L := oracle.uniformList (positiveBenchmark_pos lp R demand hd) hK 1024 (by norm_num)
  have hnonempty : L ≠ [] := oracle.uniformList_nonempty _ hK 1024 (by norm_num)
  have hsize : L.length ≤ 4*1024^2*(1024+1)*(2*Fintype.card V)^2 := by
    simpa only [Fintype.card_prod,Fintype.card_bool] using
      oracle.uniformList_size (positiveBenchmark_pos lp R demand hd) hK 1024 (by norm_num)
  have hmean : ∀ j, listMean L (fun out => maskedUsage lp R demand out j) ≤
      69*roundingHeight h*positiveBenchmark lp R demand j := by
    intro j
    exact objective_resource_mean_le (maskedUsage lp R demand) (positiveBenchmark lp R demand)
      (positiveBenchmark_pos lp R demand hd) (roundingHeight h) hH oracle j
  refine ⟨L.map Subtype.val,?_,?_,?_,?_⟩
  · intro he
    have he' := congrArg List.length he
    simp only [List.length_map,List.length_nil] at he'
    exact hnonempty (List.length_eq_zero_iff.mp he')
  · simpa only [List.length_map] using hsize
  · intro out hout
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp hout
    exact o.2
  · intro v hv
    rw [listMean_map,listMean_map]
    by_cases hpos : v ∈ lp.positiveVertices
    · have ha : activeResource lp R v := ⟨hv,hpos⟩
      constructor
      · simpa [maskedUsage,positiveBenchmark,ha,listMean,buyIndicator,traffic,pathIndicator]
          using hmean (false,v)
      · simpa [maskedUsage,positiveBenchmark,ha,listMean,buyIndicator,traffic,pathIndicator]
          using hmean (true,v)
    · have hb : ∀ o : supportedOutput lp, buyIndicator o.1 v = 0 :=
        fun o => (sourceSupported_zero o.1 o.2 hpos demand).1
      have ht' : ∀ o : supportedOutput lp, traffic o.1 demand v = 0 :=
        fun o => (sourceSupported_zero o.1 o.2 hpos demand).2
      constructor
      · simpa [listMean,hb] using
          mul_nonneg (show (0:ℝ) ≤ 69*roundingHeight h by positivity) (lp.opening_nonneg v)
      · simpa [listMean,ht'] using
          mul_nonneg (show (0:ℝ) ≤ 69*roundingHeight h by positivity)
            (fractionalTraffic_nonneg lp demand (fun i => (hd i).le) v)

/-- The probability of actual use is bounded by the buying indicator of
the returned supporting set, with no cost or positivity hypothesis. -/
theorem path_use_le_buy {lp : FinitePathLP G (Fin h) P} (out : IntegralOutput lp) (v : V) :
    (if ∃ i, v ∈ (out.path i).val.support then (1:ℝ) else 0) ≤ buyIndicator out v := by
  classical
  by_cases hu : ∃ i, v ∈ (out.path i).val.support
  · obtain ⟨i,hi⟩ := hu
    simp [buyIndicator,out.supported i v hi, show ∃ i, v ∈ (out.path i).val.support from ⟨i,hi⟩]
  · simp [hu,buyIndicator_nonneg]

#print axioms objective_routing_list
end BuyAtBulkTight.Marginal
