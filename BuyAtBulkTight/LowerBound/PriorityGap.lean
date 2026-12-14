import BuyAtBulkTight.LowerBound.GraphSize

/-!
# The unit-price priority lower bound

The priority of a connector is the level of its request.  Path edges and
stub-root edges are available at level zero.  A request at level `j` may use
only connectors of level at most `j`; this is exactly `ShortRoute`.

This file uses every edge of the actual finite graph, including the subdivision
edges, and gives each edge buying price one.  The LP contains all simple paths
that meet the request's deadline.
-/

namespace BuyAtBulkTight.LowerBound.EdgeGap

open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

abbrev SourcePath (m u : ℕ) (i : Request m) :=
  (graph m u).Path (.source i) .root

theorem cellPath_short {m u : ℕ} (i : Request m) (c : Choice u) :
    ShortRoute i (cellPath i c) := by
  constructor
  · intro k d h
    rcases cellPath_resource i c (.sourceConnector k d) h with h | h | ⟨x,h,_⟩
    · cases h
      exact le_rfl
    · cases h
    · cases h
  · intro k d h
    rcases cellPath_resource i c (.rootConnector k d) h with h | h | ⟨x,h,_⟩
    · cases h
    · cases h
      exact le_rfl
    · cases h

theorem cellPath_stub_root {m u : ℕ} (i k : Request m) (c d : Choice u)
    (h : s(Vertex.stub k d, Vertex.root) ∈ (cellPath i c).val.edges) :
    k = i ∧ d = c := by
  have hw := (cellWalk i c).edges_toPath_subset_edges h
  simp only [cellWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat,
    List.concat_eq_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | ((h | h) | h)
  · simp [midVertex, Sym2.eq_iff] at h
  · erw [SimpleGraph.Walk.edges_copy] at h
    obtain ⟨x,_,_,he⟩ := descend_edge _ h
    simp [resourceEdge, paidLeft, paidRight, Sym2.eq_iff] at he
  · simp [leftVertex, Sym2.eq_iff] at h
  · simpa [Sym2.eq_iff] using h

theorem cellPath_edge_choice_unique {m u : ℕ} (i : Request m)
    (c d : Choice u) (e : Sym2 (Vertex m u)) (he : e ∈ allEdges m u)
    (hc : e ∈ (cellPath i c).val.edges) (hd : e ∈ (cellPath i d).val.edges) : c = d := by
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    cases a with
    | paid x => exact left_half_unique i c d (cellPath_paid i c x hc) (cellPath_paid i d x hd)
    | sourceConnector k b =>
      rcases cellPath_resource i c (.sourceConnector k b) hc with hc | hc | ⟨x,hc,_⟩
      · rcases cellPath_resource i d (.sourceConnector k b) hd with hd | hd | ⟨x,hd,_⟩
        · exact (Resource.sourceConnector.inj hc).2.symm.trans (Resource.sourceConnector.inj hd).2
        · cases hd
        · cases hd
      · cases hc
      · cases hc
    | rootConnector k b =>
      rcases cellPath_resource i c (.rootConnector k b) hc with hc | hc | ⟨x,hc,_⟩
      · cases hc
      · rcases cellPath_resource i d (.rootConnector k b) hd with hd | hd | ⟨x,hd,_⟩
        · cases hd
        · exact (Resource.rootConnector.inj hc).2.symm.trans (Resource.rootConnector.inj hd).2
        · cases hd
      · cases hc
  · obtain ⟨⟨k,b⟩,_,rfl⟩ := Finset.mem_image.mp he
    exact (cellPath_stub_root i k c b hc).2.symm.trans (cellPath_stub_root i k d b hd).2

/-- Arc-independent path variables for the ordinary priority path LP. -/
structure PrioritySolution (m u : ℕ) where
  opening : Sym2 (Vertex m u) → ℚ
  flow : ∀ i : Request m, SourcePath m u i → ℚ

def priorityEdgeFlow {m u : ℕ} (f : PrioritySolution m u)
    (i : Request m) (e : Sym2 (Vertex m u)) : ℚ :=
  ∑ p : SourcePath m u i, if e ∈ p.val.edges then f.flow i p else 0

def PriorityFeasible {m u : ℕ} (f : PrioritySolution m u) : Prop :=
  (∀ e ∈ allEdges m u, 0 ≤ f.opening e ∧ f.opening e ≤ 1) ∧
  (∀ i p, 0 ≤ f.flow i p) ∧
  (∀ i p, ¬ ShortRoute i p → f.flow i p = 0) ∧
  (∀ i, ∑ p : SourcePath m u i, f.flow i p = 1) ∧
  (∀ i e, e ∈ allEdges m u → priorityEdgeFlow f i e ≤ f.opening e)

def priorityBuying {m u : ℕ} (f : PrioritySolution m u) : ℚ :=
  ∑ e ∈ allEdges m u, f.opening e

def priorityUniform (m u : ℕ) : PrioritySolution m u where
  opening _ := 1 / (2 : ℚ) ^ u
  flow i p := ∑ c : Choice u, if cellPath i c = p then 1 / (2 : ℚ) ^ u else 0

theorem priorityUniform_edgeFlow {m u : ℕ} (i : Request m) (e : Sym2 (Vertex m u)) :
    priorityEdgeFlow (priorityUniform m u) i e =
      ∑ c : Choice u, if e ∈ (cellPath i c).val.edges then 1 / (2 : ℚ) ^ u else 0 := by
  unfold priorityEdgeFlow
  change (∑ p, if e ∈ p.val.edges then
    ∑ c : Choice u, if cellPath i c = p then 1 / (2 : ℚ) ^ u else 0 else 0) = _
  calc
    _ = ∑ p : SourcePath m u i, ∑ c : Choice u,
        if cellPath i c = p then (if e ∈ p.val.edges then 1 / (2 : ℚ) ^ u else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases he : e ∈ p.val.edges <;> simp [he]
    _ = ∑ c : Choice u, ∑ p : SourcePath m u i,
        if cellPath i c = p then (if e ∈ p.val.edges then 1 / (2 : ℚ) ^ u else 0) else 0 :=
      Finset.sum_comm
    _ = _ := by simp

theorem priorityUniform_feasible (m u : ℕ) : PriorityFeasible (priorityUniform m u) := by
  have hp : (0 : ℚ) < 2 ^ u := by positivity
  have hp1 : (1 : ℚ) ≤ 2 ^ u := by
    have hpn : 1 ≤ (2 : ℕ) ^ u := Nat.succ_le_of_lt (by positivity)
    exact_mod_cast hpn
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e he
    change 0 ≤ 1 / (2 : ℚ) ^ u ∧ 1 / (2 : ℚ) ^ u ≤ 1
    exact ⟨by positivity, (div_le_one hp).mpr hp1⟩
  · intro i p
    dsimp [priorityUniform]
    positivity
  · intro i p hn
    change (∑ c : Choice u, if cellPath i c = p then 1 / (2 : ℚ) ^ u else 0) = 0
    apply Finset.sum_eq_zero
    intro c hc
    have hne : cellPath i c ≠ p := by
      intro h
      exact hn (h ▸ cellPath_short i c)
    simp [hne]
  · intro i
    change (∑ p : SourcePath m u i, ∑ c : Choice u,
      if cellPath i c = p then 1 / (2 : ℚ) ^ u else 0) = 1
    rw [Finset.sum_comm]
    simp [Choice, ne_of_gt hp]
  · intro i e he
    rw [priorityUniform_edgeFlow]
    let C := Finset.univ.filter fun c : Choice u => e ∈ (cellPath i c).val.edges
    have hcard : C.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro c hc d hd
      exact cellPath_edge_choice_unique i c d e he (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hd).2
    have hcardQ : (C.card : ℚ) ≤ 1 := by exact_mod_cast hcard
    calc
      _ = (C.card : ℚ) * (1 / (2 : ℚ) ^ u) := by
        rw [← Finset.sum_filter]
        change (∑ _c ∈ C, 1 / (2 : ℚ) ^ u) = _
        simp
      _ ≤ 1 * (1 / (2 : ℚ) ^ u) := mul_le_mul_of_nonneg_right hcardQ (by positivity)
      _ = _ := one_mul _

theorem priorityUniform_buying (m u : ℕ) :
    priorityBuying (priorityUniform m u) = (edgeCount m u : ℚ) / (2 : ℚ) ^ u := by
  rw [edgeCount_eq]
  simp [priorityBuying, priorityUniform, div_eq_mul_inv]

theorem priorityUniform_cost_le (m u : ℕ) :
    priorityBuying (priorityUniform m u) ≤ 4 * (2 : ℚ) ^ m := by
  rw [priorityUniform_buying]
  have he := edge_count_le m u
  have hh : 2 ^ m - 1 ≤ 2 ^ m := Nat.sub_le _ _
  have hn : edgeCount m u ≤ 4 * (2 ^ u * 2 ^ m) := by
    dsimp [pathSize] at he
    have hmul := Nat.mul_le_mul_right (2 ^ u) hh
    nlinarith
  have hQ : (edgeCount m u : ℚ) ≤ 4 * ((2 : ℚ) ^ u * (2 : ℚ) ^ m) := by
    exact_mod_cast hn
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ u)).mpr
  nlinarith

theorem priorityUniform_cost_pos (m u : ℕ) :
    0 < priorityBuying (priorityUniform m u) := by
  rw [priorityUniform_buying, edgeCount_eq]
  have hN : 0 < pathSize m u := by dsimp [pathSize]; positivity
  have he : resourceEdge (.paid ⟨0,hN⟩) ∈ allEdges m u :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨.paid ⟨0,hN⟩, Finset.mem_univ _, rfl⟩)
  have hcard : 0 < (allEdges m u).card := Finset.card_pos.mpr ⟨_,he⟩
  have hcardQ : (0 : ℚ) < (allEdges m u).card := by exact_mod_cast hcard
  exact div_pos hcardQ (by positivity)

def priorityBought {m u : ℕ} (route : ∀ i : Request m, SourcePath m u i) :
    Finset (Sym2 (Vertex m u)) := Finset.univ.biUnion fun i => (route i).val.edges.toFinset

def priorityIntegralCost {m u : ℕ} (route : ∀ i : Request m, SourcePath m u i) : ℚ :=
  (priorityBought route).card

/-- Every priority-feasible integral routing purchases a dyadic witness for
every request.  All graph edges have unit price in the cost on the right. -/
theorem priority_integral_charge {m u : ℕ}
    (route : ∀ i : Request m, SourcePath m u i)
    (hshort : ∀ i, ShortRoute i (route i)) :
    (2 : ℚ) ^ u * m * (2 : ℚ) ^ m ≤
      (4 * (2 : ℚ) ^ u + m) * priorityIntegralCost route := by
  let P := Finset.univ.filter fun x : Fin (pathSize m u) =>
    resourceEdge (.paid x) ∈ priorityBought route
  let B := P.image Fin.val
  have hBcard : B.card = P.card := Finset.card_image_of_injective P Fin.val_injective
  have hpaid : ∀ i (x : Fin (pathSize m u)),
      resourceEdge (.paid x) ∈ (route i).val.edges → x.val ∈ B := by
    intro i x hx
    apply Finset.mem_image.mpr
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hx⟩
  have hchoices : ∀ i : Request m, ∃ c : Choice u, ∃ right : Bool,
      (witness i c right).edges ⊆ B := by
    intro i
    exact path_forces_witness i (route i) B (hshort i).1 (hshort i).2 (hpaid i)
  choose choice right hw using hchoices
  have hb := selected_request_charge Finset.univ choice right B (fun i _ => hw i)
  have hbQ : (2 * (2 : ℚ) ^ u) * (∑ i : Request m, (halfWidth i : ℚ)) ≤
      (4 * (2 : ℚ) ^ u + m) * (B.card : ℚ) := by exact_mod_cast hb
  rw [total_weight_rat, hBcard] at hbQ
  have hinj : Function.Injective (fun x : Fin (pathSize m u) => resourceEdge (.paid x)) := by
    intro x y hxy
    exact Resource.paid.inj (resourceEdge_injective hxy)
  have hsubset : P.image (fun x => resourceEdge (.paid x)) ⊆ priorityBought route := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hx).2
  have hcard : P.card ≤ (priorityBought route).card := by
    rw [← Finset.card_image_of_injective P hinj]
    exact Finset.card_le_card hsubset
  have hcardQ : (P.card : ℚ) ≤ priorityIntegralCost route := by
    unfold priorityIntegralCost
    exact_mod_cast hcard
  have hcoef : (0 : ℚ) ≤ 4 * 2 ^ u + m := by positivity
  have hc := mul_le_mul_of_nonneg_left hcardQ hcoef
  nlinarith

theorem priority_gap_comparison (m : ℕ) (hm : 2 ≤ m)
    (route : ∀ i : Request m, SourcePath m (chosenExponent m) i)
    (hshort : ∀ i, ShortRoute i (route i)) :
    ((m : ℚ) / 20) * priorityBuying (priorityUniform m (chosenExponent m)) ≤
      priorityIntegralCost route := by
  have hp := chosen_cells_lower m
  have hpm : m ≤ 2 ^ chosenExponent m := by nlinarith
  have hpmQ : (m : ℚ) ≤ (2 : ℚ) ^ chosenExponent m := by exact_mod_cast hpm
  have hc := priority_integral_charge route hshort
  have hI : 0 ≤ priorityIntegralCost route := by
    unfold priorityIntegralCost
    positivity
  have hbound : ((m : ℚ) / 5) * (2 : ℚ) ^ m ≤ priorityIntegralCost route := by
    have hpQ : (0 : ℚ) < 2 ^ chosenExponent m := by positivity
    have ht := mul_le_mul_of_nonneg_right hpmQ hI
    apply (mul_le_mul_iff_right₀ hpQ).mp
    nlinarith
  have hf := priorityUniform_cost_le m (chosenExponent m)
  have hmQ : (0 : ℚ) ≤ m := by positivity
  have hmul := mul_le_mul_of_nonneg_left hf (show (0 : ℚ) ≤ (m : ℚ) / 20 by positivity)
  nlinarith

/-- A genuine finite all-simple-path, unit-price priority LP gap.  The
request count is `2^m-1`, and the graph-size bounds in `GraphSize` apply. -/
theorem priority_gap (m : ℕ) (hm : 2 ≤ m) :
    PriorityFeasible (priorityUniform m (chosenExponent m)) ∧
    0 < priorityBuying (priorityUniform m (chosenExponent m)) ∧
    ∀ route : ∀ i : Request m, SourcePath m (chosenExponent m) i,
      (∀ i, ShortRoute i (route i)) →
      ((m : ℚ) / 20) * priorityBuying (priorityUniform m (chosenExponent m)) ≤
        priorityIntegralCost route :=
  ⟨priorityUniform_feasible _ _, priorityUniform_cost_pos _ _,
    fun route hshort => priority_gap_comparison m hm route hshort⟩

theorem priority_integral_nonempty (m u : ℕ) :
    ∃ route : ∀ i : Request m, SourcePath m u i, ∀ i, ShortRoute i (route i) := by
  refine ⟨fun i => cellPath i ⟨0, by positivity⟩, ?_⟩
  intro i
  exact cellPath_short i _

#print axioms priority_gap

end
end BuyAtBulkTight.LowerBound.EdgeGap
