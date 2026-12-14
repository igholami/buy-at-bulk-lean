import BuyAtBulkTight.Marginal.PrescribedLengths

/-!
# Price independence of selected marginal lists

Corollary 10 fixes the paths, flows, openings and demands before the
original buying prices and lengths are supplied.  Its first list must
therefore be invariant under changing both price functions.  Its second
list may depend on the prescribed lengths, but not the buying prices.

We erase the irrelevant data before selecting a list, and transport the
actual paths and bought sets back without changing either.  The equality
theorems below concern the selected lists, including their order and
multiplicity, not just existence of lists with the same inequalities.
These are mathematical selections; no execution-time claim is made here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace BuyAtBulkTight.Marginal
open BuyAtBulkTight.Rounding

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {h : ℕ} {P : Fin h → Type}

def erasePrices (lp : FinitePathLP G (Fin h) P) : FinitePathLP G (Fin h) P :=
  reprice lp (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

def restoreErasedOutput (lp : FinitePathLP G (Fin h) P)
    (out : IntegralOutput (erasePrices lp)) : IntegralOutput lp where
  bought := out.bought
  path := out.path
  supported := out.supported

def independentObjectiveList (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (R : Finset V) (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R)
    (demand : Fin h → ℝ) (hd : ∀ i, 0 < demand i) : List (IntegralOutput lp) :=
  (Classical.choose (objective_routing_list (erasePrices lp) hh R hs ht demand hd)).map
    (restoreErasedOutput lp)

theorem independentObjectiveList_spec (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (R : Finset V) (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R)
    (demand : Fin h → ℝ) (hd : ∀ i, 0 < demand i) :
    let outputs := independentObjectiveList lp hh R hs ht demand hd
    outputs ≠ [] ∧
      outputs.length ≤ 4*1024^2*(1024+1)*(2*Fintype.card V)^2 ∧
      (∀ out ∈ outputs, out.SourceSupported) ∧
      ∀ v ∈ R,
        listMean outputs (fun out => buyIndicator out v) ≤
          69*roundingHeight h*lp.opening v ∧
        listMean outputs (fun out => traffic out demand v) ≤
          69*roundingHeight h*fractionalTraffic lp demand v := by
  dsimp only [independentObjectiveList]
  obtain ⟨hne, hsize, hsupport, hmean⟩ :=
    Classical.choose_spec (objective_routing_list (erasePrices lp) hh R hs ht demand hd)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hne
  · simpa only [List.length_map] using hsize
  · intro out member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    exact hsupport original originalMember
  · intro v member
    rw [listMean_map, listMean_map]
    exact hmean v member

theorem erasePrices_reprice (lp : FinitePathLP G (Fin h) P) (b l : V → ℝ)
    (hb : ∀ v, 0 ≤ b v) (hl : ∀ v, 0 ≤ l v)
    (bs : ∀ i, b (lp.source i) = 0) (bt : ∀ i, b (lp.target i) = 0)
    (ls : ∀ i, l (lp.source i) = 0) (lt : ∀ i, l (lp.target i) = 0) :
    erasePrices (reprice lp b l hb hl bs bt ls lt) = erasePrices lp := rfl

/-- Changing either original price function leaves every selected route,
bought set, list position and repetition unchanged. -/
theorem independentObjectiveList_reprice (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (R : Finset V) (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R)
    (demand : Fin h → ℝ) (hd : ∀ i, 0 < demand i)
    (b l : V → ℝ) (hb : ∀ v, 0 ≤ b v) (hl : ∀ v, 0 ≤ l v)
    (bs : ∀ i, b (lp.source i) = 0) (bt : ∀ i, b (lp.target i) = 0)
    (ls : ∀ i, l (lp.source i) = 0) (lt : ∀ i, l (lp.target i) = 0) :
    (independentObjectiveList (reprice lp b l hb hl bs bt ls lt)
      hh R hs ht demand hd).map (unpriceOutput lp b l hb hl bs bt ls lt) =
        independentObjectiveList lp hh R hs ht demand hd := by
  simp only [independentObjectiveList, List.map_map]
  rfl

def eraseBuying (lp : FinitePathLP G (Fin h) P) : FinitePathLP G (Fin h) P :=
  reprice lp (fun _ => 0) lp.length (fun _ => le_rfl) lp.length_nonneg
    (fun _ => rfl) (fun _ => rfl) lp.source_length lp.target_length

def restoreBuyingOutput (lp : FinitePathLP G (Fin h) P)
    (out : IntegralOutput (eraseBuying lp)) : IntegralOutput lp where
  bought := out.bought
  path := out.path
  supported := out.supported

def independentPrescribedList (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (R : Finset V) (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R) :
    List (IntegralOutput lp) :=
  (Classical.choose (prescribed_length_routing_list (eraseBuying lp) hh R hs ht)).map
    (restoreBuyingOutput lp)

theorem independentPrescribedList_spec (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (R : Finset V) (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R) :
    let outputs := independentPrescribedList lp hh R hs ht
    outputs ≠ [] ∧
      outputs.length ≤ 4*1024^2*(1024+1)*(Fintype.card V)^2 ∧
      (∀ out ∈ outputs, out.SourceSupported ∧
        ∀ i, walkCost lp.length (out.path i).val ≤ 121*roundingHeight h*lp.fractionalLength i) ∧
      ∀ v ∈ R, listMean outputs (fun out => buyIndicator out v) ≤
        121*roundingHeight h*lp.opening v := by
  dsimp only [independentPrescribedList]
  obtain ⟨hne, hsize, hsupport, hmean⟩ :=
    Classical.choose_spec (prescribed_length_routing_list (eraseBuying lp) hh R hs ht)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hne
  · simpa only [List.length_map] using hsize
  · intro out member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    exact hsupport original originalMember
  · intro v member
    rw [listMean_map]
    exact hmean v member

/-- The prescribed-length list is invariant under changing original buying
prices while retaining its length metric. -/
theorem independentPrescribedList_reprice (lp : FinitePathLP G (Fin h) P) (hh : 0 < h)
    (R : Finset V) (hs : ∀ i, lp.source i ∉ R) (ht : ∀ i, lp.target i ∉ R)
    (b : V → ℝ) (hb : ∀ v, 0 ≤ b v)
    (bs : ∀ i, b (lp.source i) = 0) (bt : ∀ i, b (lp.target i) = 0) :
    (independentPrescribedList
      (reprice lp b lp.length hb lp.length_nonneg bs bt lp.source_length lp.target_length)
      hh R hs ht).map
        (unpriceOutput lp b lp.length hb lp.length_nonneg bs bt lp.source_length lp.target_length) =
          independentPrescribedList lp hh R hs ht := by
  simp only [independentPrescribedList, List.map_map]
  rfl

#print axioms independentObjectiveList_spec
#print axioms independentObjectiveList_reprice
#print axioms independentPrescribedList_spec
#print axioms independentPrescribedList_reprice

end BuyAtBulkTight.Marginal
