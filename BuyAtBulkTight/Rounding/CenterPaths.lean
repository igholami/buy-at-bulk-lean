import BuyAtBulkTight.Rounding.CenterPathGeometry
import BuyAtBulkTight.Spanner.TreeFamily

/-!
# The whole indexed family of request paths

Each request supplies its actual arms and retained middle path.  This
file constructs its path graph on `2k+2` occurrence positions, proves the
price profile and allowance bounds, and realizes every ordered pair of
occurrences by a walk in the original graph.
-/

noncomputable section
namespace BuyAtBulkTight.Rounding

open SimpleGraph BuyAtBulkTight.Spanner

variable {V C : Type} {G : SimpleGraph V}

structure RequestCenterData (G : SimpleGraph V) (C : Type) (representative : C → V)
    (price allowance : C → ℝ) (buying length : V → ℝ) (base : ℝ) where
  source : V
  target : V
  top : ℕ
  label : ℝ
  label_nonneg : 0 ≤ label
  sourceCenter : Fin (top + 1) → C
  targetCenter : Fin (top + 1) → C
  source_price : ∀ j, price (sourceCenter j) = 10 * buyingLevel base j.val
  target_price : ∀ j, price (targetCenter j) = 10 * buyingLevel base j.val
  source_allowance : ∀ j, allowance (sourceCenter j) ≤ label
  target_allowance : ∀ j, allowance (targetCenter j) ≤ label
  sourceArm : (j : Fin (top + 1)) → G.Walk source (representative (sourceCenter j))
  targetArm : (j : Fin (top + 1)) → G.Walk target (representative (targetCenter j))
  sourceArm_buying : ∀ j, walkCost buying (sourceArm j) ≤ 2 * buyingLevel base j.val
  targetArm_buying : ∀ j, walkCost buying (targetArm j) ≤ 2 * buyingLevel base j.val
  sourceArm_length : ∀ j, walkCost length (sourceArm j) ≤ label + allowance (sourceCenter j)
  targetArm_length : ∀ j, walkCost length (targetArm j) ≤ label + allowance (targetCenter j)
  middle : G.Walk source target
  middle_buying : walkCost buying middle ≤ 4 * buyingLevel base top
  middle_length : walkCost length middle ≤ label

namespace RequestCenterData

variable {representative : C → V} {price allowance : C → ℝ}
    {buying length : V → ℝ} {base : ℝ}
    (D : RequestCenterData G C representative price allowance buying length base)

def center (x : CenterOccurrence D.top) : C :=
  occurrenceCenter D.sourceCenter D.targetCenter x

def atPosition (x : Fin (2 * D.top + 2)) : C := D.center (positionOccurrence x)

@[simp] theorem atPosition_occurrence (x : CenterOccurrence D.top) :
    D.atPosition (occurrencePosition x) = D.center x := by
  unfold atPosition
  rw [positionOccurrence_left_inv D.top x]

theorem center_price (x : CenterOccurrence D.top) :
    price (D.center x) = 10 * buyingLevel base x.2.val := by
  rcases x with ⟨side, j⟩
  cases side
  · exact D.source_price j
  · exact D.target_price j

theorem position_price (x : Fin (2 * D.top + 2)) :
    price (D.atPosition x) = positionPrice base D.top x := D.center_price _

theorem center_allowance (x : CenterOccurrence D.top) : allowance (D.center x) ≤ D.label := by
  rcases x with ⟨side, j⟩
  cases side
  · exact D.source_allowance j
  · exact D.target_allowance j

theorem position_allowance (x : Fin (2 * D.top + 2)) :
    allowance (D.atPosition x) ≤ D.label := D.center_allowance _

theorem source_price_strictMono (hbase : 0 < base) :
    StrictMono (fun j => price (D.sourceCenter j)) := by
  intro j j' hjj'
  change price (D.sourceCenter j) < price (D.sourceCenter j')
  rw [D.source_price, D.source_price]
  have hsep := buyingLevel_separation hbase.le hjj'
  have hpos := buyingLevel_pos hbase j.val
  linarith

theorem target_price_strictMono (hbase : 0 < base) :
    StrictMono (fun j => price (D.targetCenter j)) := by
  intro j j' hjj'
  change price (D.targetCenter j) < price (D.targetCenter j')
  rw [D.target_price, D.target_price]
  have hsep := buyingLevel_separation hbase.le hjj'
  have hpos := buyingLevel_pos hbase j.val
  linarith

theorem middle_prices_equal :
    price (D.sourceCenter ⟨D.top, Nat.lt_succ_self D.top⟩) =
      price (D.targetCenter ⟨D.top, Nat.lt_succ_self D.top⟩) := by
  rw [D.source_price, D.target_price]

def occurrenceWalk (x y : CenterOccurrence D.top) :
    (pathGraph (2 * D.top + 2)).Walk (occurrencePosition x) (occurrencePosition y) :=
  uniqueTreePath (centerPath_isTree D.top) (occurrencePosition x) (occurrencePosition y)

theorem opposite_sides_endpoint_prices (hbase : 0 ≤ base)
    (x y : CenterOccurrence D.top) (hsides : x.1 ≠ y.1) :
    price (D.center x) ≤ walkBottleneck (positionPrice base D.top) (D.occurrenceWalk x y) ∧
      price (D.center y) ≤ walkBottleneck (positionPrice base D.top) (D.occurrenceWalk x y) := by
  have hx : price (D.center x) ≤ 10 * buyingLevel base D.top := by
    rw [D.center_price]
    exact mul_le_mul_of_nonneg_left (buyingLevel_mono hbase (by omega)) (by norm_num)
  have hy : price (D.center y) ≤ 10 * buyingLevel base D.top := by
    rw [D.center_price]
    exact mul_le_mul_of_nonneg_left (buyingLevel_mono hbase (by omega)) (by norm_num)
  suffices hmiddle : 10 * buyingLevel base D.top ≤
      walkBottleneck (positionPrice base D.top) (D.occurrenceWalk x y) from
    ⟨hx.trans hmiddle, hy.trans hmiddle⟩
  rcases x with ⟨sx, j⟩
  rcases y with ⟨sy, j'⟩
  cases sx <;> cases sy
  · exact False.elim (hsides rfl)
  · exact across_bottleneck j j' _
  · exact across_bottleneck_reverse j' j _
  · exact False.elim (hsides rfl)

/-- A shortcut strictly cheaper than either endpoint cannot cross the
two equal middle peaks. -/
theorem same_side_of_strict_bottleneck (hbase : 0 ≤ base)
    (x y : Fin (2 * D.top + 2))
    (hstrict : walkBottleneck (price ∘ D.atPosition)
        (uniqueTreePath (centerPath_isTree D.top) x y) < price (D.atPosition x) ∨
      walkBottleneck (price ∘ D.atPosition)
        (uniqueTreePath (centerPath_isTree D.top) x y) < price (D.atPosition y)) :
    (positionOccurrence x).1 = (positionOccurrence y).1 := by
  by_contra hsides
  obtain ⟨hxprice, hyprice⟩ := D.opposite_sides_endpoint_prices hbase
    (positionOccurrence x) (positionOccurrence y) hsides
  have hx : occurrencePosition (positionOccurrence x) = x := positionOccurrence_right_inv D.top x
  have hy : occurrencePosition (positionOccurrence y) = y := positionOccurrence_right_inv D.top y
  unfold occurrenceWalk at hxprice hyprice
  rw [hx, hy] at hxprice hyprice
  have hprice : price ∘ D.atPosition = positionPrice base D.top := by
    funext v
    exact D.position_price v
  rw [hprice] at hstrict
  rcases hstrict with hstrict | hstrict
  · exact (not_lt_of_ge hxprice) hstrict
  · exact (not_lt_of_ge hyprice) hstrict

/-- Each occurrence pair has a concrete realization, including the
stronger same-side length bound used in the path specialization. -/
theorem exists_occurrence_link (hbase : 0 ≤ base)
    (hb : ∀ v, 0 ≤ buying v) (hl : ∀ v, 0 ≤ length v)
    (hu : ∀ c, 0 ≤ allowance c)
    (hfreeb : ∀ c, buying (representative c) = 0)
    (hfreel : ∀ c, length (representative c) = 0)
    (x y : CenterOccurrence D.top) :
    ∃ w : G.Walk (representative (D.center x)) (representative (D.center y)),
      walkCost buying w ≤ walkBottleneck (positionPrice base D.top) (D.occurrenceWalk x y) ∧
      walkCost length w ≤ allowance (D.center x) +
        (if x.1 = y.1 then 2 else 3) * D.label + allowance (D.center y) := by
  rcases x with ⟨sx, j⟩
  rcases y with ⟨sy, j'⟩
  cases sx <;> cases sy <;> dsimp [center, occurrenceCenter]
  · rcases lt_trichotomy j.val j'.val with hlt | heq | hgt
    · refine ⟨sameSideLink (D.sourceArm j) (D.sourceArm j'), ?_, ?_⟩
      · exact (sameSideLink_level_price buying hb _ _ hbase hlt
          (D.sourceArm_buying j) (D.sourceArm_buying j')).trans
          (left_same_side_bottleneck hbase j j' hlt _)
      · exact sameSideLink_length length hl _ _ (D.sourceArm_length j) (D.sourceArm_length j')
    · have hjj' : j = j' := Fin.ext heq
      subst j'
      refine ⟨Walk.nil, ?_, ?_⟩
      · rw [walkCost_nil, hfreeb]
        exact walkBottleneck_nonneg _ _
      · rw [walkCost_nil, hfreel]
        linarith [hu (D.sourceCenter j), D.label_nonneg]
    · refine ⟨(sameSideLink (D.sourceArm j') (D.sourceArm j)).reverse, ?_, ?_⟩
      · rw [walkCost_reverse]
        exact (sameSideLink_level_price buying hb _ _ hbase hgt
          (D.sourceArm_buying j') (D.sourceArm_buying j)).trans
          (left_same_side_bottleneck_reverse hbase j' j hgt _)
      · rw [walkCost_reverse]
        have h := sameSideLink_length length hl _ _ (D.sourceArm_length j') (D.sourceArm_length j)
        change walkCost length _ ≤ allowance (D.sourceCenter j) + 2 * D.label + allowance (D.sourceCenter j')
        linarith
  · refine ⟨acrossLink (D.sourceArm j) D.middle (D.targetArm j'), ?_, ?_⟩
    · exact (acrossLink_level_price buying hb _ _ _ hbase (by omega) (by omega)
        (D.sourceArm_buying j) D.middle_buying (D.targetArm_buying j')).trans
        (across_bottleneck j j' _)
    · exact acrossLink_length length hl _ _ _ (D.sourceArm_length j) D.middle_length (D.targetArm_length j')
  · refine ⟨(acrossLink (D.sourceArm j') D.middle (D.targetArm j)).reverse, ?_, ?_⟩
    · rw [walkCost_reverse]
      exact (acrossLink_level_price buying hb _ _ _ hbase (by omega) (by omega)
        (D.sourceArm_buying j') D.middle_buying (D.targetArm_buying j)).trans
        (across_bottleneck_reverse j' j _)
    · rw [walkCost_reverse]
      have h := acrossLink_length length hl _ _ _ (D.sourceArm_length j') D.middle_length (D.targetArm_length j)
      change walkCost length _ ≤ allowance (D.targetCenter j) + 3 * D.label + allowance (D.sourceCenter j')
      linarith
  · rcases lt_trichotomy j.val j'.val with hlt | heq | hgt
    · refine ⟨sameSideLink (D.targetArm j) (D.targetArm j'), ?_, ?_⟩
      · exact (sameSideLink_level_price buying hb _ _ hbase hlt
          (D.targetArm_buying j) (D.targetArm_buying j')).trans
          (right_same_side_bottleneck hbase j j' hlt _)
      · exact sameSideLink_length length hl _ _ (D.targetArm_length j) (D.targetArm_length j')
    · have hjj' : j = j' := Fin.ext heq
      subst j'
      refine ⟨Walk.nil, ?_, ?_⟩
      · rw [walkCost_nil, hfreeb]
        exact walkBottleneck_nonneg _ _
      · rw [walkCost_nil, hfreel]
        linarith [hu (D.targetCenter j), D.label_nonneg]
    · refine ⟨(sameSideLink (D.targetArm j') (D.targetArm j)).reverse, ?_, ?_⟩
      · rw [walkCost_reverse]
        exact (sameSideLink_level_price buying hb _ _ hbase hgt
          (D.targetArm_buying j') (D.targetArm_buying j)).trans
          (right_same_side_bottleneck_reverse hbase j' j hgt _)
      · rw [walkCost_reverse]
        have h := sameSideLink_length length hl _ _ (D.targetArm_length j') (D.targetArm_length j)
        change walkCost length _ ≤ allowance (D.targetCenter j) + 2 * D.label + allowance (D.targetCenter j')
        linarith

theorem exists_position_link (hbase : 0 ≤ base)
    (hb : ∀ v, 0 ≤ buying v) (hl : ∀ v, 0 ≤ length v)
    (hu : ∀ c, 0 ≤ allowance c)
    (hfreeb : ∀ c, buying (representative c) = 0)
    (hfreel : ∀ c, length (representative c) = 0)
    (x y : Fin (2 * D.top + 2)) :
    ∃ w : G.Walk (representative (D.atPosition x)) (representative (D.atPosition y)),
      walkCost buying w ≤ walkBottleneck (price ∘ D.atPosition)
        (uniqueTreePath (centerPath_isTree D.top) x y) ∧
      walkCost length w ≤ allowance (D.atPosition x) + 3 * D.label + allowance (D.atPosition y) ∧
      ((positionOccurrence x).1 = (positionOccurrence y).1 →
        walkCost length w ≤ allowance (D.atPosition x) + 2 * D.label + allowance (D.atPosition y)) := by
  obtain ⟨w, hwb, hwl⟩ := D.exists_occurrence_link hbase hb hl hu hfreeb hfreel
    (positionOccurrence x) (positionOccurrence y)
  refine ⟨w, ?_, ?_, ?_⟩
  · have hprice : price ∘ D.atPosition = positionPrice base D.top := by
      funext v
      exact D.position_price v
    rw [hprice]
    have hx : occurrencePosition (positionOccurrence x) = x := positionOccurrence_right_inv D.top x
    have hy : occurrencePosition (positionOccurrence y) = y := positionOccurrence_right_inv D.top y
    unfold occurrenceWalk at hwb
    rw [hx, hy] at hwb
    exact hwb
  · change walkCost length w ≤ allowance (D.atPosition x) +
      (if (positionOccurrence x).1 = (positionOccurrence y).1 then 2 else 3) * D.label +
        allowance (D.atPosition y) at hwl
    split_ifs at hwl
    · dsimp only [atPosition] at hwl ⊢
      linarith [D.label_nonneg]
    · exact hwl
  · intro hsame
    simpa only [atPosition, hsame, ite_eq_left] using hwl

end RequestCenterData

/-- Every supplied request becomes one actual finite path tree. -/
def requestTreeFamily {representative : C → V} {price allowance : C → ℝ}
    {buying length : V → ℝ} {base : ℝ} {count : ℕ}
    (data : Fin count → RequestCenterData G C representative price allowance buying length base) : TreeFamily C where
  count := count
  occCount := fun i => 2 * (data i).top + 2
  graph := fun i => pathGraph (2 * (data i).top + 2)
  isTree := fun i => centerPath_isTree (data i).top
  occurrence := fun i => (data i).atPosition
  label := fun i => (data i).label

theorem requestTreeFamily_label_nonneg {representative : C → V} {price allowance : C → ℝ}
    {buying length : V → ℝ} {base : ℝ} {count : ℕ}
    (data : Fin count → RequestCenterData G C representative price allowance buying length base)
    (i : Fin count) : 0 ≤ (requestTreeFamily data).label i := (data i).label_nonneg

theorem requestTreeFamily_allowance {representative : C → V} {price allowance : C → ℝ}
    {buying length : V → ℝ} {base : ℝ} {count : ℕ}
    (data : Fin count → RequestCenterData G C representative price allowance buying length base)
    (i : Fin count) (x : Fin ((requestTreeFamily data).occCount i)) :
    allowance ((requestTreeFamily data).occurrence i x) ≤ (requestTreeFamily data).label i :=
  (data i).position_allowance x

/-- This is the complete realization premise required by the generic
tree-family spanner theorem.  It is proved for every ordered occurrence
pair of every request tree. -/
theorem requestTreeFamily_links {representative : C → V} {price allowance : C → ℝ}
    {buying length : V → ℝ} {base : ℝ} {count : ℕ}
    (data : Fin count → RequestCenterData G C representative price allowance buying length base)
    (hbase : 0 ≤ base) (hb : ∀ v, 0 ≤ buying v) (hl : ∀ v, 0 ≤ length v)
    (hu : ∀ c, 0 ≤ allowance c)
    (hfreeb : ∀ c, buying (representative c) = 0)
    (hfreel : ∀ c, length (representative c) = 0)
    (e : (requestTreeFamily data).Link) :
    ∃ w : G.Walk (representative ((requestTreeFamily data).source e))
        (representative ((requestTreeFamily data).target e)),
      walkCost buying w ≤ (requestTreeFamily data).bottleneck price e ∧
      walkCost length w ≤ allowance ((requestTreeFamily data).source e) +
        3 * (requestTreeFamily data).label e.1 + allowance ((requestTreeFamily data).target e) := by
  obtain ⟨w, hwb, hwl, _⟩ := (data e.1).exists_position_link hbase hb hl hu hfreeb hfreel e.2.1 e.2.2
  exact ⟨w, hwb, hwl⟩

theorem requestTreeFamily_sameSide_of_strict_bottleneck
    {representative : C → V} {price allowance : C → ℝ}
    {buying length : V → ℝ} {base : ℝ} {count : ℕ}
    (data : Fin count → RequestCenterData G C representative price allowance buying length base)
    (hbase : 0 ≤ base) (e : (requestTreeFamily data).Link)
    (hstrict : (requestTreeFamily data).bottleneck price e < price ((requestTreeFamily data).source e) ∨
      (requestTreeFamily data).bottleneck price e < price ((requestTreeFamily data).target e)) :
    (positionOccurrence e.2.1).1 = (positionOccurrence e.2.2).1 :=
  (data e.1).same_side_of_strict_bottleneck hbase e.2.1 e.2.2 hstrict

/-- One can choose each realization with both the general length bound
and the stronger bound forced by a strict endpoint-price comparison. -/
theorem requestTreeFamily_links_sharp {representative : C → V} {price allowance : C → ℝ}
    {buying length : V → ℝ} {base : ℝ} {count : ℕ}
    (data : Fin count → RequestCenterData G C representative price allowance buying length base)
    (hbase : 0 ≤ base) (hb : ∀ v, 0 ≤ buying v) (hl : ∀ v, 0 ≤ length v)
    (hu : ∀ c, 0 ≤ allowance c)
    (hfreeb : ∀ c, buying (representative c) = 0)
    (hfreel : ∀ c, length (representative c) = 0)
    (e : (requestTreeFamily data).Link) :
    ∃ w : G.Walk (representative ((requestTreeFamily data).source e))
        (representative ((requestTreeFamily data).target e)),
      walkCost buying w ≤ (requestTreeFamily data).bottleneck price e ∧
      walkCost length w ≤ allowance ((requestTreeFamily data).source e) +
        3 * (requestTreeFamily data).label e.1 + allowance ((requestTreeFamily data).target e) ∧
      (((requestTreeFamily data).bottleneck price e < price ((requestTreeFamily data).source e) ∨
          (requestTreeFamily data).bottleneck price e < price ((requestTreeFamily data).target e)) →
        walkCost length w ≤ allowance ((requestTreeFamily data).source e) +
          2 * (requestTreeFamily data).label e.1 + allowance ((requestTreeFamily data).target e)) := by
  obtain ⟨w, hwb, hwl, hsame⟩ := (data e.1).exists_position_link hbase hb hl hu hfreeb hfreel e.2.1 e.2.2
  refine ⟨w, hwb, hwl, ?_⟩
  intro hstrict
  exact hsame (requestTreeFamily_sameSide_of_strict_bottleneck data hbase e hstrict)

end BuyAtBulkTight.Rounding
