import BuyAtBulkTight.Spanner.ClassifiedPacketRoutes
import BuyAtBulkTight.Spanner.BallBuying

/-!
# Literal exit-link and other-hop bounds for a breadth-first ball

The classification uses the actual endpoints of every traversed link.
The same selected network and packet routes as the spanner construction are
retained. Ordinary meetings reverse only same-layer links; final passages
contain at most one exit to the previous breadth-first layer.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace BuyAtBulkTight.Spanner
open scoped BigOperators goldenRatio
noncomputable section
attribute [local instance] Classical.propDecidable

namespace TreeFamily
variable {C K : Type} (F : TreeFamily C)

abbrev bfsHeight (bucket : Finset (Fin F.count)) (cluster : C → K) (root : K) : K → ℕ :=
  (F.cliqueProjection bucket cluster).dist root

namespace GeometricLayerData
variable [Fintype K] [DecidableEq K] {F}
  {bucket : Finset (Fin F.count)} {cluster : C → K} {price : C → ℝ}
  {hp : ∀ c, 0 ≤ price c} {root : K} {d : ℕ}
  (D : F.GeometricLayerData bucket cluster price hp root d)

local notation "height" => F.bfsHeight bucket cluster root

theorem shortcut_source_height (i : Fin D.ordinaryCount)
    (origin current : Fin (D.planLength i + 1)) (before : origin ≤ current) :
    height ((F.clusterLinkSystem cluster).left (D.shortcut i origin current before)) = d + 1 := by
  rw [D.shortcut_left]
  exact (D.ordinary (D.step i origin)).property.1.2

theorem shortcut_next_height (i : Fin D.ordinaryCount)
    (origin current : Fin (D.planLength i + 1)) (before : origin ≤ current)
    (next : current.val + 1 < D.planLength i + 1) :
    height ((F.clusterLinkSystem cluster).right (D.shortcut i origin current before)) = d + 1 := by
  rw [D.shortcut_right, dite_eq_left next]
  exact (D.ordinary (D.step i ⟨current.val + 1, next⟩)).property.1.2

theorem shortcut_target_height (i : Fin D.ordinaryCount)
    (origin current : Fin (D.planLength i + 1)) (before : origin ≤ current) :
    height ((F.clusterLinkSystem cluster).right (D.shortcut i origin current before)) = d + 1 ∨
      height ((F.clusterLinkSystem cluster).right (D.shortcut i origin current before)) = d := by
  by_cases next : current.val + 1 < D.planLength i + 1
  · exact Or.inl (D.shortcut_next_height i origin current before next)
  · rw [D.shortcut_right, dite_eq_right next]
    rcases (D.rawPlan i).exit_classification with previous | exceptional
    · exact Or.inr previous.2
    · exact Or.inl exceptional.1.2

theorem shortcut_nonloop (i : Fin D.ordinaryCount)
    (origin current : Fin (D.planLength i + 1)) (before : origin ≤ current) :
    (F.clusterLinkSystem cluster).left (D.shortcut i origin current before) ≠
      (F.clusterLinkSystem cluster).right (D.shortcut i origin current before) := by
  rw [D.shortcut_left, D.shortcut_right]
  by_cases next : current.val + 1 < D.planLength i + 1
  · rw [dite_eq_left next]
    intro equal
    have indices := D.ordinary.injective (Subtype.ext equal)
    have smaller : origin < (⟨current.val + 1, next⟩ : Fin (D.planLength i + 1)) := by
      exact Nat.lt_succ_of_le before
    exact (ne_of_lt (D.step_increasing i smaller)) indices
  · rw [dite_eq_right next]
    intro equal
    rcases (D.rawPlan i).exit_classification with previous | exceptional
    · have source := (D.ordinary (D.step i origin)).property.1.2
      rw [equal] at source
      have target := previous.2
      omega
    · exact (D.ordinary (D.step i origin)).property.2 (equal ▸ exceptional)

omit [Fintype K] in
theorem exceptional_heights (i : Fin D.exceptionalCount) :
    height ((F.clusterLinkSystem cluster).left (D.exceptionalExit i).link) = d + 1 ∧
      height ((F.clusterLinkSystem cluster).right (D.exceptionalExit i).link) = d := by
  constructor
  · change height (cluster (F.source (D.exceptionalExit i).link)) = d + 1
    rw [(D.exceptionalExit i).source_cluster]
    exact (D.exceptional i).property.1.2
  · exact (D.exceptionalExit i).target_layer.2

theorem exceptionalWalk_descending (i : Fin D.exceptionalCount) :
    (D.exceptionalWalk i).Descending height := by
  have heights := D.exceptional_heights i
  simp only [exceptionalWalk, SelectedLinkWalk.Descending,
    SelectedLinkWalk.allSteps_cast, SelectedLinkWalk.AllSteps, and_true]
  exact Or.inr (by omega)

theorem stopExit_descending (stop : K)
    (classified : F.AtLayer bucket cluster root d stop ∨
      F.ExceptionalInLayer bucket cluster price hp root d stop) :
    (D.stopExit stop classified).walk.Descending height := by
  let valid := fun exit : D.StopExit stop => exit.walk.Descending height
  change valid (D.stopExit stop classified)
  unfold stopExit
  split_ifs with previous
  · dsimp only [valid]
    apply (SelectedLinkWalk.allSteps_cast _ _ _ _).mpr
    trivial
  · dsimp only [valid]
    apply (SelectedLinkWalk.allSteps_cast _ _ _ _).mpr
    exact D.exceptionalWalk_descending (D.exceptional.symm ⟨stop, classified.resolve_left previous⟩)

theorem layerStepBounds : LayerStepBounds D.plans height := by
  constructor
  · intro i origin current before next
    have source := D.shortcut_source_height i origin current before
    have target := D.shortcut_next_height i origin current before next
    simp only [LayerPlans.shortcutWalk, SelectedLinkWalk.Flat,
      SelectedLinkWalk.allSteps_cast, SelectedLinkWalk.AllSteps, and_true]
    exact source.trans target.symm
  · intro i origin current before
    have source := D.shortcut_source_height i origin current before
    have target := D.shortcut_target_height i origin current before
    simp only [LayerPlans.shortcutWalk, SelectedLinkWalk.Descending,
      SelectedLinkWalk.allSteps_cast, SelectedLinkWalk.AllSteps, and_true]
    rcases target with target | target
    · exact Or.inl (source.trans target.symm)
    · exact Or.inr (source.trans (congrArg (fun n : ℕ => n + 1) target.symm))
  · intro i
    exact D.stopExit_descending _ (D.rawPlan i).exit_classification

omit [Fintype K] in
theorem preselected_exitPrice (e : F.Link) (member : e ∈ D.preselected) :
    SelectedLinkWalk.exitPrice (links := F.clusterLinkSystem cluster) height e = 1 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp member
  obtain ⟨source, target⟩ := D.exceptional_heights i
  have different : height ((F.clusterLinkSystem cluster).left (D.exceptionalExit i).link) ≠
      height ((F.clusterLinkSystem cluster).right (D.exceptionalExit i).link) := by omega
  simp [SelectedLinkWalk.exitPrice, different]

omit [Fintype K] in
theorem preselected_otherPrice (e : F.Link) (member : e ∈ D.preselected) :
    SelectedLinkWalk.otherPrice (links := F.clusterLinkSystem cluster) height e = 0 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp member
  obtain ⟨source, target⟩ := D.exceptional_heights i
  have different : height ((F.clusterLinkSystem cluster).left (D.exceptionalExit i).link) ≠
      height ((F.clusterLinkSystem cluster).right (D.exceptionalExit i).link) := by omega
  simp [SelectedLinkWalk.otherPrice, different]

omit [Fintype K] in
theorem preselected_nonloop (e : F.Link) (member : e ∈ D.preselected) :
    (F.clusterLinkSystem cluster).left e ≠ (F.clusterLinkSystem cluster).right e := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp member
  intro equal
  obtain ⟨source, target⟩ := D.exceptional_heights i
  rw [equal] at source
  omega

theorem exit_routeBounds :
    LayerRouteBounds D.plans (SelectedLinkWalk.exitPrice (links := F.clusterLinkSystem cluster) height) 0 1 := by
  constructor
  · intro i origin current before next
    have equal := (D.shortcut_source_height i origin current before).trans
      (D.shortcut_next_height i origin current before next).symm
    change SelectedLinkWalk.exitPrice (links := F.clusterLinkSystem cluster) height
      (D.shortcut i origin current before) ≤ 0
    simp [SelectedLinkWalk.exitPrice, equal]
  · intro i origin current before last
    let stop := (D.rawPlan i).stopCluster (D.rawPlan i).stops.steps
    by_cases previous : F.AtLayer bucket cluster root d stop
    · have exitZero : (D.plans.exitWalk i).cost
          (SelectedLinkWalk.exitPrice (links := F.clusterLinkSystem cluster) height) = 0 :=
        D.stopExit_cost_of_previous _ (D.rawPlan i).exit_classification previous _
      rw [exitZero, add_zero]
      unfold SelectedLinkWalk.exitPrice
      split_ifs <;> norm_num
    · have exceptional : F.ExceptionalInLayer bucket cluster price hp root d stop :=
        (D.rawPlan i).exit_classification.resolve_left previous
      have target : height ((F.clusterLinkSystem cluster).right (D.shortcut i origin current before)) = d + 1 := by
        rw [D.shortcut_right]
        split_ifs with next
        · exact False.elim (last next)
        · exact exceptional.1.2
      have equal := (D.shortcut_source_height i origin current before).trans target.symm
      have zero : SelectedLinkWalk.exitPrice (links := F.clusterLinkSystem cluster) height
          (D.shortcut i origin current before) = 0 := by
        simp [SelectedLinkWalk.exitPrice, equal]
      change SelectedLinkWalk.exitPrice (links := F.clusterLinkSystem cluster) height
        (D.shortcut i origin current before) + _ ≤ _
      rw [zero, zero_add]
      exact D.exit_cost_le _ 1 (by norm_num)
        (fun e member => (D.preselected_exitPrice e member).le) i

theorem other_routeBounds :
    LayerRouteBounds D.plans (SelectedLinkWalk.otherPrice (links := F.clusterLinkSystem cluster) height) 1 1 := by
  constructor
  · intro i origin current before next
    unfold SelectedLinkWalk.otherPrice
    split_ifs <;> norm_num
  · intro i origin current before last
    have exitZero := D.exit_cost_le (SelectedLinkWalk.otherPrice (links := F.clusterLinkSystem cluster) height)
      0 (le_refl _) (fun e member => (D.preselected_otherPrice e member).le) i
    have shortcut : SelectedLinkWalk.otherPrice (links := F.clusterLinkSystem cluster) height
        (D.plans.shortcut i origin current before) ≤ 1 := by
      unfold SelectedLinkWalk.otherPrice
      split_ifs <;> norm_num
    linarith

theorem exceptional_exitPrice_le (i : Fin D.exceptionalCount) :
    (D.packetLayer.exceptionalExit i).cost
      (SelectedLinkWalk.exitPrice (links := F.clusterLinkSystem cluster) height) ≤ 1 :=
  D.exceptional_cost_le _ 1 (by norm_num)
    (fun e member => (D.preselected_exitPrice e member).le) i

theorem exceptional_otherPrice_le (i : Fin D.exceptionalCount) :
    (D.packetLayer.exceptionalExit i).cost
      (SelectedLinkWalk.otherPrice (links := F.clusterLinkSystem cluster) height) ≤ 1 :=
  (D.exceptional_cost_le _ 0 (le_refl _)
    (fun e member => (D.preselected_otherPrice e member).le) i).trans (by norm_num)

end GeometricLayerData

namespace CoverState
variable [Fintype K] [DecidableEq K] {F} {cluster : C → K}
  (S : F.CoverState cluster) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
  (root : K) (radius : ℕ)

theorem ball_selected_nonloop (mass : K → ℝ) (hm : ∀ c, 0 < mass c) (threshold : ℝ) :
    ∀ e ∈ S.selected price hp root radius mass hm threshold,
      (F.clusterLinkSystem cluster).left e ≠ (F.clusterLinkSystem cluster).right e := by
  apply (S.network price hp root mass hm).selected_property
    (fun e => (F.clusterLinkSystem cluster).left e ≠ (F.clusterLinkSystem cluster).right e)
  · intro d i origin current before
    exact (F.geometricLayerData S.trees cluster price hp root d).shortcut_nonloop i origin current before
  · intro d e member
    exact (F.geometricLayerData S.trees cluster price hp root d).preselected_nonloop e member

theorem ball_route_descending (mass : K → ℝ) (hm : ∀ c, 0 < mass c) (threshold : ℝ)
    (c : {c : K // c ∈ S.ball root radius}) :
    (S.route price hp root radius mass hm threshold c).Descending (S.projection.dist root) := by
  have layered := (S.network price hp root mass hm).finish_layered (threshold := threshold)
    (S.projection.dist root) radius (F.rootLevel cluster S.trees root)
    (fun d => (F.geometricLayerData S.trees cluster price hp root d).layerStepBounds)
    (fun d i => (F.geometricLayerData S.trees cluster price hp root d).exceptionalWalk_descending i)
  have steps := (S.packet price hp root radius mass hm threshold).routing.toWalk_descending
    (S.projection.dist root) layered (S.leaf price hp root radius mass hm threshold c)
  simpa only [route, SelectedLinkWalk.Descending, SelectedLinkWalk.allSteps_cast] using steps

theorem ball_route_exitCount (mass : K → ℝ) (hm : ∀ c, 0 < mass c) (threshold : ℝ)
    (c : {c : K // c ∈ S.ball root radius}) :
    (S.route price hp root radius mass hm threshold c).exitCount (S.projection.dist root) ≤ radius := by
  let weights := SelectedLinkWalk.exitPrice (links := F.clusterLinkSystem cluster) (S.projection.dist root)
  have bounded := (S.network price hp root mass hm).finish_costs (threshold := threshold) radius (F.rootLevel cluster S.trees root)
    weights 0 1 (le_refl _) (by norm_num)
    (fun d => (F.geometricLayerData S.trees cluster price hp root d).exit_routeBounds)
    (fun d i => (F.geometricLayerData S.trees cluster price hp root d).exceptional_exitPrice_le i)
  have bound := (S.packet price hp root radius mass hm threshold).cost_le_of_freeBound
    weights 0 1 (by norm_num) bounded radius
    (S.packet_freeBound price hp root radius mass hm threshold)
    (S.leaf price hp root radius mass hm threshold c)
  have castBound :
      ((S.route price hp root radius mass hm threshold c).exitCount (S.projection.dist root) : ℝ) ≤ radius := by
    rw [SelectedLinkWalk.exitCount_cast, S.route_cost_eq]
    simpa only [zero_mul, zero_add, one_mul] using bound
  exact_mod_cast castBound

theorem ball_route_otherCount (c : {c : K // c ∈ S.ball root radius}) :
    ((S.route price hp root radius (fun _ => 1) (fun _ => by norm_num) φ c).otherCount
      (S.projection.dist root) : ℝ) ≤
        radius + Real.log (Fintype.card K) / Real.log φ := by
  let mass : K → ℝ := fun _ => 1
  have hm : ∀ c, 0 < mass c := fun _ => by norm_num [mass]
  let P := S.packet price hp root radius mass hm φ
  let weights := SelectedLinkWalk.otherPrice (links := F.clusterLinkSystem cluster) (S.projection.dist root)
  have bounded := (S.network price hp root mass hm).finish_costs (threshold := φ) radius (F.rootLevel cluster S.trees root)
    weights 1 1 (by norm_num) (by norm_num)
    (fun d => (F.geometricLayerData S.trees cluster price hp root d).other_routeBounds)
    (fun d i => (F.geometricLayerData S.trees cluster price hp root d).exceptional_otherPrice_le i)
  have unitMass : ∀ terminal : P.tree.Leaf, P.tree.initialMass terminal = 1 := by
    intro terminal
    obtain ⟨c, rfl⟩ := (S.leafEquiv price hp root radius mass hm φ).surjective terminal
    exact S.leaf_mass price hp root radius mass hm φ c
  have bound := P.golden_cost_le unitMass weights 1 1 (by norm_num) (by norm_num)
    bounded radius (S.packet_freeBound price hp root radius mass hm φ)
    (S.leaf price hp root radius mass hm φ c)
  have cardPositive : (0 : ℝ) < (S.ball root radius).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨root, root_mem_bfsBall S.projection root radius⟩
  have logBound := div_le_div_of_nonneg_right
    (Real.log_le_log cardPositive
      (by exact_mod_cast Finset.card_le_univ (S.ball root radius) :
        ((S.ball root radius).card : ℝ) ≤ Fintype.card K))
    (Real.log_pos Real.one_lt_goldenRatio).le
  rw [S.packet_card] at bound
  rw [SelectedLinkWalk.otherCount_cast, S.route_cost_eq]
  change (P.routing.toWalk (S.leaf price hp root radius mass hm φ c)).cost weights ≤ _
  calc
    _ ≤ Real.log ((S.ball root radius).card : ℝ) / Real.log φ + radius := by
      simpa only [one_mul] using bound
    _ ≤ Real.log (Fintype.card K) / Real.log φ + radius := add_le_add logBound (le_refl _)
    _ = _ := add_comm _ _

/-- Lemma 7 for the actual selected link network. Every counted exit is an
actual traversal between different BFS layers, and `Descending` proves that
it advances to the preceding layer. Every remaining traversed link is counted
as an other hop. Their counts partition the route, with no artificial split. -/
theorem classified_ball_routes :
    (∑ e ∈ S.selected price hp root radius (fun _ => 1) (fun _ => by norm_num) φ,
      F.bottleneck price e) ≤
        ∑ c ∈ S.ball root radius, (F.activityNN S.trees cluster price hp c : ℝ) ∧
    ∀ c : {c : K // c ∈ S.ball root radius},
      let route := S.route price hp root radius (fun _ => 1) (fun _ => by norm_num) φ c
      route.UsesOnly (S.selected price hp root radius (fun _ => 1) (fun _ => by norm_num) φ) ∧
      route.AllSteps ((F.clusterLinkSystem cluster).selectedGraph
        (S.selected price hp root radius (fun _ => 1) (fun _ => by norm_num) φ)).Adj ∧
      route.Descending (S.projection.dist root) ∧
      route.exitCount (S.projection.dist root) ≤ radius ∧
      (route.otherCount (S.projection.dist root) : ℝ) ≤
        radius + Real.log (Fintype.card K) / Real.log φ ∧
      route.exitCount (S.projection.dist root) + route.otherCount (S.projection.dist root) = route.length := by
  refine ⟨S.selected_buying price hp root radius _ _ φ, ?_⟩
  intro c
  exact ⟨S.route_supported price hp root radius _ _ φ c,
    SelectedLinkWalk.allSteps_selectedGraph _ _
      (S.route_supported price hp root radius _ _ φ c)
      (S.ball_selected_nonloop price hp root radius _ _ φ),
    S.ball_route_descending price hp root radius _ _ φ c,
    S.ball_route_exitCount price hp root radius _ _ φ c,
    S.ball_route_otherCount price hp root radius c,
    SelectedLinkWalk.classifiedCount_eq_length _ _⟩

#print axioms classified_ball_routes

end CoverState
end TreeFamily
end
end BuyAtBulkTight.Spanner
