import BuyAtBulkTight.Rounding.CenterPaths
import BuyAtBulkTight.Rounding.WalkSupport
import BuyAtBulkTight.Spanner.TreeSpannerSpec

/-!
# Concrete output from a supplied spanner routing

The input routing is explicit: this module does not assert existence of a
spanner certificate. It replaces its selected occurrence links by graph
walks, attaches the bottom arms, and erases cycles. The original quantile
labels remain distinct from the labels rounded into spanner buckets.
-/
noncomputable section
namespace BuyAtBulkTight.Rounding

open SimpleGraph BuyAtBulkTight.Spanner TreeFamily
open scoped BigOperators
variable {V C : Type} [DecidableEq V] {G : SimpleGraph V}
variable {representative : C → V} {price allowance : C → ℝ}
    {buying length : V → ℝ} {base : ℝ} {count : ℕ}

/-- Relabeling changes no occurrence, path, candidate, or concrete link. -/
def roundedRequestFamily
    (data : Fin count → RequestCenterData G C representative price allowance buying length base)
    (rounded : Fin count → ℝ) : TreeFamily C :=
  { requestTreeFamily data with label := rounded }

def requestLeft
    (data : Fin count → RequestCenterData G C representative price allowance buying length base)
    (t : Fin count) : Fin (2 * (data t).top + 2) :=
  occurrencePosition (false, ⟨0, Nat.zero_lt_succ _⟩)

def requestRight
    (data : Fin count → RequestCenterData G C representative price allowance buying length base)
    (t : Fin count) : Fin (2 * (data t).top + 2) :=
  occurrencePosition (true, ⟨0, Nat.zero_lt_succ _⟩)

@[simp] theorem requestLeft_center
    (data : Fin count → RequestCenterData G C representative price allowance buying length base)
    (rounded : Fin count → ℝ) (t : Fin count) :
    (roundedRequestFamily data rounded).occurrence t (requestLeft data t) =
      (data t).sourceCenter ⟨0, Nat.zero_lt_succ _⟩ := by
  change (data t).atPosition (occurrencePosition (false, ⟨0, _⟩)) = _
  rw [RequestCenterData.atPosition_occurrence]
  rfl

@[simp] theorem requestRight_center
    (data : Fin count → RequestCenterData G C representative price allowance buying length base)
    (rounded : Fin count → ℝ) (t : Fin count) :
    (roundedRequestFamily data rounded).occurrence t (requestRight data t) =
      (data t).targetCenter ⟨0, Nat.zero_lt_succ _⟩ := by
  change (data t).atPosition (occurrencePosition (true, ⟨0, _⟩)) = _
  rw [RequestCenterData.atPosition_occurrence]
  rfl

/-- Concrete realizations, with their original buying prices and lengths. -/
structure ConcreteLinks (F : TreeFamily C) (representative : C → V)
    (buying length : V → ℝ) (price allowance : C → ℝ) where
  walk : ∀ e : F.Link, G.Walk (representative (F.source e)) (representative (F.target e))
  buying_bound : ∀ e, walkCost buying (walk e) ≤ F.bottleneck price e
  length_bound : ∀ e, walkCost length (walk e) ≤
    allowance (F.source e) + 3 * F.label e.1 + allowance (F.target e)
  sharp_bound : ∀ e,
    (F.bottleneck price e < price (F.source e) ∨ F.bottleneck price e < price (F.target e)) →
      walkCost length (walk e) ≤
        allowance (F.source e) + 2 * F.label e.1 + allowance (F.target e)

def ConcreteLinks.linkLength {F : TreeFamily C}
    (L : ConcreteLinks (G := G) F representative buying length price allowance) (e : F.Link) : ℝ :=
  walkCost length (L.walk e)

/-- The realization object is obtained from the proved occurrence-pair
construction, including the stronger same-side estimate. -/
def requestConcreteLinks
    (data : Fin count → RequestCenterData G C representative price allowance buying length base)
    (rounded : Fin count → ℝ) (hrounded : ∀ t, (data t).label ≤ rounded t)
    (hbase : 0 ≤ base) (hb : ∀ v, 0 ≤ buying v) (hl : ∀ v, 0 ≤ length v)
    (hu : ∀ c, 0 ≤ allowance c) (hfreeb : ∀ c, buying (representative c) = 0)
    (hfreel : ∀ c, length (representative c) = 0) :
    ConcreteLinks (G := G) (roundedRequestFamily data rounded)
      representative buying length price allowance where
  walk e := Classical.choose (requestTreeFamily_links_sharp data hbase hb hl hu hfreeb hfreel e)
  buying_bound e := (Classical.choose_spec
    (requestTreeFamily_links_sharp data hbase hb hl hu hfreeb hfreel e)).1
  length_bound e := by
    have h := (Classical.choose_spec
      (requestTreeFamily_links_sharp data hbase hb hl hu hfreeb hfreel e)).2.1
    change walkCost length _ ≤ allowance ((requestTreeFamily data).source e) +
      3 * rounded e.1 + allowance ((requestTreeFamily data).target e)
    have ht := hrounded e.1
    change _ ≤ allowance _ + 3 * (data e.1).label + allowance _ at h
    apply h.trans
    linarith
  sharp_bound e he := by
    have h := (Classical.choose_spec
      (requestTreeFamily_links_sharp data hbase hb hl hu hfreeb hfreel e)).2.2 he
    change walkCost length _ ≤ allowance ((requestTreeFamily data).source e) +
      2 * rounded e.1 + allowance ((requestTreeFamily data).target e)
    have ht := hrounded e.1
    change _ ≤ allowance _ + 2 * (data e.1).label + allowance _ at h
    apply h.trans
    linarith

namespace RoutingLift
variable
    (data : Fin count → RequestCenterData G C representative price allowance buying length base)
    (rounded : Fin count → ℝ)
    (L : ConcreteLinks (G := G) (roundedRequestFamily data rounded)
      representative buying length price allowance)
    (R : (roundedRequestFamily data rounded).RequestRouting (requestLeft data) (requestRight data))

def centerWalk (t : Fin count) :
    G.Walk (representative ((data t).sourceCenter ⟨0, Nat.zero_lt_succ _⟩))
      (representative ((data t).targetCenter ⟨0, Nat.zero_lt_succ _⟩)) :=
  ((R.route t).realize G representative R.selected (fun e _ => L.walk e) (R.supported t)).copy
    (congrArg representative (requestLeft_center data rounded t))
    (congrArg representative (requestRight_center data rounded t))

def walk (t : Fin count) : G.Walk (data t).source (data t).target :=
  ((data t).sourceArm ⟨0, Nat.zero_lt_succ _⟩).append
    ((centerWalk data rounded L R t).append ((data t).targetArm ⟨0, Nat.zero_lt_succ _⟩).reverse)

def path (t : Fin count) : G.Path (data t).source (data t).target :=
  (walk data rounded L R t).toPath

theorem centerWalk_length (hl : ∀ v, 0 ≤ length v)
    (hfreel : ∀ c, length (representative c) = 0) (t : Fin count) :
    walkCost length (centerWalk data rounded L R t) ≤
      SelectedLinkWalk.cost L.linkLength (R.route t) := by
  unfold centerWalk
  rw [walkCost_copy]
  exact SelectedLinkWalk.realization_cost_le G representative R.selected (fun e _ => L.walk e)
    length hl hfreel L.linkLength (fun _ _ => le_rfl) (R.route t) (R.supported t)

/-- Both endpoint allowances are paid exactly once by the spanner's
augmented-length statement. Only the two quantile labels remain outside. -/
theorem walk_length (hl : ∀ v, 0 ≤ length v)
    (hfreel : ∀ c, length (representative c) = 0) (t : Fin count) :
    walkCost length (walk data rounded L R t) ≤
      2 * (data t).label + R.augmentedLength L.linkLength allowance t := by
  have hleft := (data t).sourceArm_length ⟨0, Nat.zero_lt_succ _⟩
  have hright := (data t).targetArm_length ⟨0, Nat.zero_lt_succ _⟩
  have hcenter := centerWalk_length data rounded L R hl hfreel t
  have hfirst := walkCost_append_le length hl ((data t).sourceArm ⟨0, Nat.zero_lt_succ _⟩)
    ((centerWalk data rounded L R t).append ((data t).targetArm ⟨0, Nat.zero_lt_succ _⟩).reverse)
  have hsecond := walkCost_append_le length hl (centerWalk data rounded L R t)
    ((data t).targetArm ⟨0, Nat.zero_lt_succ _⟩).reverse
  rw [walkCost_reverse] at hsecond
  unfold RequestRouting.augmentedLength
  rw [congrArg allowance (requestLeft_center data rounded t),
    congrArg allowance (requestRight_center data rounded t)]
  change walkCost length (walk data rounded L R t) ≤ _ at hfirst
  linarith

theorem path_length (hl : ∀ v, 0 ≤ length v)
    (hfreel : ∀ c, length (representative c) = 0) (t : Fin count) :
    walkCost length (path data rounded L R t).val ≤
      2 * (data t).label + R.augmentedLength L.linkLength allowance t :=
  (walkCost_toPath_le length hl _).trans (walk_length data rounded L R hl hfreel t)

theorem path_length_of_certificate [Fintype C] (gamma : ℝ)
    (certificate : (roundedRequestFamily data rounded).PathSpannerCertificate
      price allowance L.linkLength gamma (requestLeft data) (requestRight data))
    (hl : ∀ v, 0 ≤ length v) (hfreel : ∀ c, length (representative c) = 0) (t : Fin count) :
    walkCost length (path data rounded L certificate.toRequestRouting t).val ≤
      2 * (data t).label + pathStretch gamma (Fintype.card C) * rounded t :=
  (path_length data rounded L certificate.toRequestRouting hl hfreel t).trans
    (add_le_add le_rfl (certificate.length_bound t))

end RoutingLift
end BuyAtBulkTight.Rounding
