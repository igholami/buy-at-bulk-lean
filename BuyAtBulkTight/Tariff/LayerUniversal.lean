import BuyAtBulkTight.Tariff.LayerCloning
import BuyAtBulkTight.Tariff.ProjectionTransfer
import BuyAtBulkTight.Tariff.UniformLaw

/-!
# One law for all tariffs on the actual layer instance

The two marginal assumptions in these theorems are precisely the opening
and traffic marginals of the constructed `layerLP`.  No property of a
tariff enters the choice of the law or the projected routing.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace BuyAtBulkTight.Tariff.LayerCloning
open BuyAtBulkTight.Rounding
open scoped BigOperators

variable {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
  {h : ℕ} {G : SimpleGraph (V ⊕ T)} {Q : Fin h → Type*}
  (f : FinitePathLP G (Fin h) Q)

def copySource (i : Fin h) : Sigma (Fiber (V := V) (T := T) h) := ⟨f.source i, anchor (f.source i)⟩
def copyTarget (i : Fin h) : Sigma (Fiber (V := V) (T := T) h) := ⟨f.target i, anchor (f.target i)⟩

abbrev Routing := ∀ i, (cloneGraph G (Fiber h)).Path (copySource f i) (copyTarget f i)

def projectRouting (route : Routing f) (i : Fin h) : G.Path (f.source i) (f.target i) :=
  projectPath G (Fiber h) (route i)

variable (demand : Fin h → ℝ) (hd : ∀ i, 0 < demand i)
  {Ω : Type*} [Fintype Ω] (law : FiniteLaw Ω) (routes : Ω → Routing f)

def copyTraffic (v : V) (j : ThroughputLayers.Copy h) (ω : Ω) : ℝ :=
  rawLoad G (Fiber h) (copySource f) (copyTarget f) (routes ω) demand (.inl v) j

def projectedTraffic (v : V) (ω : Ω) : ℝ :=
  projectedLoad G (Fiber h) (copySource f) (copyTarget f) (routes ω) demand (.inl v)

theorem layer_load_nonneg (v : V) (j : ThroughputLayers.Copy h) :
    0 ≤ (layers f demand hd v).copyLoad j := by
  cases j with
  | none => exact le_rfl
  | some j => exact ((layers f demand hd v).load_pos j.isLt).le

theorem layer_load_le_total (v : V) (j : ThroughputLayers.Copy h) :
    (layers f demand hd v).copyLoad j ≤ ∑ i, demand i := by
  cases j with
  | none => exact Finset.sum_nonneg (fun i _ => (hd i).le)
  | some j =>
      have bound := (layers f demand hd v).load_le_total j.isLt
      simpa only [ThroughputLayers.copyLoad, layers_total] using bound

theorem universal_concave (K : ℝ) (hK : 0 ≤ K)
    (support : ∀ v j, law.positive (copyTraffic f demand routes v j) ≤ K * (layers f demand hd v).copyWidth j)
    (mean : ∀ v j, law.expect (copyTraffic f demand routes v j) ≤
      (K * (layers f demand hd v).copyWidth j) * (layers f demand hd v).copyLoad j)
    (v : V) {C : ℝ → ℝ} (h0 : C 0 = 0)
    (mono : MonotoneOn C (Set.Icc 0 (∑ i, demand i)))
    (concave : ConcaveOn ℝ (Set.Icc 0 (∑ i, demand i)) C) :
    law.expect (C ∘ projectedTraffic f demand routes v) ≤ K * (layers f demand hd v).payment C := by
  have bound := concave_projection_transfer G (Fiber h) (copySource f) (copyTarget f) routes demand
    anchor (fun i => (hd i).le) law (.inl v) (layers f demand hd v).copyWidth
    (layers f demand hd v).copyLoad K hK (layers f demand hd v).copyWidth_nonneg
    (layer_load_nonneg f demand hd v) (layer_load_le_total f demand hd v)
    (support v) (mean v) h0 mono concave
  calc
    _ ≤ K * ∑ j : ThroughputLayers.Copy h, (layers f demand hd v).copyWidth j *
        C ((layers f demand hd v).copyLoad j) := bound
    _ = _ := congrArg (fun x => K * x) ((layers f demand hd v).copy_payment C)

theorem universal_subadditive (K : ℝ)
    (support : ∀ v j, law.positive (copyTraffic f demand routes v j) ≤ K * (layers f demand hd v).copyWidth j)
    (mean : ∀ v j, law.expect (copyTraffic f demand routes v j) ≤
      (K * (layers f demand hd v).copyWidth j) * (layers f demand hd v).copyLoad j)
    (v : V) {C : ℝ → ℝ} (h0 : C 0 = 0)
    (mono : MonotoneOn C (Set.Icc 0 (∑ i, demand i)))
    (subadditive : SubadditiveOn (∑ i, demand i) C) :
    law.expect (C ∘ projectedTraffic f demand routes v) ≤ (2 * K) * (layers f demand hd v).payment C := by
  have scale_pos : ∀ j : ThroughputLayers.Copy h,
      (layers f demand hd v).copyWidth j = 0 ∨ 0 < (layers f demand hd v).copyLoad j := by
    intro j
    cases j with
    | none => exact Or.inl rfl
    | some j => exact Or.inr ((layers f demand hd v).load_pos j.isLt)
  have bound := subadditive_projection_transfer G (Fiber h) (copySource f) (copyTarget f) routes demand
    anchor (fun i => (hd i).le) law (.inl v) (layers f demand hd v).copyWidth
    (layers f demand hd v).copyLoad K (layer_load_le_total f demand hd v) scale_pos
    (support v) (mean v) h0 mono subadditive
  calc
    _ ≤ (2 * K) * ∑ j : ThroughputLayers.Copy h, (layers f demand hd v).copyWidth j *
        C ((layers f demand hd v).copyLoad j) := bound
    _ = _ := congrArg (fun x => (2 * K) * x) ((layers f demand hd v).copy_payment C)

end BuyAtBulkTight.Tariff.LayerCloning
