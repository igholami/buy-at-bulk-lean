import BuyAtBulkTight.Spanner.BucketRouting

set_option autoImplicit false

namespace BuyAtBulkTight.Tradeoff
open Spanner
noncomputable section
attribute [local instance] Classical.propDecidable
variable {C K : Type} [Fintype K] [DecidableEq K] (F : TreeFamily C) (cluster : C → K)
  (bucket : Finset (Fin F.count)) (price : C → ℝ) (hp : ∀ c, 0 ≤ price c)
  (root : K) (mass : K → ℝ) (hm : ∀ c, 0 < mass c)
  (effective : F.Link → ℝ) (W : ℝ) (hW : 0 ≤ W)
  (full : ∀ e : F.Link, e.1 ∈ bucket → effective e ≤ 5*W)

include hW full

theorem general_layer_bounds (d : ℕ) :
    LayerRouteBounds ((F.geometricNetwork cluster bucket price hp root mass hm).layer d).plans
      effective (5*W) (10*W) := by
  let D := F.geometricLayerData bucket cluster price hp root d
  have h := D.routeBounds effective (5*W) (by positivity)
    (fun e he => (full e he).trans (by nlinarith)) (fun e he _ => full e he)
  have he : 2*(5*W) = 10*W := by ring
  rw [he] at h
  exact h

theorem general_exceptional_bound (d : ℕ)
    (i : Fin ((F.geometricNetwork cluster bucket price hp root mass hm).exceptionalCount d)) :
    (((F.geometricNetwork cluster bucket price hp root mass hm).layer d).exceptionalExit i).cost effective ≤
      10*W := by
  let D := F.geometricLayerData bucket cluster price hp root d
  have h := D.exceptional_cost_le effective (5*W) (by positivity)
    (fun e he => full e (D.preselected_in_bucket e he)) i
  exact h.trans (by linarith)

end
end BuyAtBulkTight.Tradeoff
