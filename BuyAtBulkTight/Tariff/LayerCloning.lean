import BuyAtBulkTight.Tariff.CloneLP
import BuyAtBulkTight.Tariff.SortedLayers

/-!
# The actual throughput-layer clone instance

The vertices are divided into ordinary vertices and private terminals.
Every ordinary vertex receives its explicitly sorted throughput layers;
each private terminal keeps its unique copy.  The resulting path LP is
constructed from the original LP, with no feasibility assumption on the
new paths.  Its copy openings and commodity throughputs are exactly the
layer widths prescribed in the paper.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace BuyAtBulkTight.Tariff.LayerCloning

open BuyAtBulkTight.Rounding BuyAtBulkTight.Packing
open scoped BigOperators

variable {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
  {h : ℕ} {G : SimpleGraph (V ⊕ T)} {P : Fin h → Type*}

def Fiber (h : ℕ) : V ⊕ T → Type
  | .inl _ => ThroughputLayers.Copy h
  | .inr _ => PUnit

instance (x : V ⊕ T) : Fintype (Fiber h x) := by cases x <;> dsimp [Fiber] <;> infer_instance
instance (x : V ⊕ T) : DecidableEq (Fiber h x) := by cases x <;> dsimp [Fiber] <;> infer_instance

def anchor : ∀ x : V ⊕ T, Fiber h x
  | .inl _ => none
  | .inr _ => PUnit.unit

variable (f : FinitePathLP G (Fin h) P) (demand : Fin h → ℝ) (hd : ∀ i, 0 < demand i)

def throughput {W I : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    {Q : I → Type*} (g : FinitePathLP H I Q) (i : I) (v : W) : ℝ :=
  resourceLoad (g.paths i) (g.flow i) (fun p => (g.path i p).val.support.toFinset) v

theorem throughput_nonneg (i : Fin h) (v : V ⊕ T) : 0 ≤ throughput f i v :=
  resourceLoad_nonneg _ _ _ (f.flow_nonneg i) v

theorem throughput_le_one (i : Fin h) (v : V ⊕ T) : throughput f i v ≤ 1 :=
  (f.capacity i v).trans (f.opening_le_one v)

def layers (v : V) : ThroughputLayers h :=
  sortedLayers (fun i => throughput f i (.inl v)) demand
    (fun i => throughput_nonneg f i _) (fun i => throughput_le_one f i _) hd

def rank (v : V) : Equiv.Perm (Fin h) :=
  (descendingOrder (fun i => throughput f i (.inl v))).symm

theorem layers_throughput (v : V) (i : Fin h) :
    (layers f demand hd v).throughput (rank f v i).val = throughput f i (.inl v) :=
  sortedLayers.throughput_rank _ _ _ _ _ i

theorem layers_demand (v : V) (i : Fin h) :
    (layers f demand hd v).demand (rank f v i).val = demand i :=
  sortedLayers.demand_rank _ _ _ _ _ i

theorem layers_total (v : V) : demandPrefix (layers f demand hd v).demand h = ∑ i, demand i :=
  sortedLayers.total_demand _ _ _ _ _

def proportions (i : Fin h) : ∀ x : V ⊕ T, Fiber h x → ℝ
  | .inl v => (layers f demand hd v).proportions (rank f v i)
  | .inr _ => fun _ => 1

def opening : Sigma (Fiber (V := V) (T := T) h) → ℝ
  | ⟨.inl v, j⟩ => (layers f demand hd v).copyWidth j
  | ⟨.inr _, _⟩ => 1

theorem proportions_nonneg (i : Fin h) (x : V ⊕ T) (j : Fiber h x) :
    0 ≤ proportions f demand hd i x j := by
  cases x with
  | inl v => exact (layers f demand hd v).proportions_nonneg _ _
  | inr t => exact zero_le_one

theorem proportions_total (i : Fin h) (x : V ⊕ T) :
    (∑ j, proportions f demand hd i x j) = 1 := by
  cases x with
  | inl v => exact (layers f demand hd v).proportions_total _
  | inr t =>
      change (∑ _j : PUnit, (1 : ℝ)) = 1
      simp

theorem opening_nonneg (a : Sigma (Fiber (V := V) (T := T) h)) : 0 ≤ opening f demand hd a := by
  rcases a with ⟨v | t, j⟩
  · exact (layers f demand hd v).copyWidth_nonneg j
  · exact zero_le_one

theorem opening_le_one (a : Sigma (Fiber (V := V) (T := T) h)) : opening f demand hd a ≤ 1 := by
  rcases a with ⟨v | t, j⟩
  · exact (layers f demand hd v).copyWidth_le_one j
  · exact le_rfl

theorem copy_capacity (i : Fin h) (x : V ⊕ T) (j : Fiber h x) :
    proportions f demand hd i x j * throughput f i x ≤ opening f demand hd ⟨x,j⟩ := by
  cases x with
  | inl v =>
      change (layers f demand hd v).proportions (rank f v i) j * throughput f i (.inl v) ≤ _
      rw [← layers_throughput f demand hd v i]
      erw [ThroughputLayers.proportions_usage]
      exact (layers f demand hd v).copyUsage_le_width _ _
  | inr t =>
      simpa only [proportions, opening, one_mul] using throughput_le_one f i (.inr t)

variable (private_source : ∀ i, ∃ t, f.source i = Sum.inr t)
  (private_target : ∀ i, ∃ t, f.target i = Sum.inr t)

include private_source in
theorem source_singleton (i : Fin h) : Subsingleton (Fiber h (f.source i)) := by
  obtain ⟨t, ht⟩ := private_source i
  rw [ht]
  exact inferInstanceAs (Subsingleton PUnit)

include private_target in
theorem target_singleton (i : Fin h) : Subsingleton (Fiber h (f.target i)) := by
  obtain ⟨t, ht⟩ := private_target i
  rw [ht]
  exact inferInstanceAs (Subsingleton PUnit)

def layerLP : FinitePathLP (cloneGraph G (Fiber h)) (Fin h)
    (fun i => P i × (∀ x : V ⊕ T, Fiber h x)) :=
  clonedLP f anchor (source_singleton f private_source) (target_singleton f private_target)
    (proportions f demand hd) (proportions_nonneg f demand hd) (proportions_total f demand hd)
    (opening f demand hd) (opening_nonneg f demand hd) (opening_le_one f demand hd)
    (copy_capacity f demand hd)

/-- The lifted simple-path flow attains each layer's prescribed usage
exactly, before any integral routing is chosen. -/
theorem layerLP_throughput (i : Fin h) (v : V) (j : ThroughputLayers.Copy h) :
    throughput (layerLP f demand hd private_source private_target) i ⟨Sum.inl v,j⟩ =
      (layers f demand hd v).copyUsage (rank f v i) j := by
  change resourceLoad (clonePaths (J := Fiber h) f i) (cloneFlow f (proportions f demand hd) i)
    (fun a => (clonePath f anchor (source_singleton f private_source)
      (target_singleton f private_target) i a).val.support.toFinset) ⟨Sum.inl v,j⟩ = _
  rw [cloneFlow_load f anchor (source_singleton f private_source) (target_singleton f private_target)
    (proportions f demand hd) (proportions_total f demand hd)]
  change (layers f demand hd v).proportions (rank f v i) j * throughput f i (.inl v) = _
  rw [← layers_throughput f demand hd v i, ThroughputLayers.proportions_usage]

theorem layerLP_fractional_load (v : V) (j : ThroughputLayers.Copy h) :
    (∑ i, demand i * throughput (layerLP f demand hd private_source private_target) i ⟨Sum.inl v,j⟩) =
      (layers f demand hd v).copyWidth j * (layers f demand hd v).copyLoad j := by
  simp_rw [layerLP_throughput]
  calc
    _ = ∑ i : Fin h, (layers f demand hd v).demand (rank f v i).val *
        (layers f demand hd v).copyUsage (rank f v i) j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [layers_demand]
    _ = ∑ i : Fin h, (layers f demand hd v).demand i.val * (layers f demand hd v).copyUsage i j :=
      Equiv.sum_comp (rank f v) (fun i : Fin h =>
        (layers f demand hd v).demand i.val * (layers f demand hd v).copyUsage i j)
    _ = _ := (layers f demand hd v).copy_fractional_load j

end BuyAtBulkTight.Tariff.LayerCloning
