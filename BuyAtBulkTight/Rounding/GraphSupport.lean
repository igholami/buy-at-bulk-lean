import BuyAtBulkTight.Rounding.GraphInput
import BuyAtBulkTight.Rounding.GraphProjectionSupport
import BuyAtBulkTight.Rounding.SupportedOutput

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace BuyAtBulkTight.Rounding.GraphBridge
open BuyAtBulk BuyAtBulk.NodeReduction
open scoped BigOperators
local instance (D : GraphData) : DecidableEq (NodeReduction.Vertex D) := Classical.decEq _

def OriginalSourceSupported (D : GraphData) (f : D.toInstance.FractionalSolution)
    (routing : D.toInstance.IntegralRouting) : Prop :=
  (∀ i v, v ∈ (D.decode (routing.path i)).2.val.support →
    ∃ j p, 0 < f.flow j p ∧ v ∈ (D.decode p).2.val.support) ∧
  (∀ i e, e ∈ (D.decode (routing.path i)).2.val.edges →
    ∃ j p, 0 < f.flow j p ∧ e ∈ (D.decode p).2.val.edges)

theorem nodeInput_positive_path (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (i : Fin D.requestCount)
    (path : (graph D).Path (.leaf i false) (.leaf i true))
    (hpos : 0 < (nodeInput D f hf).flow i path) :
    ∃ p, 0 < f.flow i p ∧
      (liftPath D (D.decode p).1 (D.decode p).2).val.support = path.val.support := by
  have hpq : (0:ℚ) < (liftSolution D f).flow i ((reduced D).encode i path) := by
    change (0:ℝ) < ((liftSolution D f).flow i ((reduced D).encode i path) : ℝ) at hpos
    exact_mod_cast hpos
  change 0 < ∑ p, if liftCode D p = (reduced D).encode i path then f.flow i p else 0 at hpq
  have hex : ∃ p, liftCode D p = (reduced D).encode i path ∧ 0 < f.flow i p := by
    by_contra hn
    have hsum : (∑ p, if liftCode D p = (reduced D).encode i path then f.flow i p else 0) ≤ 0 := by
      apply Finset.sum_nonpos
      intro p _
      split_ifs with he
      · exact le_of_not_gt (fun hp => hn ⟨p,he,hp⟩)
      · exact le_rfl
    exact (not_lt_of_ge hsum) hpq
  obtain ⟨p,he,hp⟩ := hex
  have hd := congrArg (reduced D).decode he
  simp only [liftCode,GraphData.decode_encode] at hd
  exact ⟨p,hp,congrArg (fun q : (reduced D).TaggedPath => q.2.val.support) hd⟩

theorem nodeInput_positive_original (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (v : D.Vertex)
    (hv : Vertex.original v ∈ (nodeInput D f hf).positiveVertices) :
    ∃ j p, 0 < f.flow j p ∧ v ∈ (D.decode p).2.val.support := by
  obtain ⟨j,path,_,hflow,hv⟩ := hv
  obtain ⟨p,hp,hsupport⟩ := nodeInput_positive_path D f hf j path hflow
  change Vertex.original v ∈ path.val.support at hv
  erw [← hsupport] at hv
  exact ⟨j,p,hp,(liftPath_original_mem D (D.decode p).1 (D.decode p).2 v).mp hv⟩

theorem nodeInput_positive_edge (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (e : Sym2 D.Vertex)
    (he : Vertex.edge e ∈ (nodeInput D f hf).positiveVertices) :
    ∃ j p, 0 < f.flow j p ∧ e ∈ (D.decode p).2.val.edges := by
  obtain ⟨j,path,_,hflow,he⟩ := he
  obtain ⟨p,hp,hsupport⟩ := nodeInput_positive_path D f hf j path hflow
  change Vertex.edge e ∈ path.val.support at he
  erw [← hsupport] at he
  exact ⟨j,p,hp,(liftPath_edge_mem D (D.decode p).1 (D.decode p).2 e).mp he⟩

theorem projectOutput_decode (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (out : IntegralOutput (nodeInput D f hf)) (i : Fin D.requestCount) :
    D.decode ((projectOutput D f hf out).path i) = ⟨i,projectPath D i (out.path i)⟩ := by
  change D.decode (D.encode _ (projectPath D _
    ((reduced D).decode ((reduced D).encode i (out.path i))).2)) = _
  erw [GraphData.decode_encode, GraphData.decode_encode]

theorem projectOutput_sourceSupported (D : GraphData) (f : D.toInstance.FractionalSolution)
    (hf : D.toInstance.Feasible f) (out : IntegralOutput (nodeInput D f hf))
    (hs : out.SourceSupported) : OriginalSourceSupported D f (projectOutput D f hf out) := by
  constructor
  · intro i v hv
    rw [projectOutput_decode] at hv
    have hm := (projectPath_original_mem D i (out.path i) v).mp hv
    exact nodeInput_positive_original D f hf v (hs.1 _ (out.supported i _ hm))
  · intro i e he
    rw [projectOutput_decode] at he
    have hm := (projectPath_edge_mem D i (out.path i) e).mp he
    exact nodeInput_positive_edge D f hf e (hs.1 _ (out.supported i _ hm))

#print axioms projectOutput_sourceSupported

end BuyAtBulkTight.Rounding.GraphBridge
