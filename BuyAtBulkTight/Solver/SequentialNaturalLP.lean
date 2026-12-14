import BuyAtBulkTight.Solver.SequentialScaling
import BuyAtBulk.EdgeOnlyGap.Items.NaturalLPScalarOptimum

set_option autoImplicit false

/-! Exact correspondence between the original natural LP over real path flows
and the sequential solver's finite resource model. Allowed paths are a subtype;
forbidden-path coordinates are explicitly restored as zero. -/
noncomputable section
namespace BuyAtBulkTight.Solver.Sequential.NaturalLP
open BuyAtBulk BuyAtBulk.EdgeOnlyGap
open scoped BigOperators

variable (I : Instance)

abbrev Allowed (i : Fin I.requestCount) :=
  {p : Fin I.pathCount // I.allowed i p = true}

def system : ResourceSystem (Fin I.resourceCount) I.requestCount (Allowed I) where
  uses := fun _ p => I.uses p.val
  buying := fun v => (I.buying v : ℝ)
  rental := fun i v => (I.demand i : ℝ)*(I.length v : ℝ)
  buying_nonneg := fun v => by exact_mod_cast I.buying_nonneg v
  rental_nonneg := fun i v => mul_nonneg (by exact_mod_cast (I.demand_pos i).le)
    (by exact_mod_cast I.length_nonneg v)

theorem sum_allowed (i : Fin I.requestCount) (g : Fin I.pathCount → ℝ)
    (hzero : ∀ p, I.allowed i p = false → g p = 0) :
    (∑ p : Allowed I i, g p.val) = ∑ p, g p := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun p => I.allowed i p = true)
    (by simp) g]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p _ hp
  have hp' : I.allowed i p = false := by
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Bool.not_eq_true] using hp
  exact hzero p hp'

def extend (i : Fin I.requestCount) (g : Allowed I i → ℝ) (p : Fin I.pathCount) : ℝ :=
  if hp : I.allowed i p = true then g ⟨p,hp⟩ else 0

@[simp] theorem extend_allowed (i : Fin I.requestCount) (g : Allowed I i → ℝ)
    (p : Allowed I i) : extend I i g p.val = g p := by
  simp only [extend,dite_eq_left p.property]

theorem extend_forbidden (i : Fin I.requestCount) (g : Allowed I i → ℝ)
    (p : Fin I.pathCount) (hp : I.allowed i p = false) : extend I i g p = 0 := by
  simp [extend,hp]

theorem sum_extend (i : Fin I.requestCount) (g : Allowed I i → ℝ) :
    (∑ p, extend I i g p) = ∑ p, g p := by
  rw [← sum_allowed I i (extend I i g) (extend_forbidden I i g)]
  simp only [extend_allowed]

theorem allowed_nonempty (f : RealFractionalSolution I) (hf : RealFeasible I f)
    (i : Fin I.requestCount) : Nonempty (Allowed I i) := by
  classical
  by_contra hn
  have hz : ∀ p, f.2 i p = 0 := by
    intro p
    apply hf.2.2.1 i p
    cases he : I.allowed i p
    · rfl
    · exact (hn ⟨⟨p,he⟩⟩).elim
  have hs := hf.2.2.2.1 i
  simp only [hz,Finset.sum_const_zero] at hs
  exact zero_ne_one hs

def toRouting (f : RealFractionalSolution I) (hf : RealFeasible I f) :
    (system I).FractionalRouting where
  flow := fun i => {
    mass := fun p => f.2 i p.val
    nonneg := fun p => hf.2.1 i p.val
    unit := (sum_allowed I i (f.2 i) (hf.2.2.1 i)).trans (hf.2.2.2.1 i) }
  opening := f.1
  opening_nonneg := fun v => (hf.1 v).1
  opening_le_one := fun v => (hf.1 v).2
  capacity := by
    intro i v
    change (∑ p : Allowed I i, if v ∈ I.uses p.val then f.2 i p.val else 0) ≤ f.1 v
    rw [sum_allowed I i (fun p => if v ∈ I.uses p then f.2 i p else 0) (by
      intro p hp
      simp only [hf.2.2.1 i p hp,ite_self])]
    exact hf.2.2.2.2 i v

def toReal (f : (system I).FractionalRouting) : RealFractionalSolution I :=
  (f.opening,fun i => extend I i (f.flow i).mass)

theorem toReal_load (f : (system I).FractionalRouting) (i : Fin I.requestCount)
    (v : Fin I.resourceCount) :
    (∑ p, if v ∈ I.uses p then (toReal I f).2 i p else 0) =
      (system I).load i (f.flow i) v := by
  change (∑ p, if v ∈ I.uses p then extend I i (f.flow i).mass p else 0) = _
  rw [← sum_allowed I i _ (by
    intro p hp
    simp only [extend_forbidden I i _ p hp,ite_self])]
  simp only [extend_allowed]
  rfl

theorem toReal_feasible (f : (system I).FractionalRouting) : RealFeasible I (toReal I f) := by
  refine ⟨fun v => ⟨f.opening_nonneg v,f.opening_le_one v⟩,?_,?_,?_,?_⟩
  · intro i p
    change 0 ≤ extend I i (f.flow i).mass p
    unfold extend
    split
    · exact (f.flow i).nonneg _
    · rfl
  · intro i p hp
    exact extend_forbidden I i _ p hp
  · intro i
    change (∑ p, extend I i (f.flow i).mass p) = 1
    rw [sum_extend]
    exact (f.flow i).unit
  · intro i v
    rw [toReal_load]
    exact f.capacity i v

theorem real_rental_resource (f : RealFractionalSolution I) (i : Fin I.requestCount) :
    (I.demand i : ℝ)*(∑ p, (I.pathLength p : ℝ)*f.2 i p) =
      ∑ v, ((I.demand i : ℝ)*(I.length v : ℝ))*
        (∑ p, if v ∈ I.uses p then f.2 i p else 0) := by
  simp only [Instance.pathLength,Rat.cast_sum,Finset.sum_mul,Finset.mul_sum]
  calc
    _ = ∑ p, ∑ v, if v ∈ I.uses p then
        ((I.demand i : ℝ)*(I.length v : ℝ))*f.2 i p else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> simp

theorem toReal_cost (f : (system I).FractionalRouting) :
    realLPObjective I (toReal I f) = f.cost := by
  unfold realLPObjective ResourceSystem.FractionalRouting.cost
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [real_rental_resource]
  simp_rw [toReal_load]
  rfl

theorem toReal_toRouting (f : RealFractionalSolution I) (hf : RealFeasible I f) :
    toReal I (toRouting I f hf) = f := by
  apply Prod.ext
  · rfl
  funext i p
  change extend I i (fun q : Allowed I i => f.2 i q.val) p = f.2 i p
  unfold extend
  split
  · rfl
  · rename_i hp
    have hp' : I.allowed i p = false := Bool.eq_false_iff.mpr hp
    exact (hf.2.2.1 i p hp').symm

theorem toRouting_cost (f : RealFractionalSolution I) (hf : RealFeasible I f) :
    (toRouting I f hf).cost = realLPObjective I f := by
  rw [← toReal_cost,toReal_toRouting]

/-- The optimizer comparison ranges over every feasible routing in the
sequential resource model, and is equivalent to the original real LP. -/
theorem minimum_iff (f : RealFractionalSolution I) (hf : RealFeasible I f) :
    (∀ g, RealFeasible I g → realLPObjective I f ≤ realLPObjective I g) ↔
    (∀ g : (system I).FractionalRouting, (toRouting I f hf).cost ≤ g.cost) := by
  constructor
  · intro hm g
    rw [toRouting_cost,← toReal_cost]
    exact hm _ (toReal_feasible I g)
  · intro hm g hg
    simpa only [toRouting_cost] using hm (toRouting I g hg)

end BuyAtBulkTight.Solver.Sequential.NaturalLP

#print axioms BuyAtBulkTight.Solver.Sequential.NaturalLP.toReal_feasible
#print axioms BuyAtBulkTight.Solver.Sequential.NaturalLP.toReal_cost
#print axioms BuyAtBulkTight.Solver.Sequential.NaturalLP.minimum_iff
