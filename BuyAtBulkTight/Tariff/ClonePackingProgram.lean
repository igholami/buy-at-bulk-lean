import BuyAtBulkTight.Tariff.ClonePackingLoop

/-! A fixed, charged packing program traverses every ordinary clone. It
copies actual source coordinates, retains both complete output arrays, and
leaves all original flow/terminal inputs outside those arrays unchanged. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.ClonePacking
open OAI.Optimization.LinearProgramming RAM RAM.Block
open CloneAssembly GraphCoordinates

structure Parameters (V h T : ℕ) (m : Memory ℚ) : Prop where
  vertices : m.index 1 = V
  commodities : m.index 2 = h
  nodes : m.index 16 = nodesBase V h T
  proportions : m.index 17 = qBase V h T
  clones : m.index 18 = CloneAssembly.clones V h T

theorem initial_invariant {V h T B : ℕ} {z : Fin V → Fin h → ℚ} {source initial : Memory ℚ}
    (stable : Stable V h B source initial) (params : Parameters V h T initial) (positive : 0 < h) :
    Invariant T z B source initial (count V h) (gridInitialized .product initial) := by
  refine ⟨⟨stable.safe, stable.original⟩, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ _ => rfl, ?_⟩
  · simp [gridInitialized,Memory.putIndex]
  · simpa [gridInitialized,Memory.putIndex] using positive
  · simp [gridInitialized,Memory.putIndex]
  · simpa [gridInitialized,Memory.putIndex] using params.vertices
  · simpa [gridInitialized,Memory.putIndex] using params.commodities
  · simp [gridInitialized,Memory.putIndex,params.commodities]
  · simpa [gridInitialized,Memory.putIndex,rows] using params.commodities
  · simpa [gridInitialized,Memory.putIndex] using params.nodes
  · simpa [gridInitialized,Memory.putIndex] using params.proportions
  · simpa [gridInitialized,Memory.putIndex] using params.clones
  · simp [gridInitialized,Memory.putIndex]
  · simp [gridInitialized,Memory.putIndex]
  · simp [gridInitialized,Memory.putIndex,RectCounter.rank]
  · intro v i j impossible
    simp only [Nat.sub_self,Nat.not_lt_zero] at impossible

def loop : Block := .loop (.addrLT 0 1) step

theorem loop_correct {V h T B A : ℕ} {z : Fin V → Fin h → ℚ} {source initial : Memory ℚ}
    (values : GraphClone.Output z source) (stable : Stable V h B source initial)
    (params : Parameters V h T initial)
    (bounds : V ≤ A ∧ h+1 ≤ A ∧ nodesBase V h T ≤ A ∧ qBase V h T ≤ A ∧ CloneAssembly.clones V h T ≤ A)
    (positive : 0 < h) :
    ∃ cost final, Eval (Bounded B) loop (gridInitialized .product initial) cost final ∧
      cost ≤ count V h*(headerBound A+13)+1 ∧ Invariant T z B source initial 0 final := by
  let I := Invariant T z B source initial
  have zero (s : Memory ℚ) (inv : I 0 s) : (Cond.addrLT 0 1).test s = false := by
    have finished : s.index 0 = V := by
      by_contra different
      have smaller : s.index 0 < V := by have := inv.vertex_le; omega
      have inside := RectCounter.rank_lt smaller inv.row_lt inv.copy_lt
      rw [inv.cursor,Nat.sub_zero] at inside
      exact Nat.lt_irrefl _ inside
    simp only [Cond.test,finished,inv.vertices,lt_self_iff_false,decide_false]
  have active (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) : (Cond.addrLT 0 1).test s = true := by
    have before : RectCounter.rank h (h+1) (s.index 0) (s.index 3) (s.index 4) < V*h*(h+1) := by
      rw [inv.cursor]
      change count V h-(n+1) < count V h
      have := inv.remaining_le
      omega
    have small := RectCounter.vertex_lt_of_rank_lt before
    simpa only [Cond.test,inv.vertices,decide_eq_true_eq] using small
  have each (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) :
      ∃ cost final, Eval (Bounded B) step s cost final ∧ cost ≤ headerBound A+11 ∧ I n final :=
    inv.next values bounds
  obtain ⟨cost, final, run, time, done⟩ := Tape.loop_down (safe := Bounded B) (.addrLT 0 1) step I
    (headerBound A+11) (fun _ inv => inv.stable.safe) zero active each (count V h)
    (gridInitialized .product initial) (initial_invariant stable params positive)
  refine ⟨cost,final,run,?_,done⟩
  have equal : 1+(2+(headerBound A+11))*count V h = count V h*(headerBound A+13)+1 := by ring
  rwa [equal] at time

def body : Block := .seq (gridInit .product) (.branch (.addrLT 10 11) loop .skip)
def instructionBound (V h A : ℕ) : ℕ := count V h*(headerBound A+13)+10

theorem body_correct {V h T B A : ℕ} {z : Fin V → Fin h → ℚ} {source initial : Memory ℚ}
    (values : GraphClone.Output z source) (stable : Stable V h B source initial)
    (params : Parameters V h T initial)
    (bounds : V ≤ A ∧ h+1 ≤ A ∧ nodesBase V h T ≤ A ∧ qBase V h T ≤ A ∧ CloneAssembly.clones V h T ≤ A) :
    ∃ cost final, Eval (Bounded B) body initial cost final ∧ cost+1 ≤ instructionBound V h A ∧
      (∀ (v : Fin V) (i : Fin h) (j : Fin (h+1)),
        final.data (qAddress V h T i (ordinaryClone (T := T) v j)) = RationalCopies.proportion (z v) i (copyAt j) ∧
        final.data (CloneAssembly.nodeAddress V h T i (ordinaryClone (T := T) v j)) =
          RationalCopies.proportion (z v) i (copyAt j)*z v i) ∧
      (∀ k, 1 ≤ k → (k < nodesBase V h T ∨ flowBase V h T ≤ k) → final.data k = initial.data k) ∧
      Parameters V h T final ∧ final.index 5 = initial.index 5 ∧ final.index 19 = initial.index 19 ∧
      Stable V h B source final := by
  have init := gridInit_correct .product initial B stable.safe
  by_cases positive : 0 < h
  · have test : (Cond.addrLT 10 11).test (gridInitialized .product initial) = true := by
      simp [Cond.test,gridInitialized,Memory.putIndex,params.commodities,rows,positive]
    obtain ⟨cost,final,run,time,inv⟩ := loop_correct values stable params bounds positive
    refine ⟨6+(1+cost+1),final,init.seq (.branchTrue test run),by unfold instructionBound; omega,
      ?_,inv.data_frame,⟨inv.vertices,inv.commodities,inv.nodes_base,inv.q_base,inv.clone_count⟩,
      inv.saved_count,inv.saved_terminal_base,inv.stable⟩
    intro v i j
    apply inv.output
    simpa only [Nat.sub_zero,count] using RectCounter.rank_lt v.isLt i.isLt j.isLt
  · have empty : h = 0 := by omega
    have test : (Cond.addrLT 10 11).test (gridInitialized .product initial) = false := by
      simp [Cond.test,gridInitialized,Memory.putIndex,params.commodities,rows,empty]
    refine ⟨7,gridInitialized .product initial,init.seq (.branchFalse test (.skip init.safe_end)),
      by unfold instructionBound; omega,?_,fun _ _ _ => rfl,?_,?_,?_,⟨stable.safe,stable.original⟩⟩
    · intro v i
      have impossible := i.isLt
      omega
    · refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [gridInitialized,Memory.putIndex,params.vertices,
        params.commodities,params.nodes,params.proportions,params.clones]
    · simp [gridInitialized,Memory.putIndex]
    · simp [gridInitialized,Memory.putIndex]

theorem instructionBound_polynomial {V h A : ℕ} (vertices : V ≤ A) (commodities : h+1 ≤ A) :
    instructionBound V h A ≤ 2000000*(A+1)^8 := by
  have entriesBound : count V h ≤ (A+1)^3 := by
    have bound := Nat.mul_le_mul (Nat.mul_le_mul (show V ≤ A+1 by omega)
      (show h ≤ A+1 by omega)) (show h+1 ≤ A+1 by omega)
    simpa only [count,pow_succ,pow_zero,Nat.one_mul] using bound
  have one : 1 ≤ (A+1)^5 := Nat.one_le_pow 5 _ (by omega)
  have high : 1 ≤ (A+1)^8 := Nat.one_le_pow 8 _ (by omega)
  have perEntry : headerBound A+13 ≤ 1000013*(A+1)^5 := by unfold headerBound; omega
  have product := Nat.mul_le_mul entriesBound perEntry
  have equal : (A+1)^3*(1000013*(A+1)^5) = 1000013*(A+1)^8 := by ring
  rw [equal] at product
  unfold instructionBound
  omega

end BuyAtBulkTight.Tariff.RationalMachine.ClonePacking

#print axioms BuyAtBulkTight.Tariff.RationalMachine.ClonePacking.body_correct
#print axioms BuyAtBulkTight.Tariff.RationalMachine.ClonePacking.instructionBound_polynomial
