import BuyAtBulkTight.Tariff.RationalProductProgram
import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.RAM.FrameStatic

/-! Uniform address generation for a compact cloned transport coordinate.
Registers 6,7,8 contain the commodity and the two clone indices; 9,10 contain
the original and cloned vertex counts; 11,12,13,14 point to the parent map,
proportion array, original transport array, and destination array.
All address arithmetic is compiled into counted increments/decrements.
Parent vertices are read from the actual retained index-bank array. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine.CloneAddresses
open OAI.Optimization.LinearProgramming
open RAM RAM.Block RAM.Tape RAM.Call

def parentHeaders : HeaderPlan 20 :=
  [(4, .reg 11 + .reg 7), (5, .reg 11 + .reg 8)]

def coordinateHeaders : HeaderPlan 20 :=
  [(0, .reg 12 + .reg 6 * .reg 10 + .reg 7),
   (1, .reg 12 + .reg 6 * .reg 10 + .reg 8),
   (2, .reg 13 + (.reg 6 * .reg 9 + .reg 4) * .reg 9 + .reg 5),
   (3, .reg 14 + (.reg 6 * .reg 10 + .reg 7) * .reg 10 + .reg 8)]

def block : Block := .seq (HeaderPlan.code 20 parentHeaders)
  (.seq (.op (.addrLoad 4 4)) (.seq (.op (.addrLoad 5 5))
    (HeaderPlan.code 20 coordinateHeaders)))

def parentLeft (m : Memory ℚ) : ℕ := m.index (m.index 11 + m.index 7)
def parentRight (m : Memory ℚ) : ℕ := m.index (m.index 11 + m.index 8)

def sourceLeft (m : Memory ℚ) : ℕ := m.index 12 + m.index 6 * m.index 10 + m.index 7
def sourceRight (m : Memory ℚ) : ℕ := m.index 12 + m.index 6 * m.index 10 + m.index 8
def sourceFlow (m : Memory ℚ) : ℕ :=
  m.index 13 + (m.index 6 * m.index 9 + parentLeft m) * m.index 9 + parentRight m
def destination (m : Memory ℚ) : ℕ :=
  m.index 14 + (m.index 6 * m.index 10 + m.index 7) * m.index 10 + m.index 8

def instructionBound (A : ℕ) : ℕ := 200*(A+1)^3

theorem cost_bound (env next : Fin 20 → ℕ) (A : ℕ)
    (first : ∀ i, env i ≤ A) (second : ∀ i, next i ≤ A) :
    parentHeaders.cost env + 2 + coordinateHeaders.cost next ≤ instructionBound A := by
  have one : parentHeaders.cost env ≤ parentHeaders.cost (fun _ => A) := by
    simp only [parentHeaders, HeaderPlan.cost, AddressTerm.cost, AddressTerm.value,
      AddressOp.cost, AddressOp.value]
    simp only [Function.update_of_ne (by decide : (11 : Fin 20) ≠ 4),
      Function.update_of_ne (by decide : (8 : Fin 20) ≠ 4)]
    gcongr <;> exact first _
  have two : coordinateHeaders.cost next ≤ coordinateHeaders.cost (fun _ => A) := by
    simp [coordinateHeaders, HeaderPlan.cost, AddressTerm.cost, AddressTerm.value,
      AddressOp.cost, AddressOp.value]
    gcongr <;> exact second _
  calc
    parentHeaders.cost env+2+coordinateHeaders.cost next ≤
        parentHeaders.cost (fun _ => A)+2+coordinateHeaders.cost (fun _ => A) := by omega
    _ = 80+62*A+40*A^2+16*A^3 := by
      simp [parentHeaders, coordinateHeaders, HeaderPlan.cost, AddressTerm.cost,
        AddressTerm.value, AddressOp.cost, AddressOp.value]
      ring
    _ ≤ instructionBound A := by
      unfold instructionBound
      nlinarith [Nat.zero_le (A^2), Nat.zero_le (A^3)]

theorem block_static : block.indexWritesBelow 64 = true := by decide

theorem block_correct (m : Memory ℚ) (B A : ℕ) (safe : Bounded B m)
    (map_low : 64 ≤ m.index 11)
    (input_bound : ∀ i : Fin 20, m.index i ≤ A)
    (left_bound : parentLeft m ≤ A) (right_bound : parentRight m ≤ A) :
    ∃ cost t, Eval (Bounded B) block m cost t ∧ cost ≤ instructionBound A ∧
      t.data = m.data ∧
      t.index 0 = sourceLeft m ∧ t.index 1 = sourceRight m ∧
      t.index 2 = sourceFlow m ∧ t.index 3 = destination m ∧
      t.index 4 = parentLeft m ∧ t.index 5 = parentRight m ∧
      (∀ j, 6 ≤ j → j < 20 → t.index j = m.index j) ∧
      (∀ j, 64 ≤ j → t.index j = m.index j) := by
  let env : Fin 20 → ℕ := fun i => m.index i
  obtain ⟨a, k, prep, kbound, adata, aregs⟩ :=
    HeaderPlan.correct (P := fun q : ℚ => ratBits q ≤ B)
      parentHeaders 20 (by decide) m env (fun _ => rfl) safe
  change Eval (Bounded B) _ _ _ _ at prep
  have a4 : a.index 4 = m.index 11 + m.index 7 := by
    simpa [parentHeaders, HeaderPlan.output, AddressTerm.value, AddressOp.value, env] using aregs 4
  have a5 : a.index 5 = m.index 11 + m.index 8 := by
    simpa [parentHeaders, HeaderPlan.output, AddressTerm.value, AddressOp.value, env] using aregs 5
  have frameA (j : ℕ) (low : 64 ≤ j) : a.index j = m.index j :=
    prep.index_frame (by decide : (HeaderPlan.code 20 parentHeaders).indexWritesBelow 64 = true) low
  have parentA : a.index (a.index 4) = parentLeft m := by
    rw [a4, frameA _ (by omega)]
    rfl
  let b := a.putIndex 4 (parentLeft m)
  have loadA : Eval (Bounded B) (.op (.addrLoad 4 4)) a 1 b := by
    simpa only [parentA] using indexLoad a prep.safe_end 4 4
  have b5 : b.index 5 = m.index 11 + m.index 8 := by
    simpa only [b, Memory.putIndex, Function.update_of_ne (by decide : (5 : ℕ) ≠ 4)] using a5
  have parentB : b.index (b.index 5) = parentRight m := by
    rw [b5]
    have different : m.index 11 + m.index 8 ≠ 4 := by omega
    simp only [b, Memory.putIndex, Function.update_of_ne different, parentRight]
    exact frameA _ (by omega)
  let c := b.putIndex 5 (parentRight m)
  have loadB : Eval (Bounded B) (.op (.addrLoad 5 5)) b 1 c := by
    simpa only [parentB] using indexLoad b loadA.safe_end 5 5
  let env' : Fin 20 → ℕ := Function.update (Function.update env 4 (parentLeft m)) 5 (parentRight m)
  have cregs (i : Fin 20) : c.index i = env' i := by
    by_cases i4 : i = 4
    · subst i
      simp [c, b, Memory.putIndex, env']
    by_cases i5 : i = 5
    · subst i
      simp [c, Memory.putIndex, env']
    have ne4 : i.val ≠ 4 := fun eq => i4 (Fin.ext eq)
    have ne5 : i.val ≠ 5 := fun eq => i5 (Fin.ext eq)
    simp only [c, b, Memory.putIndex, Function.update_of_ne ne4, Function.update_of_ne ne5,
      env', Function.update_of_ne i4, Function.update_of_ne i5]
    simpa [parentHeaders, HeaderPlan.output, i4, i5, env] using aregs i
  have env_bound (i : Fin 20) : env' i ≤ A := by
    by_cases i5 : i = 5
    · simpa [env', i5] using right_bound
    by_cases i4 : i = 4
    · simpa [env', i4] using left_bound
    simpa [env', i4, i5, env] using input_bound i
  obtain ⟨t, l, coords, lbound, tdata, tregs⟩ :=
    HeaderPlan.correct (P := fun q : ℚ => ratBits q ≤ B)
      coordinateHeaders 20 (by decide) c env' cregs loadB.safe_end
  change Eval (Bounded B) _ _ _ _ at coords
  have run : Eval (Bounded B) block m (k+(1+(1+l))) t := prep.seq (loadA.seq (loadB.seq coords))
  refine ⟨_, t, run, ?_, tdata.trans adata, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have combined := cost_bound env env' A input_bound env_bound
    omega
  · simpa [coordinateHeaders, HeaderPlan.output, AddressTerm.value, AddressOp.value,
      env', env, sourceLeft] using tregs 0
  · simpa [coordinateHeaders, HeaderPlan.output, AddressTerm.value, AddressOp.value,
      env', env, sourceRight] using tregs 1
  · simpa [coordinateHeaders, HeaderPlan.output, AddressTerm.value, AddressOp.value,
      env', env, sourceFlow] using tregs 2
  · simpa [coordinateHeaders, HeaderPlan.output, AddressTerm.value, AddressOp.value,
      env', env, destination] using tregs 3
  · simpa [coordinateHeaders, HeaderPlan.output, env'] using tregs 4
  · simpa [coordinateHeaders, HeaderPlan.output, env'] using tregs 5
  · intro j low high
    let i : Fin 20 := ⟨j, high⟩
    have n0 : i ≠ 0 := by intro eq; have := congrArg Fin.val eq; dsimp [i] at this; omega
    have n1 : i ≠ 1 := by intro eq; have := congrArg Fin.val eq; dsimp [i] at this; omega
    have n2 : i ≠ 2 := by intro eq; have := congrArg Fin.val eq; dsimp [i] at this; omega
    have n3 : i ≠ 3 := by intro eq; have := congrArg Fin.val eq; dsimp [i] at this; omega
    have n4 : i ≠ 4 := by intro eq; have := congrArg Fin.val eq; dsimp [i] at this; omega
    have n5 : i ≠ 5 := by intro eq; have := congrArg Fin.val eq; dsimp [i] at this; omega
    simpa [coordinateHeaders, HeaderPlan.output, env', env, n0, n1, n2, n3, n4, n5, i] using tregs i
  · intro j low
    exact run.index_frame block_static low

end BuyAtBulkTight.Tariff.RationalMachine.CloneAddresses

#print axioms BuyAtBulkTight.Tariff.RationalMachine.CloneAddresses.block_correct
