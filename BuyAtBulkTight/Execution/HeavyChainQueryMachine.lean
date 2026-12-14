import BuyAtBulkTight.Execution.HeavyChainRecords

/-!
# Executed collection of persistent heavy-chain descriptors

The procedure follows the stored preceding-chain pointers and writes three words per
descriptor. Its exact cost is `50 m + 4`, where `m` is the number of records actually
visited. For records constructed from the heavy tree, the existing doubling proof gives
`m ≤ log₂ N + 1`. The preserved heap continues to serve every other saved occurrence.
-/

namespace BuyAtBulkTight.Execution.HeavyTree.Chain

open BuyAtBulkTight.Execution.CompactIntervals
open BuyAtBulkTight.Execution.PersistentSequence
open WordRAM
open scoped WordRAM

/-- Interleaved descriptor words, with the actual forward direction bit. -/
def encode (ds : List Interval) : List Nat :=
  ds.flatMap fun d => [d.low, d.high, if d.backward then 1 else 0]

@[simp] theorem encode_append (xs ys : List Interval) :
    encode (xs ++ ys) = encode xs ++ encode ys := by simp [encode]

@[simp] theorem encode_length (ds : List Interval) : (encode ds).length = 3 * ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp [encode, List.flatMap_cons, Nat.mul_comm, Nat.add_comm]
    omega

/-- Args `[savedRecord, output]`. The output address returned by the preceding-chain
query is exactly the next place at which the three-store allocator writes. -/
def collect (self allocator : Nat) : Stmt :=
  .cond (.reg 0)
    (.assign 2 (.load (.reg 0)) ;;
     .assign 3 (.load (.bin .add (.reg 0) (.const 1))) ;;
     .assign 4 (.load (.bin .add (.reg 0) (.const 2))) ;;
     .call 5 self [.reg 4, .reg 1] ;;
     .call 6 allocator [.reg 5, .reg 2, .reg 3, .const 0] ;;
     .ret (.reg 6))
    (.ret (.reg 1))

@[simp] theorem collect_noRand (self allocator : Nat) : (collect self allocator).NoRand := by
  simp [collect, Stmt.NoRand]

/-- A genuine execution, including recursive calls and every output store. -/
theorem collect_runs {w : Nat} {program : Program} {self allocator : Nat}
    (hself : program.procs[self]? = some (collect self allocator))
    (hallocator : program.procs[allocator]? = some allocate)
    {mem : Nat → Nat} {limit root out pos : Nat} {ds : List Interval}
    (hs : Spells mem limit root ds) (hheap : limit ≤ out)
    (hroom : out + 3 * ds.length < 2 ^ w)
    (hvalues : ∀ d ∈ ds, d.low < 2 ^ w ∧ d.high < 2 ^ w) (ω : Nat → Bool) :
    ∃ result, Runs w program ω (collect self allocator)
      (startState [root, out] mem pos) (.returned (out + 3 * ds.length)) result
      (50 * ds.length + 4) ∧
      ListAt result.mem out (encode ds) ∧
      (∀ k, k < out ∨ out + 3 * ds.length ≤ k → result.mem k = mem k) ∧
      result.pos = pos := by
  induction hs generalizing out pos with
  | nil =>
    refine ⟨startState [0, out] mem pos, ?_, listAt_nil _ _, ?_, rfl⟩
    · apply runs_cond_iff.mpr
      refine ⟨0, 2, by simp [Expr.eval, startState], ?_, rfl⟩
      simp only [ite_true]
      exact runs_ret_iff.mpr ⟨out, by simp [Expr.eval, startState], rfl, rfl, rfl⟩
    · intro k hk
      rfl
  | @snoc root previous low high prior positive room earlier storedLow storedHigh storedPrevious hs ih =>
    have hv := hvalues ⟨low, high, false⟩ (by simp)
    dsimp only at hv
    have hprior : ∀ d ∈ prior, d.low < 2 ^ w ∧ d.high < 2 ^ w :=
      fun d hd => hvalues d (List.mem_append_left _ hd)
    have hroomP : out + 3 * prior.length < 2 ^ w := by
      simp only [List.length_append, List.length_singleton] at hroom
      omega
    obtain ⟨prefixResult, prefixRun, prefixAt, prefixFrame, prefixPos⟩ :=
      ih (out := out) (pos := pos) hheap hroomP hprior
    let initial := startState [root, out] mem pos
    let loadedLow : State := {initial with regs := Function.update initial.regs 2 low}
    let loadedHigh : State := {loadedLow with regs := Function.update loadedLow.regs 3 high}
    let loadedPrevious : State :=
      {loadedHigh with regs := Function.update loadedHigh.regs 4 previous}
    let afterPrefix : State :=
      {prefixResult with regs := Function.update loadedPrevious.regs 5 (out + 3 * prior.length)}
    let allocation : State :=
      {mem := putNode prefixResult.mem (out + 3 * prior.length) low high 0,
        regs := (startState [out + 3 * prior.length, low, high, 0]
          prefixResult.mem prefixResult.pos).regs, pos := prefixResult.pos}
    let final : State :=
      {allocation with regs := Function.update afterPrefix.regs 6 (out + 3 * prior.length + 3)}
    have loadedLow_root : loadedLow.regs 0 = root := by simp [loadedLow, initial, startState]
    have loadedHigh_root : loadedHigh.regs 0 = root := by
      simp [loadedHigh, loadedLow, initial, startState]
    have hroot : root + 2 < 2 ^ w := by omega
    have hroomA : out + 3 * prior.length + 3 < 2 ^ w := by
      simp only [List.length_append, List.length_singleton] at hroom
      omega
    have hw0 : 0 < 2 ^ w := Nat.two_pow_pos _
    have prefixCall : Runs w program ω (.call 5 self [.reg 4, .reg 1]) loadedPrevious
        .normal afterPrefix (50 * prior.length + 7) := by
      apply runs_call_iff.mpr
      refine ⟨[previous, out], collect self allocator, .returned (out + 3 * prior.length),
        prefixResult, 50 * prior.length + 4, ?_, hself, prefixRun, rfl, rfl, by simp; omega⟩
      simp [evalArgs, Expr.eval, loadedPrevious, loadedHigh, loadedLow, initial, startState]
    have allocationRun : Runs w program ω allocate
        (startState [out + 3 * prior.length, low, high, 0] prefixResult.mem prefixResult.pos)
        (.returned (out + 3 * prior.length + 3)) allocation 20 :=
      allocate_runs program ω prefixResult.mem prefixResult.pos (out + 3 * prior.length)
        low high 0 hroomA hv.1 hv.2 hw0
    have allocationCall : Runs w program ω
        (.call 6 allocator [.reg 5, .reg 2, .reg 3, .const 0]) afterPrefix .normal final 25 := by
      apply runs_call_iff.mpr
      refine ⟨[out + 3 * prior.length, low, high, 0], allocate,
        .returned (out + 3 * prior.length + 3), allocation, 20,
        ?_, hallocator, allocationRun, rfl, rfl, rfl⟩
      simp [evalArgs, Expr.eval, afterPrefix, loadedPrevious, loadedHigh, loadedLow,
        initial, startState, hw0]
    have run : Runs w program ω (collect self allocator) initial
        (.returned (out + 3 * prior.length + 3)) final (50 * prior.length + 54) := by
      apply runs_cond_iff.mpr
      refine ⟨root, 50 * prior.length + 52, by simp [Expr.eval, initial, startState], ?_, by simp; omega⟩
      simp only [show ¬ root = 0 by omega, ite_false]
      apply runs_seq_iff.mpr
      right
      refine ⟨loadedLow, 3, 50 * prior.length + 48, ?_, ?_, by omega⟩
      · exact runs_assign_iff.mpr ⟨low,
          by apply Expr.eval_load_of_eq (by eval_expr); exact storedLow, rfl, rfl, rfl⟩
      · apply runs_seq_iff.mpr
        right
        refine ⟨loadedHigh, 5, 50 * prior.length + 42, ?_, ?_, by omega⟩
        · exact runs_assign_iff.mpr ⟨high,
            by apply Expr.eval_load_of_eq (by eval_expr); exact storedHigh, rfl, rfl, rfl⟩
        · apply runs_seq_iff.mpr
          right
          refine ⟨loadedPrevious, 5, 50 * prior.length + 36, ?_, ?_, by omega⟩
          · exact runs_assign_iff.mpr ⟨previous,
              by apply Expr.eval_load_of_eq (by eval_expr); exact storedPrevious, rfl, rfl, rfl⟩
          · apply runs_seq_iff.mpr
            right
            refine ⟨afterPrefix, 50 * prior.length + 7, 28, prefixCall, ?_, by omega⟩
            apply runs_seq_iff.mpr
            right
            refine ⟨final, 25, 2, allocationCall, ?_, rfl⟩
            exact runs_ret_iff.mpr ⟨out + 3 * prior.length + 3,
              by simp [Expr.eval, final], rfl, rfl, rfl⟩
    refine ⟨final, ?_, ?_, ?_, prefixPos⟩
    · convert run using 1 <;> simp only [List.length_append, List.length_singleton]
      all_goals first | omega | (congr 1 <;> omega)
    · rw [encode_append]
      apply listAt_append.mpr
      refine ⟨?_, ?_⟩
      · exact prefixAt.congr fun k hk hk' =>
          putNode_frame _ _ _ _ _ _ (Or.inl (by simpa using hk'))
      · simp only [encode_length]
        change ListAt (putNode prefixResult.mem (out + 3 * prior.length) low high 0)
          (out + 3 * prior.length) [low, high, 0]
        rw [listAt_cons]
        refine ⟨putNode_tag _ _ _ _ _, ?_⟩
        rw [listAt_cons]
        refine ⟨putNode_first _ _ _ _ _, ?_⟩
        rw [show out + 3 * prior.length + 1 + 1 = out + 3 * prior.length + 2 by omega]
        exact listAt_singleton.mpr (putNode_second _ _ _ _ _)
    · intro k hk
      change putNode prefixResult.mem (out + 3 * prior.length) low high 0 k = mem k
      rw [putNode_frame _ _ _ _ _ _ (by
          simp only [List.length_append, List.length_singleton] at hk
          omega), prefixFrame k (by
          simp only [List.length_append, List.length_singleton] at hk
          omega)]

def chainProgram : Program := ⟨[collect 0 1, allocate]⟩

theorem chainProgram_deterministic : chainProgram.IsDeterministic := by
  simp [chainProgram, Program.IsDeterministic]

/-- The saved root from the constructed physical tree is queried in logarithmic time.
The heap-size parameter is the actual `3 N` record allocation, and the emitted words
encode exactly the intervals whose expansion is the requested root-to-occurrence path. -/
theorem collect_tree_route {w : Nat} {tree : Tree} {steps : List Bool} {labels : List Nat}
    (route : Route tree steps labels) (heavy : Heavy tree)
    (mem : Nat → Nat) (base out pos : Nat) (hbase : 0 < base)
    (hheap : base + 3 * tree.numNodes ≤ out)
    (hroom : out + 3 * (Nat.log 2 tree.numNodes + 1) < 2 ^ w)
    (ω : Nat → Bool) :
    ∃ result cost, Runs w chainProgram ω (collect 0 1)
      (startState [base + 3 * position tree steps 0, out]
        (build tree mem base 0 0 0) pos) (.returned (out + 3 * (descriptors tree steps).length))
        result cost ∧
      ListAt result.mem out (encode (descriptors tree steps)) ∧
      (∀ k, k < out ∨ out + 3 * (descriptors tree steps).length ≤ k →
        result.mem k = build tree mem base 0 0 0 k) ∧
      result.pos = pos ∧ cost ≤ 50 * (Nat.log 2 tree.numNodes + 1) + 4 ∧
      expand (layout tree) (descriptors tree steps) = labels := by
  obtain ⟨hs, hcount⟩ := build_root_spells route heavy mem base hbase
  have hvalid := descriptors_valid route
  obtain ⟨result, hr, hat, hf, hp⟩ := collect_runs (w := w)
    (program := chainProgram) (self := 0) (allocator := 1) (by simp [chainProgram])
    (by simp [chainProgram]) hs hheap (by omega) (fun d hd => by
      have hh := hvalid d hd
      simp only [Interval.Valid, layout_length] at hh
      exact ⟨by omega, by omega⟩) ω
  exact ⟨result, _, hr, hat, hf, hp, by omega, descriptors_expand route⟩

end BuyAtBulkTight.Execution.HeavyTree.Chain
