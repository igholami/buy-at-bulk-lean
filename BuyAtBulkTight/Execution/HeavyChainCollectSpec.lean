import BuyAtBulkTight.Execution.HeavyChainConstruction
import BuyAtBulkTight.Execution.HeavyChainQueryMachine
import BuyAtBulkTight.External.WordRAM.Sep.Bridge

/-!
# Calling the persistent-chain collector from verified machine programs

The collector's input is the single record array written by `writeRecords`, with a saved
occurrence pointer. Its postcondition owns the actual collected words and preserves the
entire record array, so the same representation serves every subsequent query. The proof
uses the already verified instruction execution and its memory frame.
-/

namespace BuyAtBulkTight.Execution.HeavyTree.Chain

open BuyAtBulkTight.Execution.CompactIntervals
open BuyAtBulkTight.Execution.PersistentSequence
open WordRAM WordRAM.Sep

private theorem list_eq_cells_of_at {mem : Nat → Nat} {a : Nat} {xs : List Nat}
    (hat : ListAt mem a xs) :
    Assn.list a xs = Assn.cells (Set.Ico a (a + xs.length)) mem := by
  rw [Assn.list_eq_cells]
  apply Assn.cells_congr
  intro k hk
  have hi : k - a < xs.length := by rcases hk with ⟨_, _⟩; omega
  rw [List.getD_eq_getElem _ _ hi]
  exact (hat.getElem_of_eq (by rcases hk with ⟨_, _⟩; omega) hi).symm

private theorem pair_lists_cells {mem : Nat → Nat} {a b : Nat} {xs ys : List Nat}
    {h : Heap} {c : Int} (hp : (Assn.list a xs * Assn.list b ys) h c)
    (hin : h.In mem) :
    c = 0 ∧ h = Heap.restrict (Set.Ico a (a + xs.length) ∪ Set.Ico b (b + ys.length)) mem ∧
      ListAt mem a xs ∧ ListAt mem b ys ∧
      Disjoint (Set.Ico a (a + xs.length)) (Set.Ico b (b + ys.length)) := by
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hx, hy⟩ := hp
  have ha := Assn.listAt_of_list hx hin.of_union_left
  have hb := Assn.listAt_of_list hy ((Heap.in_union hd).mp hin).2
  rw [list_eq_cells_of_at ha] at hx
  rw [list_eq_cells_of_at hb] at hy
  obtain ⟨rfl, rfl⟩ := hx
  obtain ⟨rfl, rfl⟩ := hy
  exact ⟨by simp, (Heap.restrict_union _ _ _).symm, ha, hb,
    Heap.disjoint_restrict_restrict.mp hd⟩

def collectArraySpec (w : Nat) : Spec (Tree × List Bool × List Nat) where
  pre := fun (tree, steps, old) args => ⨆ (base : Nat) (out : Nat),
    ⌜args = [base + 3 * position tree steps 0, out] ∧
      (∃ labels, Route tree steps labels) ∧ 0 < base ∧
      old.length = 3 * (descriptors tree steps).length ∧
      base + 3 * tree.numNodes ≤ out ∧ out + old.length < 2 ^ w⌝ *
      Assn.list base (words tree base 0 0 0) * Assn.list out old
  post := fun (tree, steps, _) args value => ⨆ (base : Nat) (out : Nat),
    ⌜args = [base + 3 * position tree steps 0, out] ∧
      value = out + 3 * (descriptors tree steps).length⌝ *
      Assn.list base (words tree base 0 0 0) *
      Assn.list out (encode (descriptors tree steps))

/-- The concrete record-array producer closes the collector's representation premise;
the runtime is the exact previously verified `50 m + 4` instruction count. -/
theorem collectArray_meets {w : Nat} {program : Program} {self allocator : Nat}
    (hs : program.procs[self]? = some (collect self allocator))
    (ha : program.procs[allocator]? = some allocate) :
    Meets w program self ((collectArraySpec w).withCost
      fun x _ => 50 * (descriptors x.1 x.2.1).length + 4) := by
  refine ⟨collect self allocator, hs, fun ⟨tree, steps, old⟩ args => ?_⟩
  intro st ω h hf c hpre hd hin hok hw
  obtain ⟨hregs, hpre⟩ := Assn.pure_mul_apply.mp hpre
  have hpre := Assn.mul_credits_apply.mp hpre
  simp only [collectArraySpec, Assn.iSup_apply, mul_assoc, Assn.pure_mul_apply] at hpre
  obtain ⟨base, out, ⟨hargs, ⟨labels, route⟩, hbase, hlen, hheap, hroom⟩, howned⟩ := hpre
  obtain ⟨hcredits, heq, hrecords, hold, hdisjoint⟩ := pair_lists_cells howned hin.of_union_left
  have hspells := words_root_spells route base hbase hrecords
  have hvalid := descriptors_valid route
  have hvalues : ∀ d ∈ descriptors tree steps, d.low < 2 ^ w ∧ d.high < 2 ^ w := by
    intro d hd
    have hv := hvalid d hd
    simp only [Interval.Valid, layout_length] at hv
    omega
  obtain ⟨result, hrun, houtput, hframe, hpos⟩ := collect_runs (pos := st.pos) hs ha hspells hheap
    (by omega) hvalues ω
  have hstart : startState [base + 3 * position tree steps 0, out] st.mem st.pos = st := by
    rw [← hargs]
    exact (eq_startState_of_regs hregs).symm
  rw [hstart] at hrun
  have hrecords' : ListAt result.mem base (words tree base 0 0 0) :=
    hrecords.congr fun k hk hk' => hframe k (Or.inl (by
      simp only [words_length] at hk'; omega))
  let D := Set.Ico base (base + (words tree base 0 0 0).length) ∪
    Set.Ico out (out + old.length)
  have hd' : (Heap.restrict D result.mem).Disjoint hf := by
    rw [heq] at hd
    exact Heap.disjoint_restrict_left.mpr (Heap.disjoint_restrict_left.mp hd)
  refine ⟨.returned (out + 3 * (descriptors tree steps).length), result,
    50 * (descriptors tree steps).length + 4, Heap.restrict D result.mem, 0,
    hrun, ?_, hd', ?_, ?_, ?_⟩
  · apply Assn.mul_gc_of_nonneg (hc := by omega)
    apply (Assn.iSup_apply _ _ _).mpr
    refine ⟨base, (Assn.iSup_apply _ _ _).mpr ⟨out, ?_⟩⟩
    rw [mul_assoc]
    apply Assn.pure_mul_apply.mpr
    refine ⟨⟨hargs, rfl⟩, ?_⟩
    rw [list_eq_cells_of_at hrecords', list_eq_cells_of_at houtput]
    have hlen' : (encode (descriptors tree steps)).length = old.length := by simp [hlen]
    rw [hlen', ← Assn.cells_union hdisjoint]
    exact ⟨rfl, rfl⟩
  · apply (Heap.in_union hd').mpr
    refine ⟨Heap.in_restrict.mpr (fun _ _ => rfl), ?_⟩
    intro k v hkv
    have hnot : k ∉ D := by
      intro hk
      have hnone := Heap.disjoint_restrict_left.mp hd' k hk
      rw [hnone] at hkv
      cases hkv
    have hout : k < out ∨ out + 3 * (descriptors tree steps).length ≤ k := by
      have hn : ¬ (out ≤ k ∧ k < out + old.length) := fun hk => hnot (Or.inr hk)
      omega
    rw [hframe k hout]
    exact ((Heap.in_union hd).mp hin).2 k v hkv
  · rw [heq] at hok
    exact Heap.addrOk_restrict.mpr (Heap.addrOk_restrict.mp hok)
  · omega

theorem collectedProgram_correct (w : Nat) :
    Meets w chainProgram 0 ((collectArraySpec w).withCost
      fun x _ => 50 * (descriptors x.1 x.2.1).length + 4) :=
  collectArray_meets (self := 0) (allocator := 1)
    (by simp [chainProgram]) (by simp [chainProgram])

end BuyAtBulkTight.Execution.HeavyTree.Chain
