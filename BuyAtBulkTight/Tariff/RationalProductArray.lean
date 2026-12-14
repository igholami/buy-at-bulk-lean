import BuyAtBulkTight.Tariff.RationalTripleRecord

/-! A fixed rational-RAM program for an array of triple products. Each
three-address record is read from the input index bank. Source scalar cells
precede the output array, so every iteration reads the original input values.
The cost includes the loop guards and backward jumps. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BuyAtBulkTight.Tariff.RationalMachine
open OAI.Optimization.LinearProgramming
open RAM RAM.Block

def productArray : Block := .loop (.addrLT 4 5) productRecord

def tableValue (initial : Memory ℚ) (base k : ℕ) : ℚ :=
  initial.data (initial.index (base+3*k)) *
    initial.data (initial.index (base+3*k+1)) *
    initial.data (initial.index (base+3*k+2))

structure ProductTable (initial : Memory ℚ) (base out count B : ℕ) : Prop where
  base_low : 6 ≤ base
  output_low : 3 ≤ out
  record_pointer : initial.index 4 = base
  output_pointer : initial.index 3 = out
  end_pointer : initial.index 5 = base+3*count
  addresses : ∀ k < count, ∀ i < 3,
    3 ≤ initial.index (base+3*k+i) ∧ initial.index (base+3*k+i) < out
  input_bits : ∀ k < count, ∀ i < 3,
    ratBits (initial.data (initial.index (base+3*k+i))) ≤ B
  safe : Bounded (3+10*B) initial

structure ProductInvariant (initial : Memory ℚ) (base out count B remaining : ℕ)
    (s : Memory ℚ) : Prop where
  safe : Bounded (3+10*B) s
  remaining_le : remaining ≤ count
  record_pointer : s.index 4 = base+3*(count-remaining)
  output_pointer : s.index 3 = out+(count-remaining)
  index_frame : ∀ j, 5 ≤ j → s.index j = initial.index j
  source_frame : ∀ j, 3 ≤ j → j < out → s.data j = initial.data j
  output_values : ∀ k < count-remaining, s.data (out+k) = tableValue initial base k

theorem ProductTable.initial {initial : Memory ℚ} {base out count B : ℕ}
    (table : ProductTable initial base out count B) :
    ProductInvariant initial base out count B count initial := by
  refine ⟨table.safe, le_rfl, ?_, ?_, fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  · simpa using table.record_pointer
  · simpa using table.output_pointer
  · simp

theorem ProductInvariant.next {initial s : Memory ℚ} {base out count B n : ℕ}
    (table : ProductTable initial base out count B)
    (inv : ProductInvariant initial base out count B (n+1) s) :
    Eval (Bounded (3+10*B)) productRecord s 13 (recordResult s) ∧
      ProductInvariant initial base out count B n (recordResult s) := by
  have done_lt : count-(n+1) < count := by have := inv.remaining_le; omega
  have record_addr (i : ℕ) (less : i < 3) :
      s.index (s.index 4+i) = initial.index (base+3*(count-(n+1))+i) := by
    rw [inv.record_pointer]
    exact inv.index_frame _ (by have := table.base_low; omega)
  have source_addr (i : ℕ) (less : i < 3) :
      3 ≤ s.index (s.index 4+i) ∧ s.index (s.index 4+i) < out := by
    rw [record_addr i less]
    exact table.addresses _ done_lt i less
  have source_value (i : ℕ) (less : i < 3) :
      s.data (s.index (s.index 4+i)) =
        initial.data (initial.index (base+3*(count-(n+1))+i)) := by
    rw [inv.source_frame _ (source_addr i less).1 (source_addr i less).2,
      record_addr i less]
  have source_bits (i : ℕ) (less : i < 3) :
      ratBits (s.data (s.index (s.index 4+i))) ≤ B := by
    rw [source_value i less]
    exact table.input_bits _ done_lt i less
  have run := productRecord_correct s B inv.safe
    (by rw [inv.record_pointer]; have := table.base_low; omega)
    (fun i less => (source_addr i less).1) source_bits
  refine ⟨run, run.safe_end, by have := inv.remaining_le; omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [recordResult_record_pointer, inv.record_pointer]
    have := inv.remaining_le
    omega
  · rw [recordResult_output_pointer, inv.output_pointer]
    have := inv.remaining_le
    omega
  · intro j low
    exact (recordResult_index_frame s j low).trans (inv.index_frame j low)
  · intro j low high
    have neq : j ≠ s.index 3 := by rw [inv.output_pointer]; omega
    exact (recordResult_data_frame s j low neq).trans (inv.source_frame j low high)
  · intro k less
    by_cases current : k = count-(n+1)
    · have same : out+k = s.index 3 := by rw [inv.output_pointer, current]
      rw [same, recordResult_output_value]
      have v0 := source_value 0 (by decide)
      have v1 := source_value 1 (by decide)
      have v2 := source_value 2 (by decide)
      simpa only [recordValue, tableValue, current, Nat.add_zero] using
        congrArg₂ (· * ·) (congrArg₂ (· * ·) v0 v1) v2
    · have old : k < count-(n+1) := by have := inv.remaining_le; omega
      have neq : out+k ≠ s.index 3 := by rw [inv.output_pointer]; omega
      exact (recordResult_data_frame s (out+k) (by have := table.output_low; omega) neq).trans
        (inv.output_values k old)

theorem productArray_correct (initial : Memory ℚ) (base out count B : ℕ)
    (table : ProductTable initial base out count B) :
    ∃ cost final, Eval (Bounded (3+10*B)) productArray initial cost final ∧
      cost ≤ 15*count+1 ∧
      ProductInvariant initial base out count B 0 final := by
  let I := ProductInvariant initial base out count B
  have zero (s : Memory ℚ) (inv : I 0 s) : (Cond.addrLT 4 5).test s = false := by
    have endptr := (inv.index_frame 5 (by decide)).trans table.end_pointer
    simp only [Cond.test, inv.record_pointer, endptr, Nat.sub_zero, lt_self_iff_false,
      decide_false]
  have positive (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) :
      (Cond.addrLT 4 5).test s = true := by
    have endptr := (inv.index_frame 5 (by decide)).trans table.end_pointer
    have lt : s.index 4 < s.index 5 := by
      rw [inv.record_pointer, endptr]
      have := inv.remaining_le
      omega
    simpa only [Cond.test, decide_eq_true_eq] using lt
  have body (n : ℕ) (s : Memory ℚ) (inv : I (n+1) s) :
      ∃ cost final, Eval (Bounded (3+10*B)) productRecord s cost final ∧ cost ≤ 13 ∧
        I n final := by
    obtain ⟨run, next⟩ := inv.next table
    exact ⟨13, recordResult s, run, le_rfl, next⟩
  obtain ⟨cost, final, run, bound, finish⟩ := Tape.loop_down (.addrLT 4 5) productRecord I 13
    (fun _ inv => inv.safe) zero positive body count initial table.initial
  exact ⟨cost, final, run, by omega, finish⟩

end BuyAtBulkTight.Tariff.RationalMachine

#print axioms BuyAtBulkTight.Tariff.RationalMachine.productArray_correct
