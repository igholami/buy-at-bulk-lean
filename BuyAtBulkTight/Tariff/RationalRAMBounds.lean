import BuyAtBulkTight.External.OAI.Optimization.LinearProgramming.RAM.Execution

/-! Address bounds and an executable interpreter for the rational RAM used
by the LP optimizer. Address values grow by at most one per instruction;
they cannot encode an uncharged operation on arbitrary-size integers. -/

set_option autoImplicit false
namespace BuyAtBulkTight.Tariff.RationalRAM
open OAI.Optimization.LinearProgramming.RAM

/-- Every natural literal used by an instruction, including registers,
jump destinations, address constants and output tags. -/
def instructionBound : Instr → ℕ
  | .const d _ => d
  | .copy d a | .load d a | .store d a | .addrConst d a |
      .addrCopy d a | .incr d a | .decr d a | .addrLoad d a | .addrStore d a => max d a
  | .add d a b | .sub d a b | .mul d a b | .div d a b => max d (max a b)
  | .branchLT a b yes no | .branchAddrLT a b yes no => max a (max b (max yes no))
  | .jump target | .halt target => target

def programBound (p : Program) : ℕ :=
  p.foldr (fun instruction bound => max (instructionBound instruction) bound) 0

theorem instructionBound_le {p : Program} {instruction : Instr}
    (member : instruction ∈ p) : instructionBound instruction ≤ programBound p := by
  induction p with
  | nil => simp at member
  | cons first rest ih =>
    simp only [List.mem_cons] at member
    rcases member with rfl | member
    · exact Nat.le_max_left _ _
    · exact (ih member).trans (Nat.le_max_right _ _)

def IndexBound (bound : ℕ) (s : State ℚ) : Prop := ∀ j, s.index j ≤ bound

theorem IndexBound.mono {a b : ℕ} {s : State ℚ}
    (h : IndexBound a s) (hab : a ≤ b) : IndexBound b s := fun j => (h j).trans hab

theorem IndexBound.putData {b : ℕ} {s : State ℚ} (h : IndexBound b s)
    (dst : ℕ) (q : ℚ) : IndexBound b (s.putData dst q) := h

theorem IndexBound.putIndex {b : ℕ} {s : State ℚ} (h : IndexBound b s)
    (dst value : ℕ) (hv : value ≤ b) : IndexBound b (s.putIndex dst value) := by
  intro j
  by_cases same : j = dst
  · simpa [State.putIndex, same] using hv
  · simpa [State.putIndex, Function.update_of_ne same] using h j

theorem execInstr_index {instruction : Instr} {s t : State ℚ} {b : ℕ}
    (hs : IndexBound b s) (hi : instructionBound instruction ≤ b)
    (run : execInstr instruction s = some t) : IndexBound (b + 1) t := by
  have old := hs.mono (Nat.le_succ b)
  cases instruction with
  | const d q => cases Option.some.inj run; exact old
  | copy d a => cases Option.some.inj run; exact old
  | add d a c => cases Option.some.inj run; exact old
  | sub d a c => cases Option.some.inj run; exact old
  | mul d a c => cases Option.some.inj run; exact old
  | div d a c =>
    simp only [execInstr] at run
    split at run
    · contradiction
    · cases Option.some.inj run; exact old
  | load d a => cases Option.some.inj run; exact old
  | store a d => cases Option.some.inj run; exact old
  | addrConst d n =>
    cases Option.some.inj run
    apply old.putIndex
    simp only [instructionBound, max_le_iff] at hi
    omega
  | addrCopy d a =>
    cases Option.some.inj run
    exact old.putIndex d _ (old a)
  | incr d a =>
    cases Option.some.inj run
    exact old.putIndex d _ (Nat.add_le_add_right (hs a) 1)
  | decr d a =>
    cases Option.some.inj run
    exact old.putIndex d _ ((Nat.sub_le _ _).trans (old a))
  | addrLoad d a =>
    cases Option.some.inj run
    exact old.putIndex d _ (old (s.index a))
  | addrStore a d =>
    cases Option.some.inj run
    exact old.putIndex _ _ (old d)
  | branchLT a c yes no => cases Option.some.inj run; exact old
  | branchAddrLT a c yes no => cases Option.some.inj run; exact old
  | jump target => cases Option.some.inj run; exact old
  | halt tag => cases Option.some.inj run; exact old

theorem step_index {p : Program} {s t : State ℚ} {b : ℕ}
    (hs : IndexBound b s) (hp : programBound p ≤ b)
    (run : step p s = some t) : IndexBound (b + 1) t := by
  unfold step at run
  split at run
  next instruction output code =>
    exact execInstr_index hs ((instructionBound_le (List.mem_of_getElem? code)).trans hp) run
  next => contradiction

theorem trace_index {p : Program} {s : State ℚ} {k b : ℕ}
    {t : Fin (k + 1) → State ℚ} (run : Trace p s k t)
    (hs : IndexBound b s) (hp : programBound p ≤ b) :
    ∀ i, IndexBound (b + i.val) (t i) := by
  intro i
  induction i using Fin.induction with
  | zero => simpa [run.1] using hs
  | succ i ih =>
    have h := step_index ih (hp.trans (Nat.le_add_right b i.val)) (run.2 i)
    simpa [Nat.add_assoc] using h

/-- Execute the fixed program for at most the supplied instruction budget.
This function returns the machine's actual first halted state. -/
def runFuel (p : Program) : ℕ → State ℚ → Option (State ℚ)
  | 0, s => if s.output.isSome then some s else none
  | budget + 1, s =>
      if s.output.isSome then some s
      else (step p s).bind (runFuel p budget)

theorem runFuel_of_trace {p : Program} {s : State ℚ} {k : ℕ}
    {t : Fin (k + 1) → State ℚ} (run : Trace p s k t)
    (halted : (t (Fin.last k)).output.isSome = true) :
    runFuel p k s = some (t (Fin.last k)) := by
  induction k generalizing s with
  | zero =>
    have last : t (Fin.last 0) = s := run.1
    rw [last] at halted ⊢
    simp [runFuel, halted]
  | succ k ih =>
    let tail : Fin (k + 1) → State ℚ := fun i => t i.succ
    have tailRun : Trace p (tail 0) k tail := ⟨rfl, fun i => run.2 i.succ⟩
    have first := run.2 (0 : Fin (k + 1))
    rw [show t (0 : Fin (k + 1)).castSucc = s from run.1] at first
    have active : s.output = none := by
      cases out : s.output with
      | none => rfl
      | some tag => simp [step, out] at first
    have rest := ih tailRun halted
    simpa [runFuel, active, first, tail] using rest

theorem runFuel_halted (p : Program) (budget : ℕ) (s : State ℚ)
    (halted : s.output.isSome = true) : runFuel p budget s = some s := by
  cases budget <;> simp [runFuel, halted]

theorem runFuel_add {p : Program} {budget : ℕ} {s t : State ℚ}
    (run : runFuel p budget s = some t) (extra : ℕ) :
    runFuel p (budget + extra) s = some t := by
  induction budget generalizing s with
  | zero =>
    simp only [runFuel] at run
    split at run
    next halted =>
      cases Option.some.inj run
      simpa only [Nat.zero_add] using runFuel_halted p extra _ halted
    next => contradiction
  | succ budget ih =>
    by_cases halted : s.output.isSome = true
    · rw [runFuel_halted p _ s halted] at run
      cases Option.some.inj run
      exact runFuel_halted p _ _ halted
    · simp only [runFuel, halted, ↓reduceIte] at run
      cases next : step p s with
      | none => simp [next] at run
      | some nextState =>
        simp only [next, Option.bind_some] at run
        have later := ih run
        simpa [Nat.succ_add, runFuel, halted, next] using later

theorem runFuel_of_trace_le {p : Program} {s : State ℚ} {k budget : ℕ}
    {t : Fin (k + 1) → State ℚ} (run : Trace p s k t)
    (halted : (t (Fin.last k)).output.isSome = true) (hk : k ≤ budget) :
    runFuel p budget s = some (t (Fin.last k)) := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact runFuel_add (runFuel_of_trace run halted) extra

theorem start_index (m d : ℕ) (input : List ℚ) :
    IndexBound (max m d) (start [m, d] input) := by
  intro j
  rcases j with _ | _ | j
  · simpa [start] using Nat.le_max_left m d
  · simpa [start] using Nat.le_max_right m d
  · simp [start]

/-- Every address value of every state is polynomially bounded by the
instruction count and dimensions, independent of rational magnitudes. -/
theorem input_trace_index {p : Program} {m d k : ℕ} {input : List ℚ}
    {t : Fin (k + 1) → State ℚ}
    (run : Trace p (start [m, d] input) k t) :
    ∀ i j, (t i).index j ≤ programBound p + m + d + k := by
  have initial := (start_index m d input).mono
    (show max m d ≤ programBound p + m + d by omega)
  have all := trace_index run initial (show programBound p ≤ programBound p + m + d by omega)
  intro i j
  exact (all i j).trans (by have hi := i.isLt; omega)

end BuyAtBulkTight.Tariff.RationalRAM
