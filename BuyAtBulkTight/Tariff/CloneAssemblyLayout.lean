import BuyAtBulkTight.Tariff.GraphCloneProgram
import BuyAtBulkTight.Tariff.PlacedTransportLayout

/-! A disjoint layout for the complete clone construction. The ordinary
coordinates remain where the graph-layer program wrote them. The new packed
node/proportion arrays, original transport input, cloned transport output,
and original terminal-node input have separate bounded intervals. -/

set_option autoImplicit false
namespace BuyAtBulkTight.Tariff.RationalMachine.CloneAssembly
open OAI.Optimization.LinearProgramming RAM GraphCoordinates

def ordinary (V h : ℕ) : ℕ := V*(h+1)
def clones (V h T : ℕ) : ℕ := ordinary V h+T
def nodesBase (V h T : ℕ) : ℕ := GraphClone.workspaceEnd V h+T
def origin (V h T : ℕ) : ℕ := nodesBase V h T+h*clones V h T
def qBase (V h T : ℕ) : ℕ := 3+origin V h T
def flowBase (V h T : ℕ) : ℕ := qBase V h T+h*clones V h T
def outputBase (V h T : ℕ) : ℕ := flowBase V h T+h*(V+T)*(V+T)
def terminalBase (V h T : ℕ) : ℕ := outputBase V h T+h*clones V h T*clones V h T
def inputEnd (V h T : ℕ) : ℕ := terminalBase V h T+h*T

def nodeAddress (V h T i a : ℕ) : ℕ := nodesBase V h T+i*clones V h T+a
def qAddress (V h T i a : ℕ) : ℕ := qBase V h T+i*clones V h T+a
def flowAddress (V h T i a b : ℕ) : ℕ := flowBase V h T+(i*(V+T)+a)*(V+T)+b
def terminalAddress (V h T i t : ℕ) : ℕ := terminalBase V h T+i*T+t
def ordinaryIndex (h v j : ℕ) : ℕ := v*(h+1)+j

theorem ordinaryIndex_lt {V h : ℕ} (v : Fin V) (j : Fin (h+1)) :
    ordinaryIndex h v j < ordinary V h := PlacedTransport.pair_lt v.isLt j.isLt

def ordinaryClone {V h T : ℕ} (v : Fin V) (j : Fin (h+1)) : Fin (clones V h T) :=
  ⟨ordinaryIndex h v j, (ordinaryIndex_lt v j).trans_le (Nat.le_add_right _ _)⟩

def terminalClone {V h T : ℕ} (t : Fin T) : Fin (clones V h T) :=
  ⟨ordinary V h+t, Nat.add_lt_add_left t.isLt _⟩

theorem ordinaryIndex_injective {h v j u k : ℕ} (hj : j < h+1) (hk : k < h+1)
    (same : ordinaryIndex h v j = ordinaryIndex h u k) : v = u ∧ j = k := by
  have remainder := congrArg (· % (h+1)) same
  simp only [ordinaryIndex, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj,
    Nat.mod_eq_of_lt hk] at remainder
  unfold ordinaryIndex at same
  rw [remainder] at same
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0 < h+1) (Nat.add_right_cancel same), remainder⟩

theorem ordinaryClone_injective {V h T : ℕ} {v u : Fin V} {j k : Fin (h+1)}
    (same : ordinaryClone (T := T) v j = ordinaryClone u k) : v = u ∧ j = k := by
  have vals := congrArg Fin.val same
  have eq := ordinaryIndex_injective j.isLt k.isLt vals
  exact ⟨Fin.ext eq.1, Fin.ext eq.2⟩

theorem ordinary_ne_terminal {V h T : ℕ} (v : Fin V) (j : Fin (h+1)) (t : Fin T) :
    ordinaryClone (T := T) v j ≠ terminalClone t := by
  intro same
  have eq := congrArg Fin.val same
  have before := ordinaryIndex_lt v j
  change ordinaryIndex h v j = ordinary V h+t at eq
  omega

theorem clone_cases {V h T : ℕ} (a : Fin (clones V h T)) :
    (∃ (v : Fin V) (j : Fin (h+1)), a = ordinaryClone v j) ∨
      ∃ t : Fin T, a = terminalClone t := by
  by_cases old : a.val < ordinary V h
  · have vertex : a.val / (h+1) < V := (Nat.div_lt_iff_lt_mul (by omega)).mpr old
    let v : Fin V := ⟨a.val/(h+1), vertex⟩
    let j : Fin (h+1) := ⟨a.val%(h+1), Nat.mod_lt _ (by omega)⟩
    refine Or.inl ⟨v, j, Fin.ext ?_⟩
    dsimp [ordinaryClone, ordinaryIndex, v, j]
    simpa only [Nat.mul_comm] using (Nat.div_add_mod a.val (h+1)).symm
  · have less := a.isLt
    have terminal : a.val-ordinary V h < T := by unfold clones at less; omega
    refine Or.inr ⟨⟨a.val-ordinary V h, terminal⟩, Fin.ext ?_⟩
    dsimp [terminalClone]
    omega

theorem ordinary_data_before {V h : ℕ} (v : Fin V) (i : Fin h) (j : Fin (h+1)) :
    GraphLayers.copyBase V h v+i.val*(h+1)+j.val < GraphClone.workspaceEnd V h ∧
      GraphCoordinates.nodeAddress V h v i j < GraphClone.workspaceEnd V h := by
  have proportion := (proportion_range v i j).2
  have node := (address_range .product v i j).2
  simp only [address, base, rows, RectCounter.rank, entries] at node
  unfold GraphClone.workspaceEnd GraphCoordinates.openingBase
  constructor
  · omega
  · dsimp [GraphCoordinates.nodeAddress]
    omega

theorem opening_before {V h : ℕ} (v : Fin V) (j : Fin (h+1)) :
    GraphCoordinates.openingAddress V h v j < GraphClone.workspaceEnd V h := by
  have less := ordinaryIndex_lt v j
  unfold GraphCoordinates.openingAddress GraphClone.workspaceEnd ordinary ordinaryIndex at *
  omega

theorem node_range {V h T : ℕ} (i : Fin h) (a : Fin (clones V h T)) :
    nodesBase V h T ≤ nodeAddress V h T i a ∧
      nodeAddress V h T i a < origin V h T := by
  have less := PlacedTransport.pair_lt i.isLt a.isLt
  unfold nodeAddress origin
  omega

theorem q_range {V h T : ℕ} (i : Fin h) (a : Fin (clones V h T)) :
    qBase V h T ≤ qAddress V h T i a ∧ qAddress V h T i a < flowBase V h T := by
  have less := PlacedTransport.pair_lt i.isLt a.isLt
  unfold qAddress flowBase
  omega

theorem terminal_range {V h T : ℕ} (i : Fin h) (t : Fin T) :
    terminalBase V h T ≤ terminalAddress V h T i t ∧ terminalAddress V h T i t < inputEnd V h T := by
  have less := PlacedTransport.pair_lt i.isLt t.isLt
  unfold terminalAddress inputEnd
  omega

theorem source_before_nodes (V h T : ℕ) : GraphClone.workspaceEnd V h ≤ nodesBase V h T := by
  unfold nodesBase
  omega

theorem nodes_before_q (V h T : ℕ) : origin V h T < qBase V h T := by
  unfold qBase
  omega

theorem outputs_before_terminal (V h T : ℕ) : flowBase V h T ≤ terminalBase V h T := by
  unfold terminalBase outputBase
  omega

theorem source_low (V h : ℕ) : 6 ≤ GraphClone.workspaceEnd V h := by
  unfold GraphClone.workspaceEnd GraphCoordinates.openingBase GraphCoordinates.nodeBase GraphLayers.sortedBase
  omega

theorem node_q_different {V h T : ℕ} (i k : Fin h) (a b : Fin (clones V h T)) :
    nodeAddress V h T i a ≠ qAddress V h T k b := by
  have first := (node_range i a).2
  have second := (q_range k b).1
  have separate := nodes_before_q V h T
  omega

theorem pair_injective {C i a k b : ℕ} (ha : a < C) (hb : b < C)
    (same : i*C+a = k*C+b) : i = k ∧ a = b := by
  have remainder := congrArg (· % C) same
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at remainder
  rw [remainder] at same
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel same), remainder⟩

theorem nodeAddress_injective {V h T : ℕ} {i k : Fin h} {a b : Fin (clones V h T)}
    (same : nodeAddress V h T i a = nodeAddress V h T k b) : i = k ∧ a = b := by
  have eq : i.val*clones V h T+a.val = k.val*clones V h T+b.val := by
    unfold nodeAddress at same
    omega
  have pair := pair_injective a.isLt b.isLt eq
  exact ⟨Fin.ext pair.1, Fin.ext pair.2⟩

theorem qAddress_injective {V h T : ℕ} {i k : Fin h} {a b : Fin (clones V h T)}
    (same : qAddress V h T i a = qAddress V h T k b) : i = k ∧ a = b := by
  have eq : i.val*clones V h T+a.val = k.val*clones V h T+b.val := by
    unfold qAddress at same
    omega
  have pair := pair_injective a.isLt b.isLt eq
  exact ⟨Fin.ext pair.1, Fin.ext pair.2⟩

end BuyAtBulkTight.Tariff.RationalMachine.CloneAssembly
