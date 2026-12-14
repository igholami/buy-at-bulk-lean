import BuyAtBulkTight.Solver.ExecutableIntegerInput

set_option autoImplicit false

/-!
# A fixed record layout for canonical MCF input construction

Each input field has a three-word record: a raw/integer tag, a sign word,
and a magnitude. Endpoints and vertex/arc counts are raw words; capacities,
costs, and demands receive canonical signed-integer encodings. The records
preserve the original instance ordering, including its exact finite indices.
-/

namespace BuyAtBulkTight.Solver.ExecutableInputLayout

open MinCostFlow

inductive Token where
  | raw (value : ℕ)
  | integer (value : ℤ)

def Token.value : Token → ℤ
  | .raw value => value
  | .integer value => value

def Token.words : Token → List ℕ
  | .raw value => [0, 0, value]
  | .integer value => [1, if value < 0 then 1 else 0, value.natAbs]

def Token.encode (h : ℕ) : Token → List ℕ
  | .raw value => [value]
  | .integer value => encodeInt h value

def records (tokens : List Token) : List ℕ := tokens.flatMap Token.words

def encoding (h : ℕ) (tokens : List Token) : List ℕ := tokens.flatMap (Token.encode h)

def bits (tokens : List Token) : ℕ := (tokens.map (fun token => intBits token.value)).sum

@[simp] theorem Token.words_length (token : Token) : token.words.length = 3 := by
  cases token <;> rfl

theorem records_length (tokens : List Token) : (records tokens).length = 3 * tokens.length := by
  induction tokens with
  | nil => rfl
  | cons token tokens induction =>
      simp only [records, List.flatMap_cons, List.length_append, Token.words_length,
        List.length_cons, Nat.mul_succ] at *
      omega

@[simp] theorem records_cons (token : Token) (tokens : List Token) :
    records (token :: tokens) = token.words ++ records tokens := rfl

@[simp] theorem encoding_cons (h : ℕ) (token : Token) (tokens : List Token) :
    encoding h (token :: tokens) = token.encode h ++ encoding h tokens := rfl

@[simp] theorem bits_append (tokens other : List Token) :
    bits (tokens ++ other) = bits tokens + bits other := by
  simp only [bits, List.map_append, List.sum_append]

def edgeTokens (edge : Edge) : List Token :=
  [.raw edge.tail, .raw edge.head, .integer edge.lower, .integer edge.upper, .integer edge.cost]

def instanceTokens (I : Instance) : List Token :=
  [.raw I.n, .raw I.m] ++ I.edges.flatMap edgeTokens ++ I.demand.map Token.integer

theorem encoding_edgeTokens (h : ℕ) (edge : Edge) :
    encoding h (edgeTokens edge) = edge.encode h := by
  simp [encoding, edgeTokens, Token.encode, Edge.encode]

theorem bits_edgeTokens (edge : Edge) : bits (edgeTokens edge) = edge.bits := by
  simp only [bits, edgeTokens, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Token.value, Nat.add_zero, Edge.bits]
  omega

theorem bits_flatMap_edgeTokens (edges : List Edge) :
    bits (edges.flatMap edgeTokens) = (edges.map Edge.bits).sum := by
  induction edges with
  | nil => rfl
  | cons edge edges induction =>
      simp only [List.flatMap_cons, bits_append, bits_edgeTokens, induction,
        List.map_cons, List.sum_cons]

theorem instance_bits (I : Instance) : bits (instanceTokens I) = I.bitLength := by
  simp only [instanceTokens, bits_append, bits_flatMap_edgeTokens]
  simp [bits, Token.value, Instance.bitLength, List.map_map, Function.comp_def, Nat.add_assoc]

/-- No integer value, sign, index, or order is changed by the record view. -/
theorem instance_encoding (I : Instance) :
    I.encode = I.limbWidth :: encoding I.limbWidth (instanceTokens I) := by
  have edges (edges : List Edge) (h : ℕ) :
      encoding h (edges.flatMap edgeTokens) = edges.flatMap (Edge.encode h) := by
    induction edges with
    | nil => rfl
    | cons edge edges induction =>
        change encoding h (edgeTokens edge ++ edges.flatMap edgeTokens) = _
        rw [encoding, List.flatMap_append]
        change encoding h (edgeTokens edge) ++ encoding h (edges.flatMap edgeTokens) = _
        rw [encoding_edgeTokens, induction]
        rfl
  simp only [Instance.encode, instanceTokens, encoding, List.flatMap_append]
  change I.limbWidth :: I.n :: I.m :: _ =
    I.limbWidth :: ([I.n, I.m] ++
      encoding I.limbWidth (I.edges.flatMap edgeTokens) ++
      (I.demand.map Token.integer).flatMap (Token.encode I.limbWidth))
  rw [edges]
  simp only [List.flatMap_map, Token.encode, List.cons_append, List.nil_append]

theorem instance_tokens_length (I : Instance) :
    (instanceTokens I).length = 2 + 5 * I.m + I.demand.length := by
  have edgeLength (edges : List Edge) : (edges.flatMap edgeTokens).length = 5 * edges.length := by
    induction edges with
    | nil => rfl
    | cons edge edges induction =>
        simp only [List.flatMap_cons, List.length_append, edgeTokens, List.length_cons,
          List.length_nil, induction, Nat.mul_succ]
        omega
  simp only [instanceTokens, List.length_append, List.length_cons, List.length_nil,
    edgeLength, List.length_map, Instance.m]

end BuyAtBulkTight.Solver.ExecutableInputLayout

#print axioms BuyAtBulkTight.Solver.ExecutableInputLayout.instance_encoding
