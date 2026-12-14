import BuyAtBulkTight.Solver.ExecutableGraphRecords
import BuyAtBulkTight.Solver.ExecutableRecordRecovery
import BuyAtBulkTight.Solver.ExecutableRepeatedRecords

set_option autoImplicit false

/-!
# The exact native recovery fields constructed from its graph records

This identifies the ordered arc scan and the final demand block with the
actual second instance used by `Native.runWithState`. The graph records
contain every unperturbed cost and active auxiliary capacity. Demands are
minus one at each old vertex and the old vertex count at the new source.
-/

noncomputable section

namespace BuyAtBulkTight.Solver.ExecutableRecoveryFields

open MinCostFlow MinCostFlow.Scaling ExecutableInputLayout ExecutableGraphRecords

def graphArcs (J : Circulation) : List ArcRecord :=
  List.ofFn (fun e => ⟨(J.tail e).val, (J.head e).val, J.capacity e, J.cost e⟩)

theorem solverWords_eq (J : Circulation) :
    J.solverWords = J.n :: J.m :: inputWords (graphArcs J) := by
  simp only [Circulation.solverWords, inputWords, graphArcs,
    List.ofFn_eq_map, List.flatMap_map, ArcRecord.words, ExecutableEdgeRecords.edgeWords,
    Circulation.solverEdgeWords]
  rfl

variable {V A : Type*} [Fintype V] [Fintype A] (N : FiniteNetwork V A) (f : A → ℝ)

theorem native_edges :
    (ExecutableRecordRecovery.inputInstance N f).edges.flatMap edgeTokens =
      fieldTokens (graphArcs (N.recoveryGraph f)) := by
  simp only [ExecutableRecordRecovery.inputInstance, ExecutableFinNetworkEncoding.toInstance,
    fieldTokens, graphArcs, List.ofFn_eq_map, List.flatMap_map,
    ExecutableFinNetworkEncoding.edgeData, edgeTokens, ArcRecord.fields,
    ExecutableEdgeRecords.edgeFields]
  rfl

theorem native_demands :
    (ExecutableRecordRecovery.inputInstance N f).demand.map Token.integer =
      List.replicate N.toInstance.n (Token.integer (-1)) ++ [Token.integer (N.toInstance.n : ℤ)] := by
  have sourceDemand : (N.recoveryNetwork f).demand (Fin.last N.toInstance.n) = (N.toInstance.n : ℤ) :=
    (N.recoveryResidual f).shortestRoutingNetwork_source_demand
  change (List.ofFn (N.recoveryNetwork f).demand).map Token.integer = _
  rw [List.ofFn_succ']
  simp only [List.map_concat, Circulation.shortestRoutingNetwork_vertex_demand,
    Circulation.shortestRoutingNetwork_source_demand]
  rw [List.ofFn_const]
  simp only [List.map_replicate, List.concat_eq_append, sourceDemand]

/-- The complete canonical record list is exactly headers, the ordered
five-field arc blocks, and the concrete super-source demand block. -/
theorem native_fields :
    instanceTokens (ExecutableRecordRecovery.inputInstance N f) =
      [.raw (N.recoveryGraph f).n, .raw (N.recoveryGraph f).m] ++
        fieldTokens (graphArcs (N.recoveryGraph f)) ++
        (List.replicate N.toInstance.n (Token.integer (-1)) ++ [Token.integer (N.toInstance.n : ℤ)]) := by
  unfold instanceTokens
  rw [native_edges, native_demands]
  rw [ExecutableFinNetworkEncoding.toInstance_m]
  rfl

theorem native_record_words :
    records (instanceTokens (ExecutableRecordRecovery.inputInstance N f)) =
      [0, 0, (N.recoveryGraph f).n] ++ [0, 0, (N.recoveryGraph f).m] ++
        outputWords (graphArcs (N.recoveryGraph f)) ++
        ExecutableRepeatedRecords.outputWords N.toInstance.n 1 1 1 ++ [1, 0, N.toInstance.n] := by
  have sourceNotNegative : ¬ (N.toInstance.n : ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg _)
  rw [native_fields]
  simp [records, outputWords, ExecutableRepeatedRecords.outputWords, Token.words,
    List.flatMap_replicate, sourceNotNegative, List.append_assoc]

theorem native_record_length :
    (records (instanceTokens (ExecutableRecordRecovery.inputInstance N f))).length =
      9 + 15 * (N.recoveryGraph f).m + 3 * N.toInstance.n := by
  rw [native_record_words]
  simp only [List.length_append, List.length_cons, List.length_nil,
    outputWords_length, graphArcs, List.length_ofFn, ExecutableRepeatedRecords.outputWords_length]
  omega

end BuyAtBulkTight.Solver.ExecutableRecoveryFields

#print axioms BuyAtBulkTight.Solver.ExecutableRecoveryFields.native_fields
