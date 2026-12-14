import BuyAtBulkTight.All

/-! The assembled theorem uses `type_of%` to preserve the exact type of each declaration. -/

set_option autoImplicit false
set_option maxRecDepth 10000
noncomputable section

theorem BuyAtBulkTight.mathematical_results :
  (type_of% @BuyAtBulkTight.Rounding.natural_lp_rounding_69) ∧
  (type_of% @BuyAtBulkTight.Rounding.natural_lp_rounding_121) ∧
  (type_of% @BuyAtBulkTight.Rounding.roundingHeight_eq_ceil) ∧
  (type_of% @BuyAtBulkTight.Rounding.natural_lp_real_optimum_rounding) ∧
  (type_of% @BuyAtBulkTight.Spanner.TreeFamily.all_pairs_general_spanner_exists) ∧
  (type_of% @BuyAtBulkTight.Spanner.TreeFamily.all_pairs_path_spanner_exists) ∧
  (type_of% @BuyAtBulkTight.Spanner.TreeFamily.weighted_spanner_exists) ∧
  (type_of% @BuyAtBulkTight.Spanner.IndexedPathFamily.available_all_pairs_spanner_exists) ∧
  (type_of% @BuyAtBulkTight.Spanner.IndexedPathFamily.available_weighted_spanner_exists) ∧
  (type_of% @BuyAtBulkTight.Rounding.natural_lp_tradeoff) ∧
  (type_of% @BuyAtBulkTight.Marginal.natural_lp_objective_marginals) ∧
  (type_of% @BuyAtBulkTight.Marginal.natural_lp_prescribed_marginals) ∧
  (type_of% @BuyAtBulkTight.Marginal.independentObjectiveList_spec) ∧
  (type_of% @BuyAtBulkTight.Marginal.independentObjectiveList_reprice) ∧
  (type_of% @BuyAtBulkTight.Marginal.independentPrescribedList_spec) ∧
  (type_of% @BuyAtBulkTight.Marginal.independentPrescribedList_reprice) ∧
  (type_of% @BuyAtBulkTight.Marginal.independentGraphObjectiveList_spec) ∧
  (type_of% @BuyAtBulkTight.Marginal.independentGraphObjectiveList_reprice) ∧
  (type_of% @BuyAtBulkTight.Marginal.independentGraphPrescribedList_spec) ∧
  (type_of% @BuyAtBulkTight.Marginal.independentGraphPrescribedList_reprice) ∧
  (type_of% @BuyAtBulkTight.LowerBound.EdgeGap.edge_exact_gap_exists) ∧
  (type_of% @BuyAtBulkTight.LowerBound.EdgeGap.rooted_gap) ∧
  (type_of% @BuyAtBulkTight.LowerBound.node_total_cost_gap) ∧
  (type_of% @BuyAtBulkTight.LowerBound.EdgeGap.unit_replication_gap_with_encoding) ∧
  (type_of% @BuyAtBulkTight.LowerBound.SetCoverReduction.preserves_budget) ∧
  (type_of% @BuyAtBulkTight.LowerBound.EdgeGap.priority_deadline_gap) ∧
  (type_of% @BuyAtBulkTight.Priority.natural_lp_priority_forest) ∧
  (type_of% @BuyAtBulkTight.Priority.natural_lp_priority_tree_cost) ∧
  (type_of% @BuyAtBulkTight.Priority.edge_cut_lp_iff_path_lp) ∧
  (type_of% @BuyAtBulkTight.Priority.edge_cut_priority_tree) ∧
  (type_of% @BuyAtBulkTight.Tariff.GraphLayers.universal_graph_routing_family) ∧
  (type_of% @BuyAtBulkTight.Tariff.GraphLayers.finite_menu_real_optimum_rounding) ∧
  (type_of% @BuyAtBulkTight.Tariff.GraphLayers.concave_oracle_optimum_rounding) ∧
  (type_of% @BuyAtBulkTight.Tariff.GraphLayers.subadditive_oracle_optimum_rounding) ∧
  (type_of% @BuyAtBulkTight.Tariff.GraphLayers.cable_graph_approximation) ∧
  (type_of% @BuyAtBulkTight.Solver.GraphSolver.run_accuracy) ∧
  (type_of% @BuyAtBulkTight.Solver.GraphSolver.combinatorial_69_rounding) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.Original.run_accuracy) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.Original.sequential_69_rounding) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.SparseOriginal.run_accuracy) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.SparseOriginal.sequential_69_rounding) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.SparseOriginal.compactNodePaths_spec) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.SparseOriginal.compactPaths_spec) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.SparseGraphOnly.run_none_iff) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.SparseGraphOnly.run_accuracy) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.ResourceSystem.solveExecution_calls) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.ResourceSystem.bestIndex_earliest) ∧
  (type_of% @BuyAtBulkTight.LowerBound.EdgeGap.chosen_vertex_bound) ∧
  (type_of% @BuyAtBulkTight.LowerBound.EdgeGap.chosen_edge_bound) ∧
  (type_of% @BuyAtBulkTight.LowerBound.node_common_sink_gap) ∧
  (type_of% @BuyAtBulkTight.LowerBound.EdgeGap.edge_exact_gap_paid_path_exists) ∧
  (type_of% @BuyAtBulkTight.Spanner.TreeFamily.CoverState.classified_ball_routes) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.ResourceSystem.expand_compressedOpeningAt) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.ResourceSystem.recordedPrefix_flow_eq_compressedResponse) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.GraphBridge.rounded_restricted_system_positiveResource_card_le) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.SparseRestricted.roundedOracle_integer_update) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.IntegerUpdates.update_intermediate_bounds) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.IntegerUpdates.discount_intermediate_bounds) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.splitNetwork_exists_bounded_potential_recovery) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.splitNetwork_recovery_input_magnitudes) ∧
  (type_of% @BuyAtBulkTight.Solver.FiniteNetwork.PotentialRecovery.partial_run_label_natAbs_le) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.graphExcessData_bounded_encoding) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.graphExcessData_price_eq_recovered) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.graphExcessOracle_price_eq_recovered) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.perturbedSplitNetwork_input_magnitudes) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.perturbedSplitNetwork_cost_bits) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.OriginalParameterBounds.rounded_restricted_system_positiveResource_card_le_graphSize) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.OriginalParameterBounds.outputDenominator_le_graphSize) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.OriginalParameterBounds.outputDenominator_bits_graphSize) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.OriginalParameterBounds.costScale_bits) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.OriginalParameterBounds.coefficientBound_bits) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.OriginalParameterBounds.output_sweepCount_le_graphSize) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.OriginalParameterBounds.accuracyReciprocal_le) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.SparseRestricted.roundedOracle_input_contract) ∧
  (type_of% @BuyAtBulkTight.Solver.Sequential.SparseRestricted.roundedOracle_actual_recovery_bounds) := by
  exact ⟨@BuyAtBulkTight.Rounding.natural_lp_rounding_69,
    @BuyAtBulkTight.Rounding.natural_lp_rounding_121,
    @BuyAtBulkTight.Rounding.roundingHeight_eq_ceil,
    @BuyAtBulkTight.Rounding.natural_lp_real_optimum_rounding,
    @BuyAtBulkTight.Spanner.TreeFamily.all_pairs_general_spanner_exists,
    @BuyAtBulkTight.Spanner.TreeFamily.all_pairs_path_spanner_exists,
    @BuyAtBulkTight.Spanner.TreeFamily.weighted_spanner_exists,
    @BuyAtBulkTight.Spanner.IndexedPathFamily.available_all_pairs_spanner_exists,
    @BuyAtBulkTight.Spanner.IndexedPathFamily.available_weighted_spanner_exists,
    @BuyAtBulkTight.Rounding.natural_lp_tradeoff,
    @BuyAtBulkTight.Marginal.natural_lp_objective_marginals,
    @BuyAtBulkTight.Marginal.natural_lp_prescribed_marginals,
    @BuyAtBulkTight.Marginal.independentObjectiveList_spec,
    @BuyAtBulkTight.Marginal.independentObjectiveList_reprice,
    @BuyAtBulkTight.Marginal.independentPrescribedList_spec,
    @BuyAtBulkTight.Marginal.independentPrescribedList_reprice,
    @BuyAtBulkTight.Marginal.independentGraphObjectiveList_spec,
    @BuyAtBulkTight.Marginal.independentGraphObjectiveList_reprice,
    @BuyAtBulkTight.Marginal.independentGraphPrescribedList_spec,
    @BuyAtBulkTight.Marginal.independentGraphPrescribedList_reprice,
    @BuyAtBulkTight.LowerBound.EdgeGap.edge_exact_gap_exists,
    @BuyAtBulkTight.LowerBound.EdgeGap.rooted_gap,
    @BuyAtBulkTight.LowerBound.node_total_cost_gap,
    @BuyAtBulkTight.LowerBound.EdgeGap.unit_replication_gap_with_encoding,
    @BuyAtBulkTight.LowerBound.SetCoverReduction.preserves_budget,
    @BuyAtBulkTight.LowerBound.EdgeGap.priority_deadline_gap,
    @BuyAtBulkTight.Priority.natural_lp_priority_forest,
    @BuyAtBulkTight.Priority.natural_lp_priority_tree_cost,
    @BuyAtBulkTight.Priority.edge_cut_lp_iff_path_lp,
    @BuyAtBulkTight.Priority.edge_cut_priority_tree,
    @BuyAtBulkTight.Tariff.GraphLayers.universal_graph_routing_family,
    @BuyAtBulkTight.Tariff.GraphLayers.finite_menu_real_optimum_rounding,
    @BuyAtBulkTight.Tariff.GraphLayers.concave_oracle_optimum_rounding,
    @BuyAtBulkTight.Tariff.GraphLayers.subadditive_oracle_optimum_rounding,
    @BuyAtBulkTight.Tariff.GraphLayers.cable_graph_approximation,
    @BuyAtBulkTight.Solver.GraphSolver.run_accuracy,
    @BuyAtBulkTight.Solver.GraphSolver.combinatorial_69_rounding,
    @BuyAtBulkTight.Solver.Sequential.Original.run_accuracy,
    @BuyAtBulkTight.Solver.Sequential.Original.sequential_69_rounding,
    @BuyAtBulkTight.Solver.Sequential.SparseOriginal.run_accuracy,
    @BuyAtBulkTight.Solver.Sequential.SparseOriginal.sequential_69_rounding,
    @BuyAtBulkTight.Solver.Sequential.SparseOriginal.compactNodePaths_spec,
    @BuyAtBulkTight.Solver.Sequential.SparseOriginal.compactPaths_spec,
    @BuyAtBulkTight.Solver.Sequential.SparseGraphOnly.run_none_iff,
    @BuyAtBulkTight.Solver.Sequential.SparseGraphOnly.run_accuracy,
    @BuyAtBulkTight.Solver.Sequential.ResourceSystem.solveExecution_calls,
    @BuyAtBulkTight.Solver.Sequential.ResourceSystem.bestIndex_earliest,
    @BuyAtBulkTight.LowerBound.EdgeGap.chosen_vertex_bound,
    @BuyAtBulkTight.LowerBound.EdgeGap.chosen_edge_bound,
    @BuyAtBulkTight.LowerBound.node_common_sink_gap,
    @BuyAtBulkTight.LowerBound.EdgeGap.edge_exact_gap_paid_path_exists,
    @BuyAtBulkTight.Spanner.TreeFamily.CoverState.classified_ball_routes,
    @BuyAtBulkTight.Solver.Sequential.ResourceSystem.expand_compressedOpeningAt,
    @BuyAtBulkTight.Solver.Sequential.ResourceSystem.recordedPrefix_flow_eq_compressedResponse,
    @BuyAtBulkTight.Solver.Sequential.GraphBridge.rounded_restricted_system_positiveResource_card_le,
    @BuyAtBulkTight.Solver.Sequential.SparseRestricted.roundedOracle_integer_update,
    @BuyAtBulkTight.Solver.Sequential.IntegerUpdates.update_intermediate_bounds,
    @BuyAtBulkTight.Solver.Sequential.IntegerUpdates.discount_intermediate_bounds,
    @BuyAtBulkTight.Solver.Sequential.splitNetwork_exists_bounded_potential_recovery,
    @BuyAtBulkTight.Solver.Sequential.splitNetwork_recovery_input_magnitudes,
    @BuyAtBulkTight.Solver.FiniteNetwork.PotentialRecovery.partial_run_label_natAbs_le,
    @BuyAtBulkTight.Solver.Sequential.graphExcessData_bounded_encoding,
    @BuyAtBulkTight.Solver.Sequential.graphExcessData_price_eq_recovered,
    @BuyAtBulkTight.Solver.Sequential.graphExcessOracle_price_eq_recovered,
    @BuyAtBulkTight.Solver.Sequential.perturbedSplitNetwork_input_magnitudes,
    @BuyAtBulkTight.Solver.Sequential.perturbedSplitNetwork_cost_bits,
    @BuyAtBulkTight.Solver.Sequential.OriginalParameterBounds.rounded_restricted_system_positiveResource_card_le_graphSize,
    @BuyAtBulkTight.Solver.Sequential.OriginalParameterBounds.outputDenominator_le_graphSize,
    @BuyAtBulkTight.Solver.Sequential.OriginalParameterBounds.outputDenominator_bits_graphSize,
    @BuyAtBulkTight.Solver.Sequential.OriginalParameterBounds.costScale_bits,
    @BuyAtBulkTight.Solver.Sequential.OriginalParameterBounds.coefficientBound_bits,
    @BuyAtBulkTight.Solver.Sequential.OriginalParameterBounds.output_sweepCount_le_graphSize,
    @BuyAtBulkTight.Solver.Sequential.OriginalParameterBounds.accuracyReciprocal_le,
    @BuyAtBulkTight.Solver.Sequential.SparseRestricted.roundedOracle_input_contract,
    @BuyAtBulkTight.Solver.Sequential.SparseRestricted.roundedOracle_actual_recovery_bounds⟩
