import Classification.General.Increasing
import Classification.General.HeightChoice
import Classification.General.ObstructionData
import Classification.General.EarlyRectangle
import Classification.General.RequestsCounts
import Classification.General.JointRectangle
import Classification.General.FastCell
import Classification.General.OuterTransfer
import Classification.General.FastPlacement

/- Kernel-only part of the all-base proof. Check the declarations independently
   of the computational certificates and of the original classification audit. -/
#print axioms Classification.General.digits_prefix
#print axioms Classification.General.digits_complement
#print axioms Classification.General.split_radix
#print axioms Classification.General.digits_pred
#print axioms Classification.General.digit_column
#print axioms Classification.General.digits_complemented_product
#print axioms Classification.General.interpolate
#print axioms Classification.General.choose_sparse_unit
#print axioms Classification.General.choose_height_offset
#print axioms Classification.General.choose_height
#print axioms Classification.General.single_carry
#print axioms Classification.General.exists_row_merge
#print axioms Classification.General.row_merge_repeat
#print axioms Classification.General.term_rowRun
#print axioms Classification.General.increasing_of_cycle
#print axioms Classification.General.Obstruction.mem_column_iff
#print axioms Classification.General.Obstruction.check_iff
#print axioms Classification.General.Obstruction.check_sound
#print axioms Classification.General.Obstruction.entrance
#print axioms Classification.General.Obstruction.row_count
#print axioms Classification.General.Obstruction.group_count
#print axioms Classification.General.Obstruction.all_checked
#print axioms Classification.General.Obstruction.keys_unique
#print axioms Classification.General.Obstruction.rows_cover
#print axioms Classification.General.Obstruction.row_cycle
#print axioms Classification.General.Obstruction.row_first_empty
#print axioms Classification.General.Obstruction.row_entrance
#print axioms Classification.General.bounded_return
#print axioms Classification.General.uniform_period_after
#print axioms Classification.General.cycle_keys_period
#print axioms Classification.General.exactCycles_iff_bounded_power
#print axioms Classification.General.lead_phase_int
#print axioms Classification.General.FreeTrace.pair
#print axioms Classification.General.assign_rows
#print axioms Classification.General.peel_exists
#print axioms Classification.General.join_decreasing
#print axioms Classification.General.DecreasingCertificate.phase
#print axioms Classification.General.left_block_at
#print axioms Classification.General.square_block_step
#print axioms Classification.General.realize_bridge_table
#print axioms Classification.General.PlacementSeed.prepare
#print axioms Classification.General.bridge_placement
#print axioms Classification.General.ready_decreasing
#print axioms Classification.General.Ready.place
#print axioms Classification.General.bridge_with_keys
#print axioms Classification.General.finite_bridge
#print axioms Classification.General.BridgeBoundary.residue
#print axioms Classification.General.BridgeBoundary.entry
#print axioms Classification.General.early_rectangle
#print axioms Classification.General.BoundedEntrance.meet
#print axioms Classification.General.exact_of_entrance
#print axioms Classification.General.Mass.scalar_sound
#print axioms Classification.General.Mass.cumulative_strict
#print axioms Classification.General.Mass.cumulative_refine
#print axioms Classification.General.Mass.Scalar.refined_gap
#print axioms Classification.General.Mass.interval_sound
#print axioms Classification.General.Mass.interval_no_hit
#print axioms Classification.General.Mass.certified_no_hit
#print axioms Classification.General.Mass.scalarCases_checked
#print axioms Classification.General.Mass.supportCases_checked
#print axioms Classification.General.Mass.intervalCases_checked
#print axioms Classification.General.Mass.cut_count
#print axioms Classification.General.Mass.timing_count
#print axioms Classification.General.Mass.timing_distinct
#print axioms Classification.General.Mass.timing_certified
#print axioms Classification.General.Mass.timing_no_hit
#print axioms Classification.General.Requests.sites_iff
#print axioms Classification.General.Requests.check_sound
#print axioms Classification.General.Requests.records_checked
#print axioms Classification.General.Requests.records_rows
#print axioms Classification.General.Requests.row_covered
#print axioms Classification.General.Requests.estimate_covered
#print axioms Classification.General.Requests.Required.survivor
#print axioms Classification.General.Requests.row_requests
#print axioms Classification.General.Requests.site_count
#print axioms Classification.General.Requests.later_site_count
#print axioms Classification.General.Requests.guard_count
#print axioms Classification.General.merge_pairs
#print axioms Classification.General.joint_row_merge
#print axioms Classification.General.joint_increasing_of_cycle
#print axioms Classification.General.LeastKey.eq_of_mod
#print axioms Classification.General.ready_compatible
#print axioms Classification.General.Ready.pack
#print axioms Classification.General.placement_seed_large
#print axioms Classification.General.PlacementSeed.prepare_free
#print axioms Classification.General.scaled_power_window
#print axioms Classification.General.leading_prefix
#print axioms Classification.General.prefix_window
#print axioms Classification.General.prefix_margin
#print axioms Classification.General.paired_prefix_window
#print axioms Classification.General.joint_keys
#print axioms Classification.General.joint_bridge
#print axioms Classification.General.joint_rectangle
#print axioms Classification.General.FreeSquare.residue
#print axioms Classification.General.FreeSquare.entry
#print axioms Classification.General.FreeSquare.last_cell
#print axioms Classification.General.FastCell.digit_cost
#print axioms Classification.General.FastCell.phase
#print axioms Classification.General.CellExit.translate
#print axioms Classification.General.AllLabels.join_cell
#print axioms Classification.General.outer_transfer
#print axioms Classification.General.outer_transfer_phase
#print axioms Classification.General.outer_transfer_label
#print axioms Classification.General.BridgeBoundary.choose
#print axioms Classification.General.FastPlacement.arrive
#print axioms Classification.General.FastPlacement.finish
#print axioms Classification.General.FastPlacement.pair_timed
#print axioms Classification.General.FastPlacement.meet_of_hits
