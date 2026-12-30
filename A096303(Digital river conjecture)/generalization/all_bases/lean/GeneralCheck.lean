import Classification.General.Increasing
import Classification.General.HeightChoice
import Classification.General.ObstructionData
import Classification.General.EarlyRectangle
import Classification.General.RequestsCounts
import Classification.General.JointRectangle
import Classification.General.FastCell
import Classification.General.OuterTransfer
import Classification.General.FastPlacement
import Classification.General.ReverseChart
import Classification.General.MassSlackRows
import Classification.General.LinePrice
import Classification.General.LimitPrice
import Classification.General.SelectedEntrance
import Classification.General.HoldGroups
import Classification.General.Rigidity
import Classification.General.LinearComparison
import Classification.General.CoarseExtremal
import Classification.General.CoefficientGrowth
import Classification.General.NegativeFloor
import Classification.General.LinearReverse

/- Kernel-only part of the all-base proof. Check the declarations independently
   of the original classification audit. -/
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
#print axioms Classification.General.FiniteEntrance.last_marked
#print axioms Classification.General.FiniteEntrance.PhysicalPath.of_estimates
#print axioms Classification.General.FiniteEntrance.PhysicalPath.hit
#print axioms Classification.General.FiniteEntrance.RowSuccess.of_progression
#print axioms Classification.General.FiniteEntrance.row_after_eight
#print axioms Classification.General.finite_exact_cycles
#print axioms Classification.General.finite_meet_iff
#print axioms Classification.General.FiniteEntrance.FirstEntry.offset_le
#print axioms Classification.General.FiniteEntrance.FirstEntry.accepted_iff
#print axioms Classification.General.BridgeBoundary.first_entry
#print axioms Classification.General.BridgeBoundary.entry_phase
#print axioms Classification.General.FiniteEntrance.row_preceding
#print axioms Classification.General.FiniteEntrance.row_entries
#print axioms Classification.General.Chart.step_position
#print axioms Classification.General.Chart.reset
#print axioms Classification.General.Chart.local_phase
#print axioms Classification.General.Chart.normal_advance
#print axioms Classification.General.Chart.run_normal
#print axioms Classification.General.Chart.holdAt_iff
#print axioms Classification.General.Chart.terminal_position
#print axioms Classification.General.FiniteEntrance.blockMark_raw
#print axioms Classification.General.FiniteEntrance.FirstEntry.mark_iff
#print axioms Classification.General.FiniteEntrance.FirstEntry.after_last
#print axioms Classification.General.Reverse.raise_coefficient
#print axioms Classification.General.Reverse.bounded
#print axioms Classification.General.Reverse.Bounded.pivot
#print axioms Classification.General.Reverse.affine_tight
#print axioms Classification.General.Reverse.relative_bound
#print axioms Classification.General.Chart.trace_of_reverse
#print axioms Classification.General.BridgeBoundary.trace_from_entry
#print axioms Classification.General.BridgeBoundary.block_trace
#print axioms Classification.General.BlockTrace.exit_cases
#print axioms Classification.General.eventual_tight_block_traces
#print axioms Classification.General.Mass.Slack.scalar_margins
#print axioms Classification.General.Mass.Slack.support_margins
#print axioms Classification.General.Mass.Slack.interval_margins
#print axioms Classification.General.Mass.Slack.Vanishing.near
#print axioms Classification.General.Mass.Slack.Near.entry
#print axioms Classification.General.Mass.Slack.Approximation.no_hit
#print axioms Classification.General.Mass.Slack.Listed.no_hit
#print axioms Classification.General.Requests.row_margins
#print axioms Classification.General.Requests.Covered.simultaneous
#print axioms Classification.General.LinePrice.line_bound
#print axioms Classification.General.LinePrice.scalar_budget
#print axioms Classification.General.LinePrice.step_budget
#print axioms Classification.General.LinePrice.follows
#print axioms Classification.General.LinePrice.no_hit
#print axioms Classification.General.LinePrice.Rate.Allows.transfer
#print axioms Classification.General.LinePrice.Approximable.single
#print axioms Classification.General.LinePrice.Approximable.increment
#print axioms Classification.General.LinePrice.Sampled.listed
#print axioms Classification.General.LinePrice.Sampled.no_hit
#print axioms Classification.General.LinePrice.sampled_row
#print axioms Classification.General.Obstruction.row_groups
#print axioms Classification.General.Obstruction.groups_dvd_width
#print axioms Classification.General.Obstruction.row_period
#print axioms Classification.General.Obstruction.HasGroup.unique
#print axioms Classification.General.FiniteEntrance.FirstEntry.normal_at
#print axioms Classification.General.FiniteEntrance.GroupAt.realized
#print axioms Classification.General.FiniteEntrance.GroupAt.next
#print axioms Classification.General.FiniteEntrance.GroupAt.next_of_miss
#print axioms Classification.General.FiniteEntrance.PhysicalPath.of_group_estimates
#print axioms Classification.General.HeightRows.Grid.nodup_selected
#print axioms Classification.General.HeightRows.Grid.fraction
#print axioms Classification.General.HeightRows.Grid.square_bounds
#print axioms Classification.General.HeightRows.Grid.avoid_union
#print axioms Classification.General.HeightRows.interval_growth
#print axioms Classification.General.HeightRows.SparseAt.progression
#print axioms Classification.General.HeightRows.UniformNegligible.avoid
#print axioms Classification.General.HeightRows.avoid_finite_shifts
#print axioms Classification.General.fixed_window_budget
#print axioms Classification.General.fast_heights
#print axioms Classification.General.HeightFamily.meet
#print axioms Classification.General.ShiftControl.place
#print axioms Classification.General.ShiftControl.meet
#print axioms Classification.General.FiniteEntrance.RowPair.nonzero_odd
#print axioms Classification.General.FiniteEntrance.RowSuccess.of_shifts
#print axioms Classification.General.Mass.levelMass_total
#print axioms Classification.General.Mass.levelMass_cumulative
#print axioms Classification.General.Mass.good_mass_lower
#print axioms Classification.General.Mass.jump_charge
#print axioms Classification.General.Mass.path_charge
#print axioms Classification.General.Mass.linear_comparison_of_price
#print axioms Classification.General.Mass.unit_stride_linear
#print axioms Classification.General.Mass.linear_forward
#print axioms Classification.General.ExtremalCell.find_from
#print axioms Classification.General.ExtremalCell.Flat.between
#print axioms Classification.General.ExtremalCell.Flat.mixed
#print axioms Classification.General.ExtremalCell.find_bernoulli
#print axioms Classification.General.CoarseExtremal.LevelCaps.fixed
#print axioms Classification.General.CoarseExtremal.Records.diagonal
#print axioms Classification.General.CoarseExtremal.Records.total
#print axioms Classification.General.CoarseExtremal.Diagonal.linear
#print axioms Classification.General.CoarseExtremal.Diagonal.strict
#print axioms Classification.General.AlignedPrice.cumulative_prefix
#print axioms Classification.General.AlignedPrice.exact_price
#print axioms Classification.General.AlignedPrice.proportional_le
#print axioms Classification.General.Rigidity.matching_length
#print axioms Classification.General.Rigidity.equal_fractions
#print axioms Classification.General.Rigidity.two_levels
#print axioms Classification.General.Rigidity.line_and_price
#print axioms Classification.General.Mass.comparison_price_grouped
#print axioms Classification.General.Mass.coefficient_growth
#print axioms Classification.General.Mass.coefficient_discount
#print axioms Classification.General.Mass.discounted_growth
#print axioms Classification.General.negative_floor
#print axioms Classification.General.Reverse.segment_linear
#print axioms Classification.General.Reverse.Segment.linear_of_price
