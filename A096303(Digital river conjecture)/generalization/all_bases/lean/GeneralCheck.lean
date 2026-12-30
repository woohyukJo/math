import Classification.General.Increasing
import Classification.General.HeightChoice
import Classification.General.ObstructionData
import Classification.General.EarlyRectangle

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
