import DRCore
import DRPhase
import DRCert
import DRLap
import DRDensity
import Main

/-! Axiom report. `check.sh` fails if any line mentions `sorryAx`. -/

-- the reduction (pure: no native_decide)
#print axioms DR.conjecture_of_certificates
#print axioms DR.cert_mono
#print axioms DR.bitbudget
#print axioms DR.downward
#print axioms DR.family
#print axioms DR.conjecture_of_openTarget
#print axioms DR.cert_of_boxMerge
-- appendix F.3
#print axioms DR.meet_iff_phase_zero
#print axioms DR.merge_next_iff
#print axioms DR.merge_next_small_gap
#print axioms DR.bracket_step
#print axioms DR.collision_one
#print axioms DR.T_dyadic
#print axioms DR.gap_step
#print axioms DR.s2_trailing_ones
#print axioms DR.gap_one_law
#print axioms DR.gap_one_next_residue
#print axioms DR.linearize
#print axioms DR.lin_window
#print axioms DR.funnel
-- concrete certificates (native_decide)
#print axioms DR.cert64
#print axioms DR.descent_1024
#print axioms DR.verified_below

#print axioms DR.crossing_window
#print axioms DR.forced_merge
#print axioms DR.forced_merge_ap
#print axioms DR.main_hits_window
#print axioms DR.main_block_floor
-- appendix F.40: ascending lap lemma
#print axioms DR.lap_up
#print axioms DR.conjecture_of_scales
#print axioms DR.conjecture_of_scales_two
#print axioms DR.below_of_boxMerge_two
#print axioms DR.verified_below_tower
-- path H: discrete skeleton of the natural-density route
#print axioms DR.absorb
#print axioms DR.slot_identity
#print axioms DR.slot_embedded
#print axioms DR.sync_block
#print axioms DR.theoremB_of_theoremA
#print axioms DR.window_classes
#print axioms DR.windows_breaks
#print axioms DR.theoremC_scale
#print axioms DR.theoremC
-- the candidate proof (Statement.lean / Main.lean)
#print axioms DR.Cand.conjecture
#print axioms A096303.statement
