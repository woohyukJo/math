import DRCand

/-! Axiom report for the candidate proof (round 3 version).
    No `sorryAx` and no `native_decide`: every line should list only `propext`,
    `Classical.choice`, `Quot.sound` (or fewer). -/

-- the assembly
#print axioms DR.Cand.le_Ktow
#print axioms DR.Cand.le_NN
#print axioms DR.Cand.onRiver_trans
#print axioms DR.Cand.conjecture_of_commonPoints
-- Proposition 7
#print axioms DR.Cand.Ktow_pow
#print axioms DR.Cand.signedSeg_split
#print axioms DR.Cand.descent_identity
#print axioms DR.Cand.signedSeg_conj
#print axioms DR.Cand.window_size
#print axioms DR.Cand.time_digit
#print axioms DR.Cand.inner_identity
#print axioms DR.Cand.reset_identity
#print axioms DR.Cand.above_identity
-- Section 2 machinery
#print axioms DR.Cand.pivot
#print axioms DR.Cand.runW_second
#print axioms DR.Cand.rev_dominate
#print axioms DR.Cand.FwdRet.all
-- Lemmas 2, 3, 6 (round 3 §§3–5, 9)
#print axioms DR.Cand.rev_0_17
#print axioms DR.Cand.rev_1_17
#print axioms DR.Cand.rev_mid
#print axioms DR.Cand.asc_low
#print axioms DR.Cand.special0
#print axioms DR.Cand.rev_top
#print axioms DR.Cand.revlem_large
#print axioms DR.Cand.special
#print axioms DR.Cand.asc
-- Section 3 (round 3 §§6–7)
#print axioms DR.Cand.diag_cliff
#print axioms DR.Cand.diag_below
#print axioms DR.Cand.diag_after_pos
#print axioms DR.Cand.diag_after_nonpos
#print axioms DR.Cand.carry_mid
#print axioms DR.Cand.carry_small
#print axioms DR.Cand.carry_dom
#print axioms DR.Cand.carry_gap
#print axioms DR.Cand.diagRun_shift
#print axioms DR.Cand.cliff_checkpoint
#print axioms DR.Cand.short_small
#print axioms DR.Cand.early_all
#print axioms DR.Cand.inv_table
#print axioms DR.Cand.fwd36
#print axioms DR.Cand.asc_mid
-- Lemma 4
#print axioms DR.Cand.frame_unique
#print axioms DR.Cand.priority_pass
#print axioms DR.Cand.small_pass
#print axioms DR.Cand.no_exception
#print axioms DR.Cand.return_diag
-- Lemma 5 (round 3 §8)
#print axioms DR.Cand.G_pred_adm
#print axioms DR.Cand.leaf13
#print axioms DR.Cand.mid_gen
#print axioms DR.Cand.cap_4096
#print axioms DR.Cand.late_start
#print axioms DR.Cand.asc_ret
#print axioms DR.Cand.mid_all
#print axioms DR.Cand.cap
-- Section 5.2, stage 5a (proved)
#print axioms DR.Cand.phys_step
#print axioms DR.Cand.rows_dom
#print axioms DR.Cand.third_common
#print axioms DR.Cand.third_interval
-- Section 5.1, stage 5b (proved; DRTwo)
#print axioms DR.Cand.pos_exc
#print axioms DR.Cand.neg_exc
#print axioms DR.Cand.gen1
#print axioms DR.Cand.gen2
#print axioms DR.Cand.early_to_late
#print axioms DR.Cand.two_common
#print axioms DR.Cand.two_intervals
-- Proposition 7 and the theorem
#print axioms DR.Cand.R3.at1930
#print axioms DR.Cand.IntA.first
#print axioms DR.Cand.IntA.second
#print axioms DR.Cand.IntB.final
#print axioms DR.Cand.base_traj
#print axioms DR.Cand.hand_final
#print axioms DR.Cand.base_4096
#print axioms DR.Cand.descent_step_e
#print axioms DR.Cand.descent
#print axioms DR.Cand.descent_one
#print axioms DR.Cand.common_point
#print axioms DR.Cand.conjecture
