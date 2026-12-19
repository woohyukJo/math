import DRCand

/-! Axiom report for the candidate skeleton (stage 1).
    `sorryAx` is expected here until the holes are filled; `check.sh` does not read this file. -/

-- proved from the holes
#print axioms DR.Cand.le_Ktow
#print axioms DR.Cand.le_NN
#print axioms DR.Cand.onRiver_trans
#print axioms DR.Cand.conjecture_of_commonPoints
-- Proposition 7, stage 2 (proved)
#print axioms DR.Cand.Ktow_pow
#print axioms DR.Cand.signedSeg_split
#print axioms DR.Cand.descent_identity
#print axioms DR.Cand.signedSeg_conj
#print axioms DR.Cand.window_size
#print axioms DR.Cand.time_digit
#print axioms DR.Cand.inner_identity
#print axioms DR.Cand.reset_identity
#print axioms DR.Cand.above_identity
-- Section 2 machinery, stage 3 (proved)
#print axioms DR.Cand.pivot
#print axioms DR.Cand.runW_second
#print axioms DR.Cand.TableSpec.sound
#print axioms DR.Cand.checkRev_sound
#print axioms DR.Cand.rev_dominate
#print axioms DR.Cand.FwdRet.all
#print axioms DR.Cand.fwdOk_sound
-- Lemma 2 table (native_decide: Lean.ofReduceBool expected)
#print axioms DR.Cand.revlem_table
#print axioms DR.Cand.asc_small
#print axioms DR.Cand.revlem_mid
-- proved modulo the general part of Lemma 2 (r ≥ 2) / Lemma 3 for p ≥ 16
#print axioms DR.Cand.special
#print axioms DR.Cand.asc
-- depend on the holes (sorryAx expected)
#print axioms DR.Cand.descent_step_e
#print axioms DR.Cand.descent
#print axioms DR.Cand.descent_one
#print axioms DR.Cand.common_point
#print axioms DR.Cand.conjecture
