import DRCand

/-! Axiom report for the candidate skeleton (stage 1).
    `sorryAx` is expected here until the holes are filled; `check.sh` does not read this file. -/

-- proved from the holes
#print axioms DR.Cand.le_Ktow
#print axioms DR.Cand.le_NN
#print axioms DR.Cand.onRiver_trans
#print axioms DR.Cand.conjecture_of_commonPoints
-- depend on the holes (sorryAx expected)
#print axioms DR.Cand.descent
#print axioms DR.Cand.descent_one
#print axioms DR.Cand.common_point
#print axioms DR.Cand.conjecture
