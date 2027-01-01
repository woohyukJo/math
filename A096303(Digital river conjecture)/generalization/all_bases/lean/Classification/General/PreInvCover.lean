import Classification.General.PreInvSound

/-! On a failure the row's common fee must occur in this column and
must be a lower bound on the actual price. It need not coincide
with that price. -/
namespace Classification.General.PreTail

variable {r : Obstruction.Row} {D : Requests.Data} {i a : Nat}

theorem Candidate.quick (cand : Candidate r D i a) :
    PreInv.quick r.b r.x r.ell r.groups i a = true := by
  apply List.all_eq_true.mpr
  intro p hp
  split
  · rename_i last
    exact decide_eq_true (cand.2.2.2.1 p ⟨List.mem_range.mp hp,last⟩)
  rfl

theorem listed_in_row (test : PreInv.check (r,D) = true) (hb : 128 ≤ r.b)
    (hi : i < r.groups) (cand : Candidate r D i a) :
    fee r ∈ Obstruction.entries r.table.later i ∧ fee r ≤ a := by
  have room := PreInv.low_bound hb
  have bound := cand.2.2.1
  have testAt := List.all_eq_true.mp
    (List.all_eq_true.mp test i (List.mem_range.mpr hi)) a
    (List.mem_range.mpr (by change a < low r+3; omega))
  change PreInv.coefficient r.b r.x r.ell r.groups i (D.speed[i]?.getD 0) a (fee r)
    (Obstruction.entries r.table.later i) = true at testAt
  simp only [PreInv.coefficient,cand.quick,Bool.true_and,
    decide_eq_false (Nat.not_lt.mpr cand.1),
    decide_eq_false (Nat.not_lt.mpr cand.2.1),Bool.or_false] at testAt
  split at testAt
  · rename_i found
    obtain ⟨listed,le⟩ := Bool.and_eq_true_iff.mp found
    exact ⟨List.contains_iff_mem.mp listed,of_decide_eq_true le⟩
  rcases cand.2.2.2.2 with h|h
  · rw [PreInv.lifetime hb (by omega) h,Bool.true_or,Bool.not_true] at testAt
    contradiction
  rw [PreInv.lifetime hb (by omega) h,Bool.or_true,Bool.not_true] at testAt
  contradiction

theorem listed (tests : PreInv.checked = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (hi : i < r.groups) (cand : Candidate r D i a) :
    fee r ∈ Obstruction.entries r.table.later i ∧ fee r ≤ a := by
  have broad : (r,D) ∈ WideWitness.broad := List.mem_filter.mpr ⟨mem,decide_eq_true hb⟩
  exact listed_in_row (List.all_eq_true.mp tests _ broad) hb hi cand

end Classification.General.PreTail
