import Classification.General.PreInvCover

/-! A single native comparison over all 742 pre-hold rows.
The exclusion argument and the implication from the Boolean check
remain in the general modules. -/
namespace Classification.Native.PreInv

open General

theorem tested : General.PreInv.checked = true := by native_decide

theorem listed {r : Obstruction.Row} {D : Requests.Data} {i a : Nat}
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (hi : i < r.groups) (cand : PreTail.Candidate r D i a) :
    PreTail.fee r ∈ Obstruction.entries r.table.later i ∧ PreTail.fee r ≤ a :=
  PreTail.listed tested mem hb hi cand

end Classification.Native.PreInv
