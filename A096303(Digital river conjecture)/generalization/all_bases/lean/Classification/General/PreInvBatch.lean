import Classification.General.PreInvEval
import Classification.General.PreTail

/-! Read the pre-hold inputs directly from the broad timing rows.
The test visits only unlisted coefficients which are not already
excluded by the speed floor or the final-input test. -/
namespace Classification.General.PreInv

def check (u : Obstruction.Row × Requests.Data) :=
  let r := u.1
  row r.b r.x r.ell r.groups (PreTail.low r) u.2.speed r.table.later

def checked := WideWitness.broad.all check

end Classification.General.PreInv
