import Classification.Native.BlockArrays
import Classification.Native.OrderedData
import Classification.Native.BlockPart00
import Classification.Native.BlockPart01
import Classification.Native.BlockPart02
import Classification.Native.BlockPart03
import Classification.Native.BlockPart04
import Classification.Native.BlockPart05
import Classification.Native.BlockPart06
import Classification.Native.BlockPart07
import Classification.Native.BlockPart08
import Classification.Native.BlockPart09
import Classification.Native.BlockPart10
import Classification.Native.BlockPart11

/-!
The 60 independent forward graphs discharge the speed estimates
missing from the ordered one-digit certificate. The common theorem
now covers all keys in Requests.records, including every group.
-/
namespace Classification.Native.Block

open General General.Block General.Block.Jobs General.OrderedCharge.Batch

private theorem combineParts {xs : List General.Block.Job} {ps : List (List General.Block.Job)}
    (head : xs.all Search.accepts = true)
    (tail : ps.flatten.all Search.accepts = true) :
    (xs :: ps).flatten.all Search.accepts = true := by
  rw [List.flatten_cons,List.all_append,head,tail]
  rfl

theorem checked : allJobs.all Search.accepts = true := by
  unfold allJobs parts
  apply combineParts ok00
  apply combineParts ok01
  apply combineParts ok02
  apply combineParts ok03
  apply combineParts ok04
  apply combineParts ok05
  apply combineParts ok06
  apply combineParts ok07
  apply combineParts ok08
  apply combineParts ok09
  apply combineParts ok10
  apply combineParts ok11
  rfl

theorem missing_speeds {r : Obstruction.Row} {D : Requests.Data}
    (mem : (r,D) ∈ General.OrderedCharge.Batch.remaining) : Speeds r D :=
  of_checked arrays_checked checked mem

theorem all_speeds {r : Obstruction.Row} {D : Requests.Data}
    (mem : (r,D) ∈ Requests.records) : Speeds r D :=
  combine_all arrays_checked checked Classification.Native.OrderedCharge.largeJobs_verified mem

theorem speed_by_key {r : Obstruction.Row} {D : Requests.Data}
    (hr : r ∈ Obstruction.rows) (hd : D ∈ Requests.estimates)
    (hb : D.b = r.b) (hx : D.x = r.x) : Speeds r D :=
  all_speeds (identified hr hd hb hx)

end Classification.Native.Block
