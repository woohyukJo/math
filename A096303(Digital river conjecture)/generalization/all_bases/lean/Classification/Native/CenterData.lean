import Classification.General.CenterRequests
import Classification.Native.CenterPart0
import Classification.Native.CenterPart1
import Classification.Native.CenterPart2
import Classification.Native.CenterPart3
import Classification.Native.CenterPart4
import Classification.Native.CenterPart5
import Classification.Native.CenterPart6
import Classification.Native.CenterPart7
import Classification.Native.CenterPart8
import Classification.Native.CenterPart9
import Classification.Native.CenterPart10
import Classification.Native.CenterPart11
import Classification.Native.CenterPart12
import Classification.Native.CenterPart13
import Classification.Native.CenterPart14
import Classification.Native.CenterPart15
import Classification.Native.CenterPart16
import Classification.Native.CenterPart17
import Classification.Native.CenterPart18
import Classification.Native.CenterPart19

/-! The exact inverse tests discharge the twenty finite comparisons.
The recovery law is stated separately to keep this audit independent
of the reverse graph and short carry computations. -/
namespace Classification.Native.Center

open General General.ExitEval

theorem tested : General.Center.jobs.all General.Center.test = true := by
  simp only [General.Center.jobs,List.all_cons,List.all_nil,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,Bool.and_self]

theorem byClock {u : Request} {I : Nat}
    (mem : u ∈ commons ++ more) (center : u.center = true)
    (law : General.Recover.Law u.row u.price (u.row.b^3) u.row.b 16)
    (time : General.Center.V u.row.b + 1 ≤ I) :
    ByClock u.row.b u.price (Matched.Group u.row u.g) I :=
  General.Center.byClock tested mem center law time

theorem input {u : Request} {I : Nat}
    (mem : u ∈ commons ++ more) (center : u.center = true)
    (law : General.Recover.Law u.row u.price (u.row.b^3) u.row.b 16)
    (time : General.Center.V u.row.b + 1 ≤ I) : u.Input I :=
  General.Center.input tested mem center law time

end Classification.Native.Center
