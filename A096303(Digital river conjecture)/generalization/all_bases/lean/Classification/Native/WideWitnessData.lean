import Classification.General.WideWitnessCover
import Classification.Native.WideWitnessPart0
import Classification.Native.WideWitnessPart1
import Classification.Native.WideWitnessPart2
import Classification.Native.WideWitnessPart3
import Classification.Native.WideWitnessPart4
import Classification.Native.WideWitnessPart5
import Classification.Native.WideWitnessPart6
import Classification.Native.WideWitnessPart7
import Classification.Native.WideWitnessPart8
import Classification.Native.WideWitnessPart9
import Classification.Native.WideWitnessPart10
import Classification.Native.WideWitnessPart11

/-! All broad timing rows supply a trajectory at one lower coefficient
and the terminal reverse-clock inequality at their own price. -/
namespace Classification.Native.WideWitness

open General

theorem tested : General.WideWitness.jobs.all General.WideWitness.test = true := by
  simp only [General.WideWitness.jobs,List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,Bool.and_self]

theorem good {r : Obstruction.Row} {D : Requests.Data}
    (hr : r ∈ Obstruction.rows) (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (p : Int) (ok : Physical.AllPhases r p) :
    ∃ U : Nat → Int, WideTrack.Good r.b D.C p U :=
  General.WideWitness.good tested hr mem hb p ok

end Classification.Native.WideWitness
