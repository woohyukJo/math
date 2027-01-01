import Classification.General.WordPrefix
import Classification.Native.ExitData
import Classification.Native.RecoverData
import Classification.Native.WordPart0
import Classification.Native.WordPart1
import Classification.Native.WordPart2
import Classification.Native.WordPart3
import Classification.Native.WordPart4
import Classification.Native.WordPart5
import Classification.Native.WordPart6
import Classification.Native.WordPart7

/-! All the signed requests, including the lower coefficients.
The only excluded keys here are the centered comparisons. -/
namespace Classification.Native.Word

open General General.ExitEval General.LowerWord

theorem arithmetic : roster.all Fast.check = true := by
  simp only [roster,List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,Bool.and_self]

theorem verified : roster.all LowerWord.check = true := by
  have same : Fast.check = LowerWord.check := funext Fast.check_eq
  rw [← same]
  exact arithmetic

theorem input {u : Request} (hr : u.row ∈ Obstruction.rows) (other : u.center ≠ true) :
    u.Input (clock u.row.b) :=
  signed_input hr other Exit.tested verified (fun _ mem use => Recover.signed hr mem use)

theorem byClock {u : Request} (hr : u.row ∈ Obstruction.rows)
    (mem : u ∈ commons ++ more) (other : u.center ≠ true) :
    ByClock u.row.b u.price (Matched.Group u.row u.g) (clock u.row.b) :=
  (input hr other).by_clock hr mem ExitEval.keys Exit.tested

end Classification.Native.Word
