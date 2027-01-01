import Classification.General.RecoverLink
import Classification.Native.RevBlockData
import Classification.Native.RecoverPart00
import Classification.Native.RecoverPart01
import Classification.Native.RecoverPart02
import Classification.Native.RecoverPart03
import Classification.Native.RecoverPart04
import Classification.Native.RecoverPart05
import Classification.Native.RecoverPart06
import Classification.Native.RecoverPart07
import Classification.Native.RecoverPart08
import Classification.Native.RecoverPart09
import Classification.Native.RecoverPart10
import Classification.Native.RecoverPart11
import Classification.Native.RecoverPart12
import Classification.Native.RecoverPart13
import Classification.Native.RecoverPart14
import Classification.Native.RecoverPart15

/-!
Each short-order interval is checked in Lean. For larger orders the
reverse graph controls the last portion below the pivot. All phases
of the checked cycle are available in both comparisons.
-/
namespace Classification.Native.Recover

open General General.RecoverEval

theorem verified : roster.all checked = true := by
  simp only [roster,parts,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    ok00,ok01,ok02,ok03,ok04,ok05,ok06,ok07,
    ok08,ok09,ok10,ok11,ok12,ok13,ok14,ok15,Bool.and_self]

variable {r : Obstruction.Row} {g : Nat} {A : Int} {J : ExitEval.Job}

theorem signed (hr : r ∈ Obstruction.rows) (mem : J ∈ ExitEval.roster)
    (use : ExitEval.usable r g A J = true) :
    General.Recover.Law r J.a J.allowance J.delay (J.h+2) := by
  apply General.RecoverEval.signed verified hr mem use
  intro K deep lo hi f init span time path
  exact Classification.Native.RevBlock.signed hr mem use deep init span time path

theorem centered (hr : r ∈ Obstruction.rows) (mem : (r.b,r.x,g,A) ∈ ExitEval.centered) :
    General.Recover.Law r A (r.b^3) r.b 16 := by
  apply General.RecoverEval.centered verified hr mem
  intro K deep lo hi f init span time path
  exact Classification.Native.RevBlock.centered hr mem deep init span time path

end Classification.Native.Recover
