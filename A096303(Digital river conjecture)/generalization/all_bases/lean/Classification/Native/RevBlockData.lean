import Classification.General.RevBlockLink
import Classification.Native.RevBlockPart0
import Classification.Native.RevBlockPart1
import Classification.Native.RevBlockPart2
import Classification.Native.RevBlockPart3
import Classification.Native.RevBlockPart4
import Classification.Native.RevBlockPart5
import Classification.Native.RevBlockPart6
import Classification.Native.RevBlockPart7

/-! The two infinite high-carry estimates. Their only numerical inputs
are the eight reverse graph batches and the consistency check on their
small lookup tables. The assignments to requests are kernel reductions. -/
namespace Classification.Native.RevBlock

open General General.RevBlock General.RevBlock.Eval

theorem tables_ok : tasks.all tables = true := by native_decide

theorem validated : tasks.all validate = true := by
  simp only [tasks,parts,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,Bool.and_self]

variable {r : Obstruction.Row} {g K : Nat} {A : Int} {J : ExitEval.Job}

theorem signed (hr : r ∈ Obstruction.rows) (mem : J ∈ ExitEval.roster)
    (use : ExitEval.usable r g A J = true)
    (deep : (if r.b < 22 then r.b^4 else r.b^3) ≤ K) :
    Estimate r J.a (J.e*r.b^2) K := by
  intro lo hi f init span time path
  exact General.RevBlock.Eval.signed hr tables_ok validated mem use deep init span time path

theorem centered (hr : r ∈ Obstruction.rows) (mem : (r.b,r.x,g,A) ∈ ExitEval.centered)
    (deep : r.b^4 ≤ K) : Estimate r A (r.b^3) K := by
  intro lo hi f init span time path
  exact General.RevBlock.Eval.centered hr tables_ok validated mem deep init span time path

end Classification.Native.RevBlock
