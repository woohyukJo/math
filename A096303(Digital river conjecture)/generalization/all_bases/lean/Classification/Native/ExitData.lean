import Classification.General.ExitCriterion
import Classification.General.ExitPartition
import Classification.Native.SeedData
import Classification.Native.ExitPart0
import Classification.Native.ExitPart1
import Classification.Native.ExitPart2
import Classification.Native.ExitPart3
import Classification.Native.ExitPart4
import Classification.Native.ExitPart5
import Classification.Native.ExitPart6
import Classification.Native.ExitPart7

/-! The numerical last cells are checked for every proposed word.
Early exits still require a lower comparison up to the cut, or in
the centered cases the full comparison by the indicated clock. -/
namespace Classification.Native.Exit

open General General.ExitEval General.Physical.Post

theorem tested : roster.all test = true := by
  simp only [roster,List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,Bool.and_self]

theorem starts {r : Obstruction.Row} {D : Requests.Data} (mem : (r,D) ∈ rows)
    (data : ExitEval.Inputs r D) : Starts r D :=
  data.starts mem ExitEval.keys tested

theorem via_prefixes {b m α e x y : Nat} (hb : 11 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1) (S : ForBase b ExitEval.Inputs)
    (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m :=
  Post.via_starts hb upper factor odd (fun r D mem eq => starts mem (S r D mem eq)) hx hy

/-- The same conditional classification in the two-exponent form
used by throughTen. The input S is independent of the drift. -/
theorem exact_cycles {b m α : Nat} (hb : 11 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1) (S : ForBase b ExitEval.Inputs)
    (e : Nat) : ExactCycles b m e := by
  intro x y hx hy
  rw [via_prefixes hb upper factor odd S hx hy]
  constructor
  · rintro ⟨n,h⟩
    exact (SameCycle.of_power h.symm).symm
  intro h
  obtain ⟨n,key⟩ := (sameCycle_iff_power odd).mp h.symm
  exact ⟨n,key.symm⟩

end Classification.Native.Exit
