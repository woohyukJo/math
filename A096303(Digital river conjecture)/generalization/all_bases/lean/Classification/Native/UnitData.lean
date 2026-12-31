import Classification.General.SeedCriterion
import Classification.Native.BlockPost
import Classification.Native.UnitPart0
import Classification.Native.UnitPart1
import Classification.Native.UnitPart2

/-! Combine the three checked window batches with the exact transfer.
No initial loss test is part of the four-digit calculation. -/
namespace Classification.Native
open General General.Physical.Post

theorem UnitWord.checked : UnitEval.jobs.all UnitEval.checked = true := by
  rw [UnitEval.jobs,List.all_append,List.all_append,UnitWord.ok0,UnitWord.ok1,UnitWord.ok2]
  rfl

namespace Post
variable {b m α e x y : Nat} {r : Obstruction.Row} {D : Requests.Data} {i n : Nat}

theorem windows (mem : (r,D) ∈ rows) (hi : i < r.groups) (use : needed r i = true)
    (width : Physical.postWidth D (next r i) = 3) :
    UnitTurn.Short r.b (D.C-1) (Matched.Group r (next r i)) :=
  UnitEval.short UnitWord.checked mem hi use width

theorem transfer7 (mem : (r,D) ∈ rows) (hi : i < r.groups) (use : needed r i = true)
    (width : Physical.postWidth D (next r i) = 3) (deep : 7 ≤ n) :
    UnitTurn.Transfer r.b (D.C-1) (Matched.Group r (next r i)) n
      (UnitPrice.cap r.b n) (UnitPrice.cap r.b (n+1)) :=
  UnitTurn.from7 Peak.checked mem hi use width (deadlines mem hi use width)
    (windows mem hi use width) deep

theorem via_seeds (hb : 11 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1) (S : ForBase b Starts)
    (seed : ForBase b WideSeeds) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m :=
  meet_of_seeds hb upper factor odd S seed Peak.checked OrderedCharge.largeJobs_verified
    UnitWord.checked (speeds (all_remaining b)) hx hy

end Post
end Classification.Native
