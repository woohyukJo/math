import Classification.Native.Post
import Classification.General.WideExit
import Classification.General.LossCriterion
import Classification.General.UnitCriterion
import Classification.General.UnitDeadline
import Classification.Native.BlockData

/-! The two numerical fields of GroupTiming.Bounds are now available
for every checked record. The remaining comparison assumptions are
early exits and the marked unit-line exclusions. -/
namespace Classification.Native.Post

open General General.Physical.Post General.OrderedCharge.Batch

variable {b m α e x y : Nat}

theorem all_remaining (b : Nat) : Remaining b :=
  fun _ _ mem _ => Block.missing_speeds mem

theorem through127 (hb : 11 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1) (S : ForBase b Starts)
    (wide : ForBase b WideEnds) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m :=
  meet_of_starts hb upper factor odd S wide (all_remaining b) hx hy

theorem via_units (hb : 11 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1) (S : ForBase b Starts)
    (unit : ForBase b WideUnits) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m :=
  General.Physical.Post.meet_of_units hb upper factor odd S unit (peaks b)
    (speeds (all_remaining b)) hx hy

theorem through42 (hb : 11 ≤ b) (upper : b ≤ 42)
    (factor : b-1=2^α*m) (odd : m%2=1) (S : ForBase b Starts)
    (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m :=
  via_units hb (by omega) factor odd S (no_wide (by omega)) hx hy

theorem via_losses (hb : 11 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1) (S : ForBase b Starts)
    (data : ForBase b WideLosses) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m :=
  General.Physical.Post.meet_of_losses hb upper factor odd S data (peaks b)
    (speeds (all_remaining b)) hx hy

theorem via_often (hb : 11 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1) (S : ForBase b Starts)
    (data : ForBase b OftenLost) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m :=
  General.Physical.Post.meet_of_often hb upper factor odd S data (peaks b)
    (speeds (all_remaining b)) hx hy

theorem deadlines {r : Obstruction.Row} {D : Requests.Data} {i : Nat}
    (mem : (r,D) ∈ rows) (hi : i < r.groups) (use : needed r i = true)
    (width : Physical.postWidth D (next r i) = 3) :
    UnitPrice.Deadlines r (D.C-1) (next r i) :=
  UnitPrice.requested Classification.Native.OrderedCharge.largeJobs_verified mem hi use width

end Classification.Native.Post
