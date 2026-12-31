import Classification.Native.Post
import Classification.Native.BlockData

/-! The two numerical fields of GroupTiming.Bounds are now available
for every checked record. The remaining comparison assumptions are
early exits and the marked width-three alternatives. -/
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

end Classification.Native.Post
