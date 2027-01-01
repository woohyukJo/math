import Classification.General.EarlyExit
import Classification.Native.WordData
import Classification.Native.CenterData
import Classification.ThroughTen

/-!
Classification in all integer bases 2 through 127, at every fixed
nonnegative drift. The proofs for bases through ten do not use the
native calculations. The larger cases include Lean.ofReduceBool.
-/
namespace Classification

namespace Native.Small
open General General.ExitEval General.Physical.Post

variable {u : Request} {r : Obstruction.Row} {D : Requests.Data}
  {b m a e x y : Nat}

theorem request (hr : u.row ∈ Obstruction.rows) (mem : u ∈ commons ++ more) :
    u.Input (LowerWord.clock u.row.b) := by
  by_cases center : u.center = true
  · have key : (u.row.b,u.row.x,u.g,u.price) ∈ ExitEval.centered :=
      List.contains_iff_mem.mp center
    exact Native.Center.input mem center (Native.Recover.centered hr key) (EarlyExit.time hr)
  exact Word.input hr center

theorem inputs (mem : (r,D) ∈ rows) : ExitEval.Inputs r D :=
  EarlyExit.assemble mem (fun _ hr key => request hr key)

theorem starts (mem : (r,D) ∈ rows) : Starts r D :=
  Exit.starts mem (inputs mem)

/-- A single exponent suffices with an odd modulus. -/
theorem meet_iff (hb : 11 ≤ b) (top : b ≤ 127)
    (factor : b-1=2^a*m) (odd : m%2=1) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m :=
  Exit.via_prefixes hb top factor odd (fun _ _ mem _ => inputs mem) hx hy

theorem exact_cycles (hb : 11 ≤ b) (top : b ≤ 127) (e : Nat)
    (factor : b-1=2^a*m) (odd : m%2=1) : ExactCycles b m e :=
  Exit.exact_cycles hb top factor odd (fun _ _ mem _ => inputs mem) e

end Native.Small

/-- For any factorization b-1 = 2^a m, two permitted starts meet
exactly when the shifted residues have intersecting doubling orbits
modulo m. In particular one may choose m to be the odd part. -/
theorem through127 {b a m : Nat} (hb : 2 ≤ b) (top : b ≤ 127) (e : Nat)
    (factor : b-1=2^a*m) : ExactCycles b m e := by
  by_cases small : b ≤ 10
  · exact throughTen hb small e factor
  obtain ⟨k,r,eq,odd⟩ := General.EarlyExit.split_odd (by omega : 0 < b-1)
  have result := Native.Small.exact_cycles (by omega) top e eq odd
  exact (equalResidue_iff hb factor).mpr ((equalResidue_iff hb eq).mp result)

/-- The single-power criterion for the odd part of b-1. -/
theorem meetThrough127 {b a m e x y : Nat} (hb : 2 ≤ b) (top : b ≤ 127)
    (factor : b-1=2^a*m) (odd : m%2=1) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ i : Nat, 2^i*(x+e)%m=(y+e)%m :=
  (General.exactCycles_iff_power odd).mp (through127 hb top e factor) x y hx hy

end Classification
