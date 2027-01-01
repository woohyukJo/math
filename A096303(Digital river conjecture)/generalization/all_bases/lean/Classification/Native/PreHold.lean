import Classification.General.PreRoute
import Classification.Native.CommonExit
import Classification.Native.PreInvData

/-!
The proof through 127 is independent of this reduction. For the
remaining timing rows the native data provide all numerical inputs
to the two observations and the inverse check. The failed-window
and release statements remain explicit hypotheses.
-/
namespace Classification.Native

open General General.Physical

variable {r : Obstruction.Row} {D : Requests.Data} {b e m α : Nat}

theorem last_clocks (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) :
    ∃ H, ∀ h ≥ H, ∀ i < r.groups, Pre.Pass r D i → Pre.Located r D h i := by
  have peaks := Peak.all_peaks mem
  have speed := Block.all_speeds mem
  exact (Pre.clocks mem hb peaks speed).located mem hb peaks speed

theorem from_windows_and_release (hb : 128 ≤ b) (top : b ≤ 256) (factor : b-1=2^α*m)
    (odd : m%2=1) (src : Pre.OpenBase b e m) : ExactCycles b m e :=
  from_pre_hold hb top factor odd (src.inputs hb PreInv.tested
    (fun _ _ mem => Peak.all_peaks mem) (fun _ _ mem => Block.all_speeds mem))

end Classification.Native
